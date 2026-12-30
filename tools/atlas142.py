"""Produce ID-checked Turkish OSM updates, review queues and local audit counts."""
from pathlib import Path
import json,sys,re,math,collections,unicodedata
from shapely import Polygon,Point,STRtree
from math import radians as rad,degrees as deg,sin,cos,atan2,hypot
A=Path('public/atlas')
def load(n):return json.loads((A/(n+'.json')).read_bytes())
def save(path,d):Path(path).write_text(json.dumps(d,ensure_ascii=False,separators=(',',':'))+'\n')
def norm(n):
 n=re.sub(r'^t c .*?muftulugu ','',re.sub('[^a-z0-9]+',' ',unicodedata.normalize('NFKD',n.lower().replace('ı','i')).encode('ascii','ignore').decode()).strip())
 return re.sub(r'\b(camii|cami|camisi|mosque)\b','',n).replace(' ','')
def clean(n):return len(norm(n))>=3 and norm(n) not in ('mescit','mescid','masjid','mescidi','isimsiz','cami')
def km(y,x,u,v):return hypot((y-u)*.1112,(x-v)*.1112*cos(rad(y/1e6)))
def bearing(y,x):
 a,b,l=rad(y/1e6),rad(21.4225),rad(39.8262-x/1e6)
 return deg(atan2(sin(l)*cos(b),cos(a)*sin(b)-sin(a)*cos(b)*cos(l)))%360
def axis(poly,y,x):
 seg=[((v-u)*.1112,(b-a)*.1112*cos(rad(y/1e6))) for (u,a),(v,b) in zip(poly,poly[1:])]
 lines=[(atan2(e,n),hypot(n,e)) for n,e in seg if hypot(n,e)>1.4]
 if len(lines)<4:return
 a=sum(l*cos(4*t) for t,l in lines);b=sum(l*sin(4*t) for t,l in lines)
 if hypot(a,b)<.91*sum(l for t,l in lines):return
 angle=deg(atan2(b,a))/4;q=bearing(y,x)
 delta=(angle-q+45)%90-45
 if abs(delta)>38:return
 return round((q+delta)%180,2)
def run(src,out):
 out=Path(out);out.mkdir(exist_ok=True)
 t=load('tr20/index');rows=t['r'];d=t['d'];stats=collections.Counter()
 names=load('profiles121/labels');existing=load('facts120')
 raw={k:(y,x,t,g) for k,y,x,t,g in map(json.loads,open(src))}
 keys={key for r in rows for key in [r[0]]+(r[6].split(',') if len(r)>6 and r[6] else [])}
 polys=[(k,Polygon(g)) for k,(y,x,tag,g) in raw.items() if g]
 tree=STRtree([p for k,p in polys]);links={};review=[];new=[]
 points=[Point(r[2],r[3]) for r in rows];pt=STRtree(points)
 for k,(y,x,tags,g) in raw.items():
  if k in keys:continue
  if not clean(tags.get('name','')):continue
  if km(y,x,*rows[pt.nearest(Point(y,x))][2:4])>150:new.append([k,tags['name'],y,x])
 for j,r in enumerate(rows):
  k,n,y,x,area,f=r[:6];original=t['a'][j]
  if f&4:continue
  if k in raw:
   a,b,tags,g=raw[k]
   if km(y,x,a,b)>40:continue
   useful={i:v for i,v in tags.items() if i not in ('name','image','building','denomination','wikidata','wikipedia','wikimedia_commons') and existing.get(k,[0,0,{}])[2].get(i)!=v}
   if not clean(n) and clean(tags.get('name','')):useful['name']=tags['name']
   if useful:links[k]=dict(tags=useful)
   if g and original is not None:
    ang=axis(g,y,x)
    if ang is not None:
     stats['axis_checked']+=1
     diff=abs((ang-original/10000+90)%180-90)
     if diff>8:review.append([k,round(original/10000,2),ang,round(diff,2)])
  if not f&1:
   hits=[polys[i][0] for i in tree.query(points[j],predicate='within')]
   if len(hits)!=1:continue
   other=hits[0];a,b,tags,g=raw[other];othername=tags.get('name','')
   if km(y,x,a,b)>32 or clean(n) and clean(othername) and norm(n)!=norm(othername):continue
   angle=axis(g,y,x)
   if angle is not None:
    e=links.setdefault(k,{});e.update(axis=angle,way=other,poly=g);stats['extra_axis']+=1
   if not clean(n) and clean(othername) and not names.get(k,[''])[0]:
    links.setdefault(k,{}).update(hint=othername,way=other)
 for item in links.values():stats.update(item.get('tags',{}).keys())
 stats.update(rows=len(rows),checked=len(raw),linked=len(links),axis_review=len(review),new_candidates=len(new))
 save(out/'osm142.json',links);save(out/'review142.json',dict(new=new,axis=review,summary=stats))
 print(stats)
if __name__=='__main__':run(*sys.argv[1:])
