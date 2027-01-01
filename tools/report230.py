"""Rebuild the public comparison dataset. One direct OSM building way per sample."""
import math,json,statistics,collections,glob,re
from pathlib import Path
A=Path('public/atlas')
def read(n):return json.loads((A/(n+'.json')).read_bytes())
def delta(y,x,a):
 y,l,b=map(math.radians,[y/1e6,39.8262-x/1e6,21.4225])
 q=math.degrees(math.atan2(math.sin(l)*math.cos(b),math.cos(y)*math.sin(b)-math.sin(y)*math.cos(b)*math.cos(l)))
 return round(abs((a-q+90)%180-90),2)
def footprint(g):
 (y,x)=g[0];c=math.cos(math.radians(y))
 seg=[(math.atan2((v-b)*c,u-a),math.hypot((v-b)*c,u-a)) for (a,b),(u,v) in zip(g,g[1:])]
 a=sum(math.cos(4*t)*m for t,m in seg);b=sum(math.sin(4*t)*m for t,m in seg)
 if math.hypot(a,b)<.90*sum(m for t,m in seg):return
 return math.degrees(math.atan2(b,a))/4
sets=collections.defaultdict(lambda:collections.defaultdict(list))
def add(group,key,val):sets[group][key].append(val)
def sample(cc,k,y,x,g,city=None):
 a=footprint(g)
 if a is None:return
 d=delta(y,x,a);d=min(d,90-d)
 add('country',cc,d)
 if city:add('province',city,d)
 return d
t=read('tr20/index');profiles=read('profiles91');facts=read('facts120');guide=[];areas=sorted(read('tr20/stats')['areas'])
shapes={k:v for j in range(81) for k,v in read('tr20/'+str(j)).items()}
for j,r in enumerate(t['r']):
 k,n,y,x,d,f=r[:6];city,town=t['d'][d]
 if f&12 or not k.startswith('w'):continue
 arr=shapes.get(k,[])
 gap=None
 if arr:gap=sample('TR',k,y,x,[((y+a)/1e6,(x+b)/1e6) for a,b in zip(arr[::2],arr[1::2])],city)
 p=profiles.get(k,{})
 data=p.get('f',{});o=facts.get(k,[0,0,{}])[2]
 year=str(data.get('year') or o.get('start_date') or '')
 arch=data.get('architect') or o.get('architect') or ''
 valid=int(year) if re.fullmatch(r'[1-2]\d{3}',year) and int(year)<=2026 else None
 if gap!=None:
  if valid:
   add('century',str((valid+99)//100),gap)
   add('period','1000–1299' if valid<1300 else '1300–1922' if valid<1923 else '1923–2026',gap)
  if 'Mimar Sinan' in arch:add('architect','Mimar Sinan',gap)
 if n and (valid or arch or data.get('style') or data.get('heritage')):
  guide.append([j,n,city,town,y/1e6,x/1e6,valid,arch,data.get('style',''),gap,k,p.get('q','')])
packs={}
for path in [*A.glob('axes132-*.json'),A/'libya131.json']:
 data=json.loads(path.read_bytes());packs.setdefault(data.get('cc','LY'),{}).update(data['items'])
for path in (A/'regions45').glob('g*.json'):
 for k,y,x,cc,*_ in json.loads(path.read_bytes())['records']:
  v=packs.get(cc,{}).get(k)
  if v and k=='w'+str(v[0]):sample(cc,k,y,x,v[1])
def stats(v):return [len(v),round(statistics.mean(v),2),round(statistics.median(v),2),sum(d<=5 for d in v),sum(5<d<=10 for d in v),sum(d>10 for d in v)]
out={g:{k:stats(v) for k,v in x.items()} for g,x in sets.items()}
out['guide']=guide
(A/'report230.json').write_text(json.dumps(out,ensure_ascii=False,separators=(',',':'))+'\n')
print({k:len(v) for k,v in out.items()},out.get('architect'),out['country']['TR'])
