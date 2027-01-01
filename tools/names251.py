"""Propose, never overwrite. Inputs: OSM extract JSONL, Camim CSV, current display names JSON, output JSON."""
import csv,json,math,re,sys
from pathlib import Path
from shapely import Point, Polygon, STRtree
A=Path('public/atlas')
def read(n):return json.loads((A/(n+'.json')).read_bytes())
national='--national' in sys.argv[5:]
regional=national or '--regional' in sys.argv[5:]
t=read('tr20/index');old=read('updates142');labels=read('profiles121/labels')
names=json.loads(Path(sys.argv[3]).read_bytes())
assert len(names)==len(t['r'])
with open(sys.argv[2]) as f:cam={'e'+r['id']:r for r in csv.DictReader(f)}
with open(sys.argv[1]) as f:raw={k:g for k,y,x,tags,g in map(json.loads,f) if g and tags.get('building')=='mosque'}
pts=[Point(*r[2:4]) for r in t['r']];tree=STRtree(pts)
used={v.get('peer') for v in old.values()}
best={}
for j,r in enumerate(t['r']):
 k,_,y,x,d,f=r[:6]
 if regional and not national and t['d'][d][0] not in ('Samsun','Antalya','Ordu'):continue
 if k not in raw or k in old or names[j] or labels.get(k,[''])[0] or f&4:continue
 poly=Polygon(raw[k])
 if not poly.is_valid:continue
 hits=[h for h in tree.query(poly.buffer(180 if regional else 130),predicate='contains') if h!=j]
 if len(hits)!=1:continue
 h=hits[0];peer,n,a,b,d2,f2=t['r'][h][:6]
 if peer not in cam or peer in used or d!=d2 or f2&4 or n!=cam[peer]['name']:continue
 if not 9<=len(n)<=68 or not re.search(r'\b(camii?|camisi)$',n,re.I):continue
 if re.search(r'kurs|çeşme|derne|kafe|restoran|okul|dura|yurt|park|vakf|market|cemiyet|lojman|yolu|ticaret|sokak|lavabo|inşaat|isimsiz|adsız|bilinmeyen|^T\.C\.|≈|müftülüğü|mescit',n,re.I):continue
 def meters(u,v):return ((u-y)*.1112,(v-x)*.1112*math.cos(math.radians(y/1e6)))
 pos=meters(a,b);dist=math.hypot(*pos)
 if dist>18:continue
 gap=Polygon([meters(*q) for q in raw[k]]).distance(Point(*pos))
 if regional:
  address=cam[peer]['formatted_address'].lower().replace('i̇','i')
  token=n.split()[0].lower().replace('i̇','i')
  if gap>12 or (gap>10 and (len(token)<5 or token not in address)):continue
 elif gap>10:continue
 if any(i not in (j,h) for pt in (pts[j],pts[h]) for i in tree.query(pt,predicate='dwithin',distance=440 if regional else 710)):continue
 best[k]=dict(peer=peer,hint=n,d=round(dist,1),gap=round(gap,1),**({'near265' if national else 'near254':True} if regional else {'near251':True}))
 used.add(peer)
print(len(best))
Path(sys.argv[4]).write_text(json.dumps(best,ensure_ascii=False))
