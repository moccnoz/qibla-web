"""Stage Wikidata suggestions from atlas display names, OSM extract and wbgetentities files.
Usage: names259.py names.json raw.jsonl output.json q0.json [q40.json ...]
Keep the results in review until checked against the source pages.
"""
import math,json,sys,re
from pathlib import Path
from shapely import Point,STRtree
A=Path('public/atlas')
def read(k):return json.load(open(A/(k+'.json')))
t=read('tr20/index');names=json.load(open(sys.argv[1]));patch=read('updates142')
pts=[Point(r[2],r[3]) for r in t['r']];tree=STRtree(pts)
from shapely import Polygon
entities={q:r for f in sys.argv[4:] for q,r in json.load(open(f)).items()}
raw={k:(t,g) for k,y,x,t,g in map(json.loads,open(sys.argv[2]))}
refs={v['q'] for v in read('profiles91').values() if v.get('q')}
for i in range(32):
 for k,(_,__,v) in read('profiles121/'+str(i)).items():
  if v.get('wd128'):refs.add(v['wd128']['q'])
def vals(p):
 return [c['mainsnak']['datavalue']['value'] for c in r.get('claims',{}).get(p,[]) if c['rank']!='deprecated' and 'datavalue' in c['mainsnak']]
out={};ambiguous=set()
for q,r in entities.items():
 if q in refs or not any(v['id']=='Q32815' for v in vals('P31')) or vals('P576') or len(vals('P625'))!=1:continue
 v=vals('P625')[0];y,x=v['latitude']*1e6,v['longitude']*1e6
 n=r.get('labels',{}).get('tr',{}).get('value','')
 if not re.search('Camii?|Mescidi',n,re.I) or re.search('harabe|kalıntı|yıkık',n,re.I):continue
 point=Point(y,x);j=tree.nearest(point);k,_,a,b,d,f=t['r'][j][:6]
 if not k.startswith('w') or k not in raw or not raw[k][1] or names[j] or k in patch or f&4:continue
 if raw[k][0].get('wikidata',q)!=q or vals('P10689') and k[1:] not in vals('P10689'):continue
 dist=math.hypot((a-y)*.1112,(b-x)*.1112*math.cos(math.radians(y/1e6)))
 if dist>18 or not Polygon(raw[k][1]).contains(point):continue
 print(k,q,n,t['d'][d][0],round(dist,1),len(tree.query(point,predicate='dwithin',distance=500)),vals('P10689'),[v['id'] for v in vals('P5816')])
 if vals('P5816') and any(z['id']!='Q56557591' for z in vals('P5816')):continue
 if not vals('P10689') and (dist>8 or len(tree.query(point,predicate='dwithin',distance=500))!=1):continue
 if k in out:ambiguous.add(k)
 out[k]=dict(hint=n,q259=q,d=round(dist,1),direct259=bool(vals('P10689')))
for k in ambiguous:out.pop(k,None)
json.dump(out,open(sys.argv[3],'w'),ensure_ascii=False)
