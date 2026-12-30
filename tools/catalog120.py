"""Refresh district reference points and facilities using local OSM exports."""
import json,sys,statistics,collections,re,math
from pathlib import Path
A=Path('public/atlas')
def write(p,data):p.write_text(json.dumps(data,ensure_ascii=False,separators=(',',':'))+'\n')
tr=json.loads((A/'tr20/index.json').read_text())
groups=collections.defaultdict(list)
for k,n,y,x,i,flags,*_ in tr['r']:
 if tr['d'][i][1] and not flags&4:groups[tuple(tr['d'][i])].append((y/1e6,x/1e6))
def midpoint(rows):return [round(statistics.median(v),5) for v in zip(*rows)]
data={};cities=json.loads((A/'trCities88.json').read_text())
for (a,b),rows in groups.items():
 data.setdefault(a,{})[b]=midpoint(rows)
for a in data:
 center=next((r[2:4] for r in cities if r[0]==a),None)
 data[a]['']=center or midpoint([pt for k in groups if k[0]==a for pt in groups[k]])
for h in Path('public/tr/kible-yonu').glob('*/index.html'):
 m=re.search(r'/tr/#([^/]+)/([\d.]+)/([\d.]+)/',h.read_text())
 if m:data[m[1]]['']=[float(m[2]),float(m[3])]
assert len(data)==81
write(Path('public/yon/points.json'),data)
facts={}
for f in Path(sys.argv[1]).glob('?'*64):
 for r in json.loads(f.read_text())['elements']:
  t=r.get('tags',{});p=r.get('center',r)
  tags={k:t[k] for k in ['wheelchair','female','toilets','ablution','parking','opening_hours','addr:neighbourhood','addr:street','start_date','historic','heritage'] if t.get(k)}
  if tags and 'lat' in p:facts[r['type'][0]+str(r['id'])]=[p['lat'],p['lon'],tags]
assert len(facts)>1000
write(A/'facts120.json',facts)
print(len(data),len(groups),len(facts))
