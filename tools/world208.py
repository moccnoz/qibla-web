"""Extend the OSM layer only for direct, closed building ways containing their atlas point."""
import json,sys
from pathlib import Path
from fetch132 import fetch
from shapely import Point,Polygon
from footprint132 import reject
base=Path('public/atlas');cache=Path(sys.argv[1]);cache.mkdir(exist_ok=True)
countries=sys.argv[2:]
rows={r[0]:r for f in (base/'regions45').glob('g*.json') for r in json.loads(f.read_bytes())['records'] if r[3] in countries and r[0].startswith('w')}
for cc in countries:
 ids=sorted(k[1:] for k,r in rows.items() if r[3]==cc)
 found={}
 for i in range(0,len(ids),900):
  f=cache/(cc+str(i)+'.json')
  fetch(f,'way(id:'+','.join(ids[i:i+900])+');out geom;')
  for o in json.loads(f.read_bytes())['elements']:
   k='w'+str(o['id']);r=rows.get(k);t=o.get('tags',{})
   if not r or r[3]!=cc or t.get('access') in ['private','no'] or t.get('disused')=='yes':continue
   if t.get('building') not in ['mosque','yes','religious','place_of_worship','prayer_house']:continue
   if t.get('religion','muslim' if t.get('building')=='mosque' else '') not in ['muslim','islam','sunni','shia']:continue
   q=[(p['lon'],p['lat']) for p in o.get('geometry',[]) if p]
   if not 5<=len(q)<=500 or q[0]!=q[-1]:continue
   poly=Polygon(q)
   if not poly.is_valid or not poly.contains(Point(r[2]/1e6,r[1]/1e6)) or reject(q):continue
   found[k]=[o['id'],[[y,x] for x,y in q]]
 print(cc,len(ids),len(found),flush=True)
 dest=base/('axes132-'+cc+'.json')
 if found and (not dest.exists() or len(found)>=.95*len(json.loads(dest.read_bytes())['items'])):
  dest.write_text(json.dumps(dict(source='© OpenStreetMap contributors via Overpass, ODbL 1.0',url='https://www.openstreetmap.org/copyright',cc=cc,items=found),sort_keys=True,separators=(',',':'))+'\n')
