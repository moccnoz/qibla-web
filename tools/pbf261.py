"""Geofabrik fallback for direct way IDs. Two passes keep memory bounded by the atlas subset."""
import json,sys
from pathlib import Path
import osmium as osm
from shapely import Point,Polygon
from footprint132 import reject
src,cc=sys.argv[1:]
base=Path('public/atlas')
rows={int(k[1:]):(x/1e6,y/1e6) for f in (base/'regions45').glob('g*.json') for k,y,x,c,*_ in json.loads(f.read_bytes())['records'] if c==cc and k.startswith('w')}
ways={}
for way in osm.FileProcessor(src,osm.osm.WAY).with_filter(osm.filter.IdFilter(list(rows))):
 t=way.tags
 if not way.is_closed() or not 5<=len(way.nodes)<=256 or t.get('access') in ['no','private'] or t.get('disused')=='yes':continue
 if t.get('building') not in ('mosque','yes','religious','place_of_worship','prayer_house'):continue
 if t.get('religion','muslim' if t.get('building')=='mosque' else '') not in ('muslim','islam','sunni','shia'):continue
 ways[way.id]=[n.ref for n in way.nodes]
refs={n for w in ways.values() for n in w}
print(cc,len(rows),len(ways),len(refs),flush=True)
nodes={n.id:(n.location.lon,n.location.lat) for n in osm.FileProcessor(src,osm.osm.NODE).with_filter(osm.filter.IdFilter(list(refs))) if n.location.valid()}
items={}
for key,ids in ways.items():
 if not all(i in nodes for i in ids):continue
 q=[nodes[i] for i in ids];poly=Polygon(q)
 if not poly.is_valid or not poly.contains(Point(*rows[key])) or reject(q):continue
 items['w'+str(key)]=[key,[[y,x] for x,y in q]]
print(len(items))
assert items
Path(src).with_suffix('.json').write_text(json.dumps(dict(source='© OpenStreetMap contributors via Geofabrik, ODbL 1.0',url='https://www.openstreetmap.org/copyright',cc=cc,items=items),sort_keys=True,separators=(',',':'))+'\n')
