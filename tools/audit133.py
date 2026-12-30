"""Offline checks for the supplemental directory. Uses the atlas build's Shapely environment."""
from pathlib import Path
import json
import math
from collections import Counter
from shapely import Point, Polygon
from footprint132 import reject
from fetch132 import inventory

root=Path('public/atlas')
data=json.loads((root/'directory133.json').read_bytes())
coords={k:(r[1]/1e6,r[2]/1e6) for k,r in inventory().items() if r[3] in ('US','JP','KR')}
for city,cc,record in json.loads((root/'global.json').read_bytes()):
    if cc not in ('US','JP','KR'): continue
    polygon=record['geometry']
    coords[record['type'][0]+str(record['id'])]=tuple(sum(p[axis] for p in polygon)/len(polygon) for axis in ('lat','lon'))
counts=Counter()
refs=set()
for row in data['rows']:
    key='d'+str(row['id'])
    assert key not in coords and row['ref'] not in refs
    refs.add(row['ref'])
    assert row['from133']=={'JP':'Japan','KR':'Halalmap','US':'Overture'}[row['cc']]
    y,x=row['lat'],row['lng']
    assert -85<y<85 and -180<x<180
    assert row['n'].strip() and row['d'].strip(),key
    scale=math.cos(math.radians(y))
    for k,(a,b) in coords.items():
        if abs(y-a)<.003:
            assert math.hypot(a-y,(x-b)*scale)*111320>=239,(key,k)
    counts[row['cc']]+=1
    coords[key]=(y,x)
used=set()
for k,(osm,ring) in data['possible'].items():
    assert k[0] in 'nd' and osm not in used
    used.add(osm)
    assert ring[0]==ring[-1] and len(ring)<=256
    points=[(x,y) for y,x in ring]
    p=Polygon(points)
    y,x=coords[k]
    assert p.is_valid and p.contains(Point(x,y)) and not reject(points),k
print(counts,len(used),'potential building matches')
