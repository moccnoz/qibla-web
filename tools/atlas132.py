"""Produce atlas overlays from complete Overpass batches. Never infer a footprint from a point."""
from collections import Counter, defaultdict
import json, sys
from pathlib import Path
from shapely import Polygon, Point, STRtree
from fetch132 import inventory, COMPOUNDS
from footprint132 import reject

root=Path('public/atlas')
raw=Path(sys.argv[1])
rows=inventory()
nodes=[k for k in rows if k.startswith('n')]
def center(k):
    return Point(rows[k][2]/1e6, rows[k][1]/1e6)
tree=STRtree([center(k) for k in nodes])
objects={}
for f in sorted(raw.glob('*.json')):
    data=json.loads(f.read_bytes())
    if 'remark' in data: raise ValueError(f)
    for item in data['elements']:
        objects[item['type'][0]+str(item['id'])]=item
if len(set(objects)&set(rows))<.96*sum(k[0]!='n' for k in rows):
    raise ValueError('Incomplete OSM response')

def geometry(o):
    if o['type']=='relation':
        outer=[m for m in o['members'] if m['role']=='outer']
        if len(outer)!=1 or outer[0]['type']!='way':return
        o=outer[0]
    pts=o.get('geometry',[])
    if not 4<=len(pts)<=256 or None in pts or pts[0]!=pts[-1]:return
    return [(p['lon'],p['lat']) for p in pts]

shapes=defaultdict(list)
stats=defaultdict(Counter)
for oid,o in objects.items():
    t=o.get('tags',{})
    if any(t.get(k)=='yes' for k in ('disused','ruins','demolished','abandoned','construction')):continue
    if t.get('building') not in ('yes','mosque','religious','public','prayer_house','civic','place_of_worship'):continue
    if t.get('religion','muslim' if t.get('building')=='mosque' else '') not in ('muslim','islam','sunni','shia'):continue
    coords=geometry(o)
    if not coords:continue
    geo=Polygon(coords)
    if not geo.is_valid:continue
    if oid in rows:
        k=oid
        if not geo.contains(center(k)):continue
    elif oid in COMPOUNDS and t['building']=='mosque':
        k=COMPOUNDS[oid]
        site=objects.get(k)
        if not site or site['tags'].get('building') or site['tags'].get('religion')!='muslim':continue
        outline=geometry(site)
        if not outline:continue
        area=Polygon(outline)
        if not area.is_valid or not area.covers(geo) or not geo.contains(center(k)):continue
    elif t['building']=='mosque' and o['type']=='way':
        ids=tree.query(geo,predicate='contains')
        if len(ids)!=1: continue
        k=nodes[ids[0]]
    else:continue
    shapes[k].append((oid,coords))

packs=defaultdict(dict)
for k,r in rows.items():
    cc=r[3]
    if len(shapes[k])!=1:
        stats[cc]['no unique building']+=1
        continue
    oid,coords=shapes[k][0]
    tags=objects[oid]['tags']
    direct=(cc in ('JP','KR','US') and oid==k and k.startswith('w') and
            tags.get('religion')=='muslim' and tags.get('amenity')=='place_of_worship')
    reason=reject(coords,allow_concave=direct)
    if reason:
        stats[cc][reason]+=1
        if cc in ('KR','KP','JP'): print(cc,k,r[4],reason)
        continue
    stats[cc]['used '+k[0]]+=1
    packs[cc][k]=[int(oid[1:]),[[lat,lon] for lon,lat in coords]]
for cc in sorted(stats):
    print(cc,sum(stats[cc].values()),len(packs[cc]),dict(stats[cc]))
    dest=root/('axes132-'+cc+'.json')
    if dest.exists() and len(packs[cc])<.95*len(json.loads(dest.read_bytes())['items']):
        raise ValueError('Unexpected coverage loss '+cc)
    dest.write_text(json.dumps(dict(source='© OpenStreetMap contributors via Overpass, ODbL 1.0',
            url='https://www.openstreetmap.org/copyright',cc=cc,items=packs[cc]),sort_keys=True,separators=(',',':'))+'\n')
