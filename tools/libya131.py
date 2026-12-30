"""Build a conservative OSM footprint overlay for Qible's Libya snapshot."""
import json, math, sys
from pathlib import Path
from collections import Counter
import osmium
from shapely import Polygon, Point, STRtree

atlas = Path('public/atlas')
rows = {r[0]: r for f in (atlas/'regions45').glob('g*.json')
        for r in json.loads(f.read_bytes())['records'] if r[3]=='LY'}
nodes = [k for k in rows if k.startswith('n')]
points = [Point(rows[k][2]/1e6,rows[k][1]/1e6) for k in nodes]
index = STRtree(points)
out, reasons = {}, Counter()
matches = {}
def check(w):
    key = 'w'+str(w.id)
    direct = key in rows
    building = w.tags.get('building','')
    if building not in ('yes','mosque','religious','public','prayer_house','civic','place_of_worship'):
        return 'missing or unsuitable building tag'
    if not w.is_closed() or not 4 <= len(w.nodes) <= 256 or w.tags.get('ruins')=='yes':
        return 'incomplete'
    coords = [(n.lon,n.lat) for n in w.nodes]
    geo = Polygon(coords)
    if not geo.is_valid: return 'invalid'
    ids = index.query(geo,predicate='contains')
    if direct:
        row=rows[key]
        if not geo.covers(Point(row[2]/1e6,row[1]/1e6)): return 'outside'
        if w.tags.get('religion')!='muslim' and building!='mosque': return 'use'
    else:
        if len(ids)!=1 or building!='mosque' or w.tags.get('religion','muslim')!='muslim': return
        key=nodes[ids[0]]
        matches[key]=matches.get(key,0)+1
    x,y=coords[0]
    scale=111320*math.cos(math.radians(y))
    p=Polygon([((lng-x)*scale,(lat-y)*111320) for lng,lat in coords])
    box=p.minimum_rotated_rectangle
    if not 18<=p.area<=60000 or p.area/box.area<.66: return 'area'
    def lines(poly):
        a=list(poly.exterior.coords)
        for (x,y),(u,v) in zip(a,a[1:]):
            yield math.atan2(u-x,v-y),math.hypot(u-x,v-y)
    angle=next(lines(box))[0]
    if sum(l for a,l in lines(p) if abs(math.sin(2*(a-angle)))<.275)<p.length*.57:
        return 'weak axis'
    out[key]=[w.id,[[round(lat,7),round(lng,7)] for lng,lat in coords]]
    return 'used'
src=osmium.FileProcessor(sys.argv[1]).with_locations().with_filter(osmium.filter.EntityFilter(osmium.osm.WAY))
for w in src:
    key='w'+str(w.id)
    if key in rows or w.tags.get('building')=='mosque':
        reason=check(w)
        if key in rows: reasons[reason]+=1
for k,n in matches.items():
    if n!=1: out.pop(k,None)
print(len(rows),len(out),reasons,Counter(k[0] for k in out))
dest=atlas/'libya131.json'
if len(out)<500 or dest.exists() and len(out)<.95*len(json.loads(dest.read_bytes())['items']):
    raise ValueError('Unexpected coverage loss')
dest.write_text(json.dumps(dict(source='© OpenStreetMap contributors via Geofabrik, ODbL 1.0',
    url='https://download.geofabrik.de/africa/libya.html',items=out),sort_keys=True,separators=(',',':'))+'\n')
