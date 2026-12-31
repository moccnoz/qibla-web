"""Stage anonymous building envelopes around existing mosque points. Never used for indoor bearings."""
import osmium as osm, sys, collections, json, re
from shapely import Polygon,Point
from atlas142 import load,axis,km,clean
from footprint132 import reject
def scan(src):
 t=load('tr20/index');patch=load('updates142');grid=collections.defaultdict(list)
 for r,a in zip(t['r'],t['a']):
  k,n,y,x,d,f=r[:6]
  if f&5 or a is not None or 'axis' in patch.get(k,{}) or not clean(n) or not re.search('cam[iı]',n,re.I):continue
  for i in range(y//500-1,y//500+2):
   for j in range(x//500-1,x//500+2):grid[i,j].append(r)
 filt=osm.filter.TagFilter(('building','yes'),('building','religious'))
 seen=collections.defaultdict(list)
 for o in osm.FileProcessor(src,osm.osm.NODE|osm.osm.WAY).with_locations('sparse_mem_array').with_filter(filt):
  if not o.is_way() or not o.is_closed() or not 5<=len(o.nodes)<=65:continue
  try:
   p=o.nodes[0];near=grid.get((int(p.lat*2000),int(p.lon*2000)))
   if not near:continue
   q=[(v.lon,v.lat) for v in o.nodes]
  except osm.InvalidLocationError:continue
  tags=o.tags
  if any(key in tags for key in ['shop','office','tourism','craft','healthcare','leisure','industrial','disused','historic','access','name','building:use','landuse','amenity','religion','addr:housenumber']):continue
  g=[[round(y*1e6),round(x*1e6)] for x,y in q]
  poly=Polygon(g)
  if not poly.is_valid or not 9000<poly.area<170000:continue
  hits=[r for r in near if poly.contains(Point(*r[2:4]))]
  if len(hits)!=1:continue
  k,n,y,x=hits[0][:4]
  if km(y,x,*poly.centroid.coords[0])>5 or poly.exterior.distance(Point(y,x))<34 or reject(q):continue
  a=axis(g,y,x)
  if a is None:continue
  seen[k].append(dict(way='w'+str(o.id),axis=a,poly=g,estimated201=True))
 from shapely import STRtree
 points=[Point(*r[2:4]) for r in t['r']]
 tree=STRtree(points)
 return {r[0]:seen[r[0]][0] for j,r in enumerate(t['r']) if len(seen.get(r[0],()))==1 and len(tree.query(points[j],predicate='dwithin',distance=410))==1}
if __name__=='__main__':
 data=scan(sys.argv[1]);print(len(data));json.dump(data,open(sys.argv[2],'w'))
