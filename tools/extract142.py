"""Run with a Geofabrik Turkey extract. Derived records © OpenStreetMap contributors, ODbL."""
import osmium as osm,sys,json,math
from pathlib import Path
from shapely import Polygon
from footprint132 import reject
fields='addr:housenumber addr:postcode height building:material construction_date opening_date ref:diyanet capacity addr:place architect:en patron founder builder name name:tr alt_name old_name start_date architect architect:tr heritage operator wikidata wikimedia_commons image wikipedia building:levels wheelchair female toilets ablution opening_hours addr:street addr:neighbourhood addr:district addr:city denomination building'.split()
def extract(src):
 f=osm.filter.TagFilter(('building','mosque'),('amenity','place_of_worship'),('religion','muslim'))
 for o in osm.FileProcessor(src,osm.osm.NODE|osm.osm.WAY).with_locations('sparse_mem_array').with_filter(f):
  t=o.tags
  if t.get('access') in ('private','no','customers') or t.get('religion','muslim')!='muslim' or t.get('disused')=='yes':continue
  if t.get('building')!='mosque' and not(t.get('amenity')=='place_of_worship' and t.get('religion')=='muslim'):continue
  poly=None
  if o.is_node():y,x=o.location.lat,o.location.lon
  else:
   if not o.is_closed() or len(o.nodes)>800:continue
   try:q=[(n.lon,n.lat) for n in o.nodes]
   except osm.InvalidLocationError:continue
   shape=Polygon(q)
   if not shape.is_valid or shape.is_empty:continue
   x,y=shape.centroid.coords[0]
   if t.get('building') in ('mosque','yes','religious') and not reject(q):
    poly=[[round(b*1e6),round(a*1e6)] for a,b in q]
  if not(35.65<y<42.2 and 25.6<x<44.9):continue
  yield (o.type_str()+str(o.id),round(y*1e6),round(x*1e6),{k:t[k] for k in fields if k in t and len(t[k])<=250},poly)
if __name__=='__main__':
 with open(sys.argv[2],'w') as out:
  for r in extract(sys.argv[1]):print(json.dumps(r,ensure_ascii=False,separators=(',',':')),file=out)
