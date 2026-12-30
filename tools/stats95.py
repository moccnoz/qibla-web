"""Build local selection paths and city allowlist. Run from project root.
Inputs: Natural Earth 110m admin 0 countries GeoJSON, GeoNames cities15000.zip, Natural Earth 50m admin 0 countries GeoJSON.
"""
import json,sys,zipfile
from pathlib import Path
root=Path('public/atlas')
def save(name,data):
 (root/name).write_text(json.dumps(data,separators=(',',':'))+'\n')
world=json.load(open(sys.argv[1]))
paths={}
for feature in world['features']:
 p=feature['properties']
 code=p['ISO_A2_EH']
 if code=='AQ':continue
 g=feature['geometry']
 for poly in ([g['coordinates']] if g['type']=='Polygon' else g['coordinates']):
  for ring in poly:
   path='M'+' '.join(str(round((180+lon)*5))+','+str(round((85-lat)*5)) for lon,lat in ring)+'Z'
   paths[code]=paths.get(code,'')+path
# Add small territories absent at 110m. Keep tiny islands tappable as dots.
extra=json.load(open(sys.argv[3]))
for feature in extra['features']:
 code=feature['properties']['ISO_A2_EH']
 if code in paths or code=='AQ':continue
 g=feature['geometry']
 polys=[g['coordinates']] if g['type']=='Polygon' else g['coordinates']
 def size(poly):
  xs,ys=zip(*poly[0])
  return (max(xs)-min(xs))*(max(ys)-min(ys))
 largest=max(polys,key=size)
 if size(largest)<.65:
  xs,ys=zip(*largest[0])
  x=round((180+(min(xs)+max(xs))/2)*5)
  y=round((85-(min(ys)+max(ys))/2)*5)
  paths[code]=f'M{x-3},{y}a3,3 0 1,0 6,0a3,3 0 1,0 -6,0Z'
 else:
  paths[code]=''
  for poly in polys:
   points=list(dict.fromkeys((round((180+lon)*5),round((85-lat)*5)) for lon,lat in poly[0]))
   if len(points)>2:paths[code]+='M'+' '.join(f'{x},{y}' for x,y in points)+'Z'
save('countries95.json',paths)
rows=sum([json.loads((root/n).read_text()) for n in ['metros87.json','trCities88.json']],[])
ids={r[4]:r[1] for r in rows}
cities=[]
with zipfile.ZipFile(sys.argv[2]) as z:
 for line in z.open('cities15000.txt'):
  r=line.decode().split('\t')
  if ids.get(int(r[0]))==r[8] and (r[7] in ('PPLA','PPLC') or r[7]=='PPLA2' and r[8]!='TR'):
   cities.append(int(r[0]))
assert {745044,2988507}<=set(cities)
save('centers95.json',sorted(cities))
print(len(paths),len(cities))
