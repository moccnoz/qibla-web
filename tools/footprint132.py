"""Quality gates shared by the PBF and Overpass importers. Input is lon,lat."""
import math
from shapely import Polygon

def reject(coords):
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
