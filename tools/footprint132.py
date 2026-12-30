"""Quality gates shared by the PBF and Overpass importers. Input is lon,lat."""
import math
from shapely import Polygon

def reject(coords, allow_concave=False):
    x,y=coords[0]
    scale=111320*math.cos(math.radians(y))
    p=Polygon([((lng-x)*scale,(lat-y)*111320) for lng,lat in coords])
    box=p.minimum_rotated_rectangle
    if not 18<=p.area<=60000: return 'area'
    def lines(poly):
        a=list(poly.exterior.coords)
        for (x,y),(u,v) in zip(a,a[1:]):
            yield math.atan2(u-x,v-y),math.hypot(u-x,v-y)
    angle=next(lines(box))[0]
    if p.area/box.area<.66:
        # Irregular plans require strong support for both perpendicular axes.
        if not allow_concave or p.area/box.area<.43 or not 45<=p.area<=15000:return 'area'
        aligned=[(a,l) for a,l in lines(p) if abs(math.sin(2*(a-angle)))<.105]
        if sum(l for _,l in aligned)<.93*p.length:return 'area'
        for f in (math.sin,math.cos):
            if sum(l for a,l in aligned if abs(f(a-angle))>.99)<.16*p.length:return 'area'
    if sum(l for a,l in lines(p) if abs(math.sin(2*(a-angle)))<.275)<p.length*.57:
        return 'weak axis'
