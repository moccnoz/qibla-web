"""Only transfer a measured footprint to a named, contained, nearby duplicate with matching name."""
from atlas142 import load,km,norm,clean,save,axis
from shapely import Polygon,Point,STRtree
import sys,re
def landmark(s):
 s=re.sub(r"mahalles[iı]|mah\.?\s|köyü|merkez|koyu|köy|mh\.?",' ',s.lower().replace('i̇','i'))
 return norm(s)
t=load('tr20/index');updates=load('updates142');rows=t['r']
index={r[0]:r for r in t["r"]}
items=[(k,y,x,tags,g,Polygon(g)) for k,y,x,tags,g in map(__import__('json').loads,open(sys.argv[1])) if g and tags.get('building')=='mosque']
tree=STRtree([a[-1] for a in items]);extra={}
for r,v in zip(rows,t['a']):
 k,n,y,x,d,f=r[:6]
 if v!=None or k in updates or f&4 or not clean(n):continue
 hits=tree.query(Point(y,x),predicate='within')
 if len(hits)!=1:continue
 way,a,b,tags,g,poly=items[hits[0]]
 if km(y,x,a,b)>18 or way not in index or index[way][4]!=d or index[way][5]&4:continue
 if len(landmark(n))<5 or landmark(n)!=landmark(tags.get('name','')):continue
 angle=axis(g,y,x)
 if angle is not None:extra[k]=dict(axis=angle,way=way,poly=g)
print(len(extra));save(sys.argv[2],extra)
