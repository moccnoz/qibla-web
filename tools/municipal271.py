"""Propose names for manual review only. Usage: municipal271.py camiler.csv display_names.json
Download: https://acikveri.konya.bel.tr/dataset/camiler (Konya BŞB, CC BY 4.0).
Uses a local projection for Konya. Inputs follow tr20/index row order.
"""
import csv,json,re,sys
from pathlib import Path
from shapely import Point,STRtree
def read(n):return json.loads(Path('public/atlas',n+'.json').read_bytes())
t=read('tr20/index');names=json.loads(Path(sys.argv[2]).read_bytes());patch=read('updates142')
pts=[Point(r[2]*.1112,r[3]*.088) for r in t['r']]
tr=STRtree(pts)
mun=list(csv.reader(open(sys.argv[1],encoding='utf-8-sig'),delimiter=';'))[1:]
loc=[Point(float(y)*111200,float(x)*88000) for n,y,x in mun];tree=STRtree(loc)
def norm(s):return re.sub(' +',' ',s.lower().replace('i̇','i').replace('camii','cami').strip())
linked={v.get('peer') for v in patch.values()}
new={}
for i,r in enumerate(t['r']):
 k,_,y,x,dist,f=r[:6]
 if not k.startswith('e') or names[i] or k in patch or k in linked or f&4 or t['d'][dist][0]!='Konya':continue
 hits=tree.query(pts[i],predicate='dwithin',distance=65)
 if len(hits)!=1:continue
 j=hits[0];m=pts[i].distance(loc[j]);n=mun[j][0];peers=[h for h in tr.query(loc[j],predicate='dwithin',distance=55) if h!=i]
 if m>24 or len(peers)!=1:continue
 h=peers[0];peer,name,_,_,dd,ff=t['r'][h][:6]
 gap=pts[i].distance(pts[h])
 if peer in linked or not peer.startswith('w') or dd!=dist or ff&4 or gap>18 or not name or norm(name) not in (norm(n),norm(n).split('mahallesi ')[-1]) or len(name)<8:continue
 new[k]=dict(peer=peer,hint=name,d=round(gap,1),municipal271=' '.join(n.split()),distance271=round(m,1))
 linked.add(peer)
print(json.dumps(new,ensure_ascii=False))
