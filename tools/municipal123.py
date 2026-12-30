"""Run from project root with path to unmodified municipal snapshots. Requires pyproj."""
from pathlib import Path
from pyproj import Transformer
import collections,csv,json,re,sys,unicodedata,math
D=Path(sys.argv[1]);A=Path('public/atlas');B=A/'profiles121'
def read(p):return json.loads(p.read_text())
def save(p,v):p.write_text(json.dumps(v,ensure_ascii=False,separators=(',',':'))+'\n')
def fold(s):return re.sub('[^a-z0-9]','',unicodedata.normalize('NFKD',s.lower().replace('ı','i')))
def stem(s):return re.sub('mahallesi|koyu|camii?$|camisi$','',fold(s))
def title(s):return re.sub(r' C\.$',' Camii',s.strip()).replace('İ','i').replace('I','ı').lower().replace('i','İ').title().replace('i̇','i')
t=read(A/'tr20/index.json');labels=read(B/'labels.json');parts=[read(B/f'{i}.json') for i in range(32)]
sites=collections.defaultdict(list);points=collections.defaultdict(list)
def cell(y,x):return int(y*500),int(x*500)
def close(grid,y,x,r):
 i,j=cell(y,x)
 return sorted((d,k) for a in range(i-1,i+2) for b in range(j-1,j+2) for v,u,k in grid[a,b] if (d:=math.hypot((y-v)*111200,(x-u)*84000))<=r)
for k,n,y,x,*a in t['r']:sites[cell(y/1e6,x/1e6)].append((y/1e6,x/1e6,k))
def add(y,x,src,name,d='',addr=''):
 if len(stem(name))>=4 and not re.search('mescit|mescid|insaat|lojman|yikik|arsasi|tuvalet',fold(name)):
  points[cell(y,x)].append((y,x,(src,name,d,addr)))
tr=Transformer.from_crs(2320,4326,always_xy=True)
for r in read(D/'dini-tesisler.data'):
 if r['diniTesisTipi']!='CAMİ' or not r['geometry'] or not r['adi']:continue
 g=json.loads(r['geometry']);v=g['SDO_POINT']
 if not v or g['SDO_SRID']!=2320:continue
 x,y=tr.transform(v['X'],v['Y']);add(y,x,'Bursa',title(r['adi']),r['ilce'],title(r['mahalle'] or ''))
for r in list(csv.reader((D/'ibadethaneler.data').open(),delimiter=';'))[1:]:
 if len(r)==4 and r[2] and r[3]:add(float(r[2]),float(r[3]),'Tuzla',title(r[0]),'Tuzla',r[1])
for f in read(D/'camiler.data')['features']:
 g=f['geometry'];n=f['properties'].get('NITELIK_AD')
 if g['type']!='Polygon' or not n:continue
 a=g['coordinates'][0][:-1]
 if a:add(sum(v[1] for v in a)/len(a),sum(v[0] for v in a)/len(a),'Konya',n)
names=read(D/'names.json')
assert len(names)==len(t['r'])
missing={row[0] for row,n in zip(t['r'],names) if not n}
count=collections.Counter()
for k,n,v,u,d,flags,*rest in t['r']:
 p,b=t['d'][d];y,x=v/1e6,u/1e6
 if flags&4 or p not in ('Bursa','Konya','İstanbul'):continue
 a=close(points,y,x,70)
 if len(a)!=1 or a[0][0]>28 or len(close(sites,y,x,75))!=1:continue
 dist,(src,name,town,addr)=a[0]
 if (town and fold(town)!=fold(b)) or (src!='Tuzla' and src!=p):continue
 unknown=k in missing and (not labels.get(k,[''])[0] or 'city123' in parts[int(k[1:])%32].get(k,[0,0,{}])[2])
 if unknown:
  if dist>20 or len(stem(name))<5:continue
  labels.setdefault(k,['','',v,u])[0]=name
 elif not stem(n) or stem(n)!=stem(name):continue
 r=parts[int(k[1:])%32].setdefault(k,[v,u,{}])[2]
 r['city123']=[src,name,addr,round(dist),int(unknown)]
 count[src,unknown]+=1
 if unknown:print(k,name,round(dist))
print(count)
for i,part in enumerate(parts):save(B/f'{i}.json',part)
save(B/'labels.json',labels)
