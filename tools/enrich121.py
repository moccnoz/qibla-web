"""Inputs: V120 Locale52 preview names and public source snapshots detailed in V121.md."""
import sys,re,zipfile,json,math,csv,unicodedata,collections,xml.etree.ElementTree as ET
from pathlib import Path
F=Path(sys.argv[1]);A=Path('public/atlas');B=A/'profiles121';B.mkdir(exist_ok=True)
def save(f,x):f.write_text(json.dumps(x,ensure_ascii=False,separators=(',',':'))+'\n')
tr=json.loads((A/'tr20/index.json').read_text());rows=tr['r'];names=json.loads((F/'names.json').read_text())
assert len(rows)==len(names)==78354
def fold(s):return re.sub('[^a-z0-9]+',' ',unicodedata.normalize('NFD',s.lower().replace('ı','i')).encode('ascii','ignore').decode()).strip()
def dist(y,x,v,u):return math.hypot((v-y)*111200,(u-x)*111200*math.cos(math.radians(y)))
class Nearby:
 def __init__(self,scale):self.grid=collections.defaultdict(list);self.scale=scale
 def add(self,y,x,o):self.grid[int(y*self.scale),int(x*self.scale)].append((y,x,o))
 def near(self,y,x,r):
  assert r*self.scale<79000
  i=int(y*self.scale);j=int(x*self.scale)
  return sorted((d,o) for a in range(i-1,i+2) for b in range(j-1,j+2) for v,u,o in self.grid.get((a,b),[]) if (d:=dist(y,x,v,u))<=r)
geo=Nearby(100);sbb=Nearby(500);mosques=Nearby(500)
for r in rows:mosques.add(r[2]/1e6,r[3]/1e6,r[0])
with zipfile.ZipFile(F/'TR.zip') as archive:
 for line in archive.open('TR.txt'):
  a=line.decode().split('\t')
  if a[7] in ('PPL','PPLX','PPLA3','PPLA2','PPLL') and a[8]=='TR':
   geo.add(float(a[4]),float(a[5]),(a[1],int(a[0])))
with zipfile.ZipFile(F/'sakarya.kmz') as archive:
 root=ET.fromstring(archive.read(next(s for s in archive.namelist() if s.endswith('.kml'))))
 for pm in root.findall('.//{*}Placemark'):
  t=dict(re.findall(r'<td>(\w+)</td>\s*<td>([^<]*)</td>',pm.findtext('{*}description')))
  x,y,_=map(float,pm.findtext('.//{*}coordinates').split(','))
  if t.get('ad') and t.get('kategori')=='Cami':sbb.add(y,x,(t['ad'],t['ilce'],t['mahalle'],int(t['objectid'])))
address={'e'+r['id']:r for r in csv.DictReader((F/'camim.csv').open())}
# Manually screened unique neighbours only. Exclude shops, courses and streets.
approved=set("w257734164 w711330931 w309362780 w817209961 w332367017 w432557655 w1171996461 w361613567 w945959940 w1238315091 w1388310259 w510750193 w787255739 w693737078 w785367244 w144327104 w308720008 w452232894 w683787854 w369279943 w327930316 w997705633 w531218117 w702644138 w735089537 w774665932 w588006654 w659099817".split())
used={k for r in rows for k in [r[0]]+(r[6].split(',') if len(r)>6 and r[6] else [])}
orphan=Nearby(500)
for uid,t in address.items():
 if uid not in used:orphan.add(float(t['latitude']),float(t['longitude']),uid)
parts=[{} for _ in range(32)];index={};stats=collections.Counter();nearby={}
for j,r in enumerate(rows):
 k,n,lat,lon,i,flags=r[:6];a,b=tr['d'][i];y,x=lat/1e6,lon/1e6
 if flags&4:continue
 record={};candidate='';place=''
 if a=='Sakarya':
  hits=sbb.near(y,x,70)
  if len(hits)==1 and hits[0][0]<25:
   d,(name,district,neighborhood,oid)=hits[0]
   if fold(district)==fold(b) and len(mosques.near(y,x,80))==1 and len(fold(name))>6 and 'cami' in fold(name):
    record['s']=[name,neighborhood,oid,round(d)]
    if not names[j]:candidate=name
 if k in approved and not names[j] and not candidate:
  hits=orphan.near(y,x,80)
  if len(hits)==1 and hits[0][0]<14 and len(mosques.near(y,x,80))==1:
   delta,uid=hits[0];t=address[uid]
   if fold(a) in fold(t['formatted_address']):
    candidate=t['name'];record['h']=[candidate,int(uid[1:]),round(delta)]
 ids=[k]+(r[6].split(',') if len(r)>6 and r[6] else [])
 for uid in ids:
  if uid not in address:continue
  row=address[uid];delta=dist(y,x,float(row['latitude']),float(row['longitude']))
  if delta>(1 if uid==k else 32):continue
  txt=row['formatted_address'].split(', Türkiye')[0].strip()
  if not txt or fold(a) not in fold(txt) or ',' not in txt or '<' in txt or '@' in txt or re.search(r'\d{8,}',txt):continue
  if re.match(r'^[A-Z0-9]{3,8}\+[A-Z0-9]+,',txt):continue
  record['a']=[txt,int(uid[1:])]
  if not names[j]:place=txt.split(',')[0]
  break
 if not names[j] and not candidate and not place:
  hits=geo.near(y,x,700)
  if hits and hits[0][0]<=400 and (len(hits)==1 or hits[1][0]-hits[0][0]>100):
   d,(label,gid)=hits[0]
   if 2<len(label)<60:
    place=label;record['g']=[label,gid,round(d)]
 if record:
  parts[int(k[1:])%32][k]=[lat,lon,record]
  stats.update(record.keys());stats['total']+=1
  if not names[j]:stats['unnamed']+=1
 if candidate or place:
  index[k]=[candidate,place,lat,lon];stats['candidate' if candidate else 'context']+=1
for i,p in enumerate(parts):save(B/f'{i}.json',p)
save(B/'labels.json',index);print(stats)
