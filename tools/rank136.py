"""Static location crosswalk, Turkish construction years and estimated footprint leaders."""
import json,math,re
from pathlib import Path
A=Path(__file__).resolve().parents[1]/'public/atlas'
def read(n):return json.loads((A/n).read_text())
d=read('tr20/index.json')
rows={r[0]:r for r in d['r']}
provs=list(read('tr20/stats.json')['areas'])
groups=read('global129.json')
# Order of first appearance in the V129 selection. Use inventory IDs where available.
names=list(dict.fromkeys(r['name'][0] for g in groups.values() for r in g))
assert len(names)==36 and names[32]=='Büyük Çamlıca Camii'
geo="""SA 24.43917 39.61722
SA 24.46833 39.61083
SA 24.484086 39.578908
SA 25.469814 49.678468 w146812850
IN 10.212844 76.202076 w649442464
YE 15.35315 44.214894 r908271
IQ 30.3997 47.7339
IQ 32.02913 44.40074 r15610020
TR w102165117
TR r7840464
EG 30.01000 31.23306
TN 35.68165 10.10386
SY 33.511457 36.306674 r4240394
UZ 39.777 64.41
TR 36.8646 39.0312
ES 37.87886 -4.7794
IQ 34.20583 43.87972
EG 30.02889 31.24944
SA 21.4225 39.8262
PS 31.77611 35.23583
SA 21.35444 39.96667
KZ 51.072761 71.410213 r18901938
TR e2174122
SA 21.415272 39.877797
RU 55.77896 37.626992 w128264422
KZ 51.125433 71.472173 w240860325
TR w865322627
AE 24.41249 54.475
OM 23.58389 58.38917
DZ 36.734441 3.140343 w226928471
PK 33.729746 73.038046 n8897406796
ID -6.17015 106.83108 r9627236
TR r7534888
MY 2.936067 101.689055 r8518759
MA 33.608635 -7.632555
EG 29.89222 31.67306"""
def tr(k):
 r=rows[k];p=d['d'][r[4]][0]
 return ['TR',p,r[2]/1e6,r[3]/1e6,k]
locations={}
assert names=='Kubâ Mescidi|Mescid-i Nebevî|Mescid-i Kıbleteyn|Cüvâsâ Camii|Çeraman Cuma Camii|Sanâ Ulu Camii|Basra Ulu Camii|Kûfe Ulu Camii|Habib-i Neccar Camii|Diyarbakır Ulu Camii|Amr b. Âs Camii|Kayrevan Ulu Camii|Emeviyye Camii|Buhara İlk Cuma Camii|Harran Ulu Camii|Kurtuba Ulu Camii|Sâmerrâ Ulu Camii|İbn Tolun Camii|Mescid-i Harâm|Mescid-i Aksâ|Nemire Mescidi|Astana Ulu Camii|Abdülhamid Han Camii|Hayf Mescidi|Moskova Merkez Camii|Hazret Sultan Camii|Taksim Camii|Şeyh Zayed Büyük Camii|Sultan Kâbus Ulu Camii|Cezayir Ulu Camii|Faysal Camii|İstiklal Camii|Büyük Çamlıca Camii|Putra Camii|II. Hasan Camii|Mısır Ulu Camii'.split('|')
for i,line in enumerate(geo.splitlines()):
 cc,*rest=line.split()
 t=tr(rest[0]) if len(rest)==1 else [cc,'Şanlıurfa' if cc=='TR' else '',float(rest[0]),float(rest[1]),rest[2] if len(rest)>2 else 'p'+str(6100000000000000+i)]
 locations[names[i]]=t
assert len(locations)==36
def record(k,n,en,v,src,note,eng):
 g=tr(k)
 return dict(name=[n,en],location=[g[1]+', Türkiye']*2,geo=g,value=v,source=src,note=[note,eng])
total=[]
for args in [
 ('r7534888','Büyük Çamlıca Camii','Grand Çamlıca Mosque',18000,'https://www.aa.com.tr/tr/turkiye/cumhurbaskani-erdogan-ibadet-mekanlarini-bombalamanin-adi-cihat-degil-terordur/1468917','Cami ve iç avludaki toplam ibadet alanı.','Prayer area including the inner courtyard.'),
 ('r1653339','Sabancı Merkez Camii','Sabancı Central Mosque',6600,'https://www.aa.com.tr/tr/ramazan-2017/sabanci-merkez-camisinde-ramazan-coskusu-yasanacak/826602','Son cemaat yeri dahil.','Includes the entrance portico.'),
 ('w26434413','Bursa Ulu Camii','Grand Mosque of Bursa',3795,'https://alanbaskanligi.bursa.bel.tr/ulu-cami/','69 × 55 metrelik plan.','69 × 55 m plan.'),
 ('r3376582','Selimiye Camii','Selimiye Mosque',2475,'https://www.edirne.gov.tr/selimiye-camii','Caminin tamamı. İç bölüm 1.620 m².','Entire mosque. The interior is 1,620 m².')]:
 total.append(dict(record(*args),scope='reported'))
started=[]
for k,o in read('profiles91.json').items():
 if k not in rows or k in {v[4] for v in locations.values()}:continue
 name=rows[k][1]
 if not re.search('cami|câmi|mesci',name.lower()):continue
 for lang,b in o.get('box',{}).items():
  y=b.get('started')
  if type(y)!=int or not 622<=y<=2026:continue
  started.append(record(k,name,name,y,f"https://{lang}.wikipedia.org/w/index.php?oldid={b['id']}",'Kaynakta verilen inşa başlangıcı.','Construction start according to the source.'));break
buildings={k for f in A.glob('local91-*.json') for k,v in json.loads(f.read_text())['items'].items() if v.get('tags',{}).get('building')=='mosque'}
foot=[]
for i,pr in enumerate(provs):
 out=[]
 for k,p in read(f'tr20/{i}.json').items():
  r=rows.get(k)
  if k not in buildings or not r or not k.startswith(('w','r')) or r[5]&12 or not re.search('cami|câmi',r[1].lower()) or re.search('mescit|mescid|mezarl|inşaat|tuvalet|şadırvan|otopark',r[1].lower()):continue
  if len(p)<8 or len(p)%2 or p[:2]!=p[-2:]:continue
  # Local tangent-plane area of the inventory's stored exterior ring.
  v=round(abs(sum(p[j]*p[j+3]-p[j+1]*p[j+2] for j in range(0,len(p)-2,2)))*.5*.11132**2*math.cos(math.radians(r[2]/1e6)))
  if not 50<=v<=18000:continue
  assert tr(k)[1]==pr
  out.append([v,r[1],tr(k),d['d'][r[4]][1]])
 chosen=[]
 for rec in sorted(out,reverse=True):
  _,name,(_,_,lat,lon,_),_=rec
  if any(math.hypot(lat-g[2],(lon-g[3])*.77)<.00065 for _,_,g,_ in chosen):continue
  chosen.append(rec)
  if len(chosen)==20:break
 foot.extend(chosen)
print(len(started),len(set(x['geo'][1] for x in started)),len(foot),len(set(x[2][1] for x in foot)))
(A/'rank136.json').write_text(json.dumps(dict(locations=locations,started=started,total=total,foot=foot),ensure_ascii=False,separators=(',',':'))+'\n')
