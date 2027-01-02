"""Cross-check map updates, photo credits and static guides. Counts are map rows, not official totals."""
import csv, json, sys, collections
from pathlib import Path
A=Path('public/atlas')
def read(n):return json.loads((A/(n+'.json')).read_bytes())
t=read('tr20/index')
patch=read('updates142')
inline=(A/'turkey20.js').read_text().split('const changes142=',1)[1].split('\n',1)[0]
assert json.loads(inline.rstrip(';'))==patch
ids={r[0] for r in t['r']}
assert patch.keys()<=ids and len(t['a'])==len(t['r'])==len(ids)
credits=read('facades102/credits')['images']
assert set(credits)==set(read('facades102')['hashes'])
for k,v in credits.items():
 assert v['by'] and v['license'] and v['url'].startswith('https://') and (A/'facades102'/(k+'.webp')).read_bytes()[8:12]==b'WEBP',k
pics={**read('photos101'),**read('town125')}
gallery=read('gallery250')
facts=read('facts120')
profiles=read('profiles91')
for p in (A/'profiles121').glob('[0-9]*.json'):profiles.update(json.loads(p.read_bytes()))
interior=read('interior121')
rows=collections.defaultdict(collections.Counter)
for r,v in zip(t['r'],t['a']):
 k,n,y,x,d,f=r[:6]
 m=rows[t['d'][d][0]];p=patch.get(k,{})
 if 'axis' in p:
  assert 0<=p['axis']<=180 and len(p['poly'])>=4 and p['poly'][0]==p['poly'][-1],k
  m['new']+=v is None
  v=p['axis']*10000
 if p.get('peer'):assert p['peer'] in ids and 0<=p['d']<=18
 m.update(office284=bool(p.get("office284")),cover285=bool(pics.get(k,{}).get("cover285")),office283=bool(p.get("office283")),cover283=bool(pics.get(k,{}).get("cover283")),office278=bool(p.get("office278")),reverse278=bool(p.get("reverse278")),cover277=bool(pics.get(k,{}).get("cover277")),municipal271=bool(p.get('municipal271')),cover272=bool(pics.get(k,{}).get('source272')),near265=bool(p.get('near265')),gallery266=bool(gallery.get(k,{}).get('gallery266')),wd259=bool(p.get('q259')),cover260=bool(pics.get(k,{}).get('cover260')),gallery260=bool(gallery.get(k,{}).get('cover260')),near251=bool(p.get('near251')),related207=bool(p.get('related207')),estimated201=bool(p.get('estimated201')),near201=bool(p.get('near201')),total=1,axis=v is not None,facts=k in facts,profile=k in profiles,pic=pics.get(k,{}).get('hash') in credits,inside=k in interior,source=bool(p.get('name')),hint=bool(p.get('hint')))
assert len(rows)==81
site=Path('public/sitemap.xml').read_text()
pages=list(Path('public/tr/camiler').rglob('index.html'))
for doc in pages:
 url='https://qible.app/'+str(doc.parent.relative_to('public'))+'/'
 assert site.count('<loc>'+url+'</loc>')==1 and url in doc.read_text(),doc
total=sum(rows.values(),collections.Counter())
print(len(pages),len(credits),total)
with open(sys.argv[1],'w',encoding='utf-8-sig',newline='') as out:
 writer=csv.writer(out)
 writer.writerow('İl,Harita kaydı,Eksen mevcut,V200–V250 ek eksen,OSM ek bilgisi,Profil kaydı,Lisanslı önizlemeyle eşleşen,İç fotoğraf kaydı,V200 kaynak adı,Toplam ad önerisi,V201 ek eksen,V201 ad önerisi,V207 ek eksen,V251 ad önerisi,V259 Wikidata önerisi,V260 kapak,V260 galeri,V265 ad önerisi,V266 galeri,V271 belediye ad önerisi,V272 yeni kapak,V277 yeni kapak,V278 müftülük önerisi,V278 yakın bina önerisi,V283 ad önerisi,V283 kapak,V284 ad önerisi,V285 kapak'.split(','))
 for city,m in sorted(rows.items())+[('Türkiye',total)]:
  writer.writerow([city]+[m[key] for key in 'total axis new facts profile pic inside source hint estimated201 near201 related207 near251 wd259 cover260 gallery260 near265 gallery266 municipal271 cover272 cover277 office278 reverse278 office283 cover283 office284 cover285'.split()])
