"""Run from repository root. Optional argument is a CSV output path."""
from pathlib import Path
import json,csv,sys,collections
A=Path('public/atlas')
def read(name):return json.loads((A/(name+'.json')).read_text())
t=read('tr20/index');town=read('town125');labels=read('profiles121/labels')
profiles={k:v[2] for i in range(32) for k,v in read(f'profiles121/{i}').items()}
credits=read('facades102/credits')['images']
header=['Kimlik','İl','İlçe','Ad veya öneri','Eşleşme','Wikidata','Kültür Envanteri','TDV','Tarih','Mimar','Bani','Yakın yerleşim','Yakın kayıt','Görsel','Lisans','Fotoğraf sahibi']
out=[];counts=collections.Counter()
for k,n,y,x,d,f,*rest in t['r']:
 r=profiles.get(k,{});info=r.get('wd128',{});peer=r.get('peer128');local=r.get('place128');photo=town.get(k,{}) if info else {}
 if not info and not peer and not local:continue
 assert not f&4
 counts.update(field for field in ('peer128','wd128','place128') if field in r)
 for field in ['year','architect','patron','style','ke','tdv','heritage']:
  if info.get(field):counts[field]+=1
 if photo.get('q'):
  assert photo['q']==info['q'] and credits[photo['hash']]['url']==photo['url']
  assert (A/'facades102'/(photo['hash']+'.webp')).is_file()
  counts['photo']+=1
 if peer or info.get('candidate'):
  assert labels[k][0]==(peer[0] if peer else info['n'])
  counts['suggestion']+=1
 def localized(field):
  v=info.get(field,{});return v.get('tr') or v.get('en','')
 def ref(field,base):return base+info[field] if field in info else ''
 out.append([k,*t['d'][d],info.get('n',peer[0] if peer else n),'Olası tekrar' if peer else 'Ad önerisi' if info.get('candidate') else 'Yapı' if info else 'Yakın yerleşim',
  ref('q','https://www.wikidata.org/wiki/'),ref('ke','https://kulturenvanteri.com/yer/?p='),ref('tdv','https://islamansiklopedisi.org.tr/'),info.get('year',''),localized('architect'),localized('patron'),local[0] if local else '',peer[1] if peer else '',photo.get('url',''),photo.get('license',''),photo.get('by','')])
print(len(out),counts)
if len(sys.argv)>1:
 with open(sys.argv[1],'w',encoding='utf-8-sig',newline='') as file:
  w=csv.writer(file,delimiter=';');w.writerow(header)
  for row in out:w.writerow(["'"+str(v) if str(v).lstrip().startswith(('=','+','-','@')) else v for v in row])
