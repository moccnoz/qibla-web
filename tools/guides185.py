"""Static, sourced guides. Only direct map identities with date or authorship and licensed images."""
from pathlib import Path
import re,json,math,unicodedata
from html import escape as h
from urllib.parse import quote
A=Path('public/atlas');base=Path('public/tr/camiler');base.mkdir(exist_ok=True)
def read(n):return json.loads((A/(n+'.json')).read_bytes())
def slug(text):return re.sub('[^a-z0-9]+','-',unicodedata.normalize('NFKD',text.lower().replace('ı','i')).encode('ascii','ignore').decode()).strip('-')
def bearing(y,x):
 a,b,l=map(math.radians,[y,21.4225,39.8262-x])
 return math.degrees(math.atan2(math.sin(l)*math.cos(b),math.cos(a)*math.sin(b)-math.sin(a)*math.cos(b)*math.cos(l)))%360
def fmt(n):return f'{n:.1f}'.replace('.',',')+'°'
t=read('tr20/index');photos=read('photos101');profiles=read('profiles91')
old={slug(re.search('<title>(.*?) kıble yönü',s).group(1)) for p in Path('public/rehber').glob('*/index.html') if '<title>' in (s:=p.read_text()) and re.search('<title>(.*?) kıble yönü',s)}
pages=[];used=set()
for r,v in zip(t['r'],t['a']):
 k,n,y,x,d,f=r[:6];city,town=t['d'][d]
 if f&12 or not n or not re.search('cami',n,re.I) or k not in profiles or k not in photos or v is None:continue
 o=profiles[k];info=o['f'];pic=photos[k];q=o['q']
 if (city=='İstanbul' and slug(n) in old) or q in used or pic['q']!=q or abs(y-o['y'])+abs(x-o['x'])>350:continue
 if not (A/'facades102'/(pic['hash']+'.webp')).exists():continue
 metadata=[(label,info[key]) for key,label in [('year','Kaynakta geçen tarih'),('architect','Mimar'),('patron','Bani'),('style','Üslup'),('material','Malzeme')] if info.get(key)]
 if not any(info.get(i) for i in ['year','architect','patron']):continue
 used.add(q);y/=1e6;x/=1e6
 b=bearing(y,x);a=v/1e4;gap=abs((a-b+90)%180-90)
 folder=slug(city+' '+town+' '+n)+'-'+k
 url='https://qible.app/tr/camiler/'+folder+'/'
 osm={'w':'way','n':'node','r':'relation'}[k[0]]
 path='/tr/#geo/'+osm+'/'+k[1:]+'/'+str(y)+'/'+str(x)+'/15/'+quote(n,safe='')+'/'+quote(town+', '+city,safe='')+'/TR'
 image='/atlas/facades102/'+pic['hash']+'.webp'
 place=town+', '+city
 title=n+' kıble yönü ve bina ekseni · '+place
 desc=f'{place} bölgesindeki {n} için kıble yönü {fmt(b)}, tahmini bina ekseni {fmt(a)}. Haritada konumu, açı farkını ve yapı bilgilerini inceleyin.'
 schema=dict(name=n,url=url,image='https://qible.app'+image,geo={'@type':'GeoCoordinates','latitude':y,'longitude':x},sameAs='https://www.wikidata.org/wiki/'+q)
 schema['@type']='Mosque'
 rows=''.join('<dt>'+label+'</dt><dd>'+h(str(value))+'</dd>' for label,value in metadata)
 link='https://www.openstreetmap.org/'+osm+'/'+k[1:]
 html=f'''<p>{h(place)}</p><h1>{h(n)}</h1>
 <figure><img src="{image}" alt="{h(n)} için kaynak fotoğrafı"><figcaption><a href="{h(pic['url'])}">{h(pic['by'])}</a> · <a href="{h(pic['link'])}">{h(pic['license'])}</a> · Wikimedia Commons, boyutlandırılmış önizleme</figcaption></figure>
 <h2>Kıble yönü kaç derece?</h2>
 <p>Gerçek kuzeyden saat yönünde <strong>{fmt(b)}</strong>. Bu açı, caminin kayıtlı konumundan Kâbe’ye giden büyük dairenin başlangıç yönüdür.</p>
 <a class="go" href="{path}">Haritada incele →</a>
 <h2>Bina ile kıble arasındaki fark</h2>
 <p>Haritadaki bina izinden hesaplanan eksen {fmt(a)}, kıbleyle arasındaki en küçük fark {fmt(gap)}. Saflar binanın duvarlarına paralel olmayabilir. Bu ölçüm tek başına içerideki namaz yönünü doğrulamaz.</p>
 <h2>Yapı künyesi</h2><dl>{rows}</dl>
 <p>Tarih, ilk kuruluşu veya daha sonraki bir yapıyı anlatabilir. <a href="https://www.wikidata.org/wiki/{q}">Wikidata</a> · <a href="{link}">© OpenStreetMap katkıcıları</a></p>'''
 pages.append((city,town,n,folder,title,desc,url,html,schema))
def write(folder,title,desc,url,html,schema):
 dest=base/folder;dest.mkdir(exist_ok=True)
 ld=json.dumps({'@context':'https://schema.org',**schema},ensure_ascii=False).replace('<',r'\u003c')
 (dest/'index.html').write_text(f'''<!doctype html><html lang="tr"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>{h(title)} | Qible</title>
<meta name="description" content="{h(desc)}"><link rel="canonical" href="{url}"><meta property="og:title" content="{h(title)}"><meta property="og:url" content="{url}"><meta property="og:description" content="{h(desc)}"><link rel="stylesheet" href="/tr/camiler/guide.css"><script type="application/ld+json">{ld}</script></head>
<body><main><nav><a href="/tr/">Qible</a> · <a href="/tr/camiler/">Cami rehberi</a></nav>{html}
<footer><a href="/tr/camilerin-kiblesi-dogru-mu/">Camilerin kıblesi nasıl kontrol edilir?</a> · <a href="/yon/">Evde kıble bul</a> · <a href="/tr/yakinimdaki-camiler/">Yakındaki camiler</a></footer></main></body></html>''')
pages.sort();root='https://qible.app/tr/camiler/'
index='<h1>Türkiye camileri ve kıble yönleri</h1><p>Fotoğrafı, bina izi ve tarih veya mimar bilgisi bulunan camilerden bir seçki. İl ya da ilçe adına göre gezinebilirsiniz.</p>'
prev=''
for city,town,n,folder,*rest in pages:
 if prev!=city:index+='<h2>'+h(city)+'</h2>';prev=city
 index+='<a class="row" href="'+folder+'/">'+h(n)+' <small>'+h(town)+'</small></a>'
 write(folder,*rest)
write('','Türkiye camileri ve kıble yönleri','İllere göre camiler, fotoğrafları, mimarları ve kıble açıları.',root,index,{'@type':'CollectionPage','name':'Türkiye camileri ve kıble yönleri'})
p=Path('public/sitemap.xml')
s=re.sub(r'\s*<url><loc>https://qible.app/tr/camiler/[^<]*</loc></url>','',p.read_text()).replace('</urlset>','')
p.write_text(s.rstrip()+'\n'+''.join(' <url><loc>'+u+'</loc></url>\n' for u in [root]+[r[6] for r in pages])+'</urlset>\n')
print('sourced guides',len(pages))
