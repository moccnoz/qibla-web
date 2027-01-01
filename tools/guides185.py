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
pages=[];used=set();axes={}
for r,v in zip(t['r'],t['a']):
 k,n,y,x,d,f=r[:6];city,town=t['d'][d]
 if f&12 or not n or not re.search('cami',n,re.I) or k not in profiles or k not in photos or v is None:continue
 o=profiles[k];info=o['f'];pic=photos[k];q=o['q']
 if (city=='İstanbul' and slug(n) in old) or q in used or pic['q']!=q or abs(y-o['y'])+abs(x-o['x'])>350:continue
 if not (A/'facades102'/(pic['hash']+'.webp')).exists():continue
 metadata=[(label,info[key]) for key,label in [('year','Kaynakta geçen tarih'),('architect','Mimar'),('patron','Bani'),('style','Üslup'),('material','Malzeme')] if info.get(key)]
 if not metadata:continue
 used.add(q);y/=1e6;x/=1e6
 b=bearing(y,x);a=axes[k]=v/1e4;gap=abs((a-b+90)%180-90)
 folder=slug(city+' '+town+' '+n)+'-'+k
 url='https://qible.app/tr/camiler/'+folder+'/'
 osm={'w':'way','n':'node','r':'relation'}[k[0]]
 path='/tr/#geo/'+osm+'/'+k[1:]+'/'+str(y)+'/'+str(x)+'/15/'+quote(n,safe='')+'/'+quote(town+', '+city,safe='')+'/TR'
 image='/atlas/facades102/'+pic['hash']+'.webp'
 place=town+', '+city
 title=f'{n} kıble yönü {fmt(b)} · {place}'
 desc=f'{n} için {place} konumunda kıble {fmt(b)}. Tahmini bina ekseniyle fark {fmt(gap)}. Haritada inceleyin ve saf yönünü nasıl kontrol edeceğinizi öğrenin.'
 schema=dict(name=n,url=url,image='https://qible.app'+image,geo={'@type':'GeoCoordinates','latitude':y,'longitude':x},sameAs='https://www.wikidata.org/wiki/'+q)
 schema['@type']='Mosque'
 rows=''.join('<dt>'+label+'</dt><dd>'+h(str(value))+'</dd>' for label,value in metadata)
 link='https://www.openstreetmap.org/'+osm+'/'+k[1:]
 html=f'''<p>{h(place)}</p><h1>{h(n)}</h1>
 <figure><img src="{image}" alt="{h(n)} için kaynak fotoğrafı"><figcaption><a href="{h(pic['url'])}">{h(pic['by'])}</a> · <a href="{h(pic['link'])}">{h(pic['license'])}</a> · Wikimedia Commons, boyutlandırılmış önizleme</figcaption></figure>
 <h2>Kıble yönü kaç derece?</h2>
 <p>Gerçek kuzeyden saat yönünde <strong>{fmt(b)}</strong>. Bu açı, caminin kayıtlı konumundan Kâbe’ye giden büyük dairenin başlangıç yönüdür.</p>
 <a class="go" href="{path}">Haritada incele →</a>
 <h2>Bu caminin kıblesi nasıl kontrol edilir?</h2>
 <p>Haritadaki bina izinden hesaplanan eksen {fmt(a)}, kıbleyle arasındaki en küçük fark {fmt(gap)}. Saflar binanın duvarlarına paralel olmayabilir. Kontrol için saf çizgisine dik, mihraba bakan yönü gerçek kuzeyden ölçüp {fmt(b)} ile karşılaştırın. Bina farkı tek başına saf yönünü doğrulamaz.</p>
 <h2>Yapı künyesi</h2><dl>{rows}</dl>
 <p>Tarih, ilk kuruluşu veya daha sonraki bir yapıyı anlatabilir. <a href="https://www.wikidata.org/wiki/{q}">Wikidata</a> · <a href="{link}">© OpenStreetMap katkıcıları</a></p>'''
 pages.append((city,town,n,folder,title,desc,url,html,schema))
def breadcrumbs270(url,schema,lang):
 if schema.get('@type')!='Mosque':return ''
 root='https://qible.app/'+lang+'/'
 guide,label=('camiler/','Cami rehberi') if lang=='tr' else ('mosques/','Mosques in Türkiye')
 data={'@context':'https://schema.org','@type':'BreadcrumbList','itemListElement':[
  {'@type':'ListItem','position':i,'name':name,'item':link}
  for i,(name,link) in enumerate([('Qible',root),(label,root+guide),(schema['name'],url)],1)]}
 return '<script type="application/ld+json">'+json.dumps(data,ensure_ascii=False).replace('<',r'\u003c')+'</script>'
def write(folder,title,desc,url,html,schema):
 dest=base/folder;dest.mkdir(exist_ok=True)
 ld=json.dumps({'@context':'https://schema.org',**schema},ensure_ascii=False).replace('<',r'\u003c')
 (dest/'index.html').write_text(f'''<!doctype html><html lang="tr"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>{h(title)} | Qible</title>
<meta name="description" content="{h(desc)}"><link rel="canonical" href="{url}"><meta property="og:title" content="{h(title)}"><meta property="og:url" content="{url}"><meta property="og:description" content="{h(desc)}"><link rel="stylesheet" href="/tr/camiler/guide.css"><script type="application/ld+json">{ld}</script>{breadcrumbs270(url,schema,"tr")}<script defer src="/metrics120.js?v=276"></script></head>
<body><main><nav><a href="/tr/">Qible</a> · <a href="/tr/camiler/">Cami rehberi</a></nav>{html}
<footer><a href="/tr/camilerin-kiblesi-dogru-mu/">Camilerin kıblesi nasıl kontrol edilir?</a> · <a href="/yon/">Evde kıble bul</a> · <a href="/tr/yakinimdaki-camiler/">Yakındaki camiler</a></footer></main></body></html>''')
pages.sort()
coords={f:(sc['geo']['latitude'],sc['geo']['longitude']) for _,_,_,f,*_,sc in pages}
def distance_label(km):return f'{round(km*1000)} m' if km<1 else f'{km:.1f} km'
def distance(a,b):
 y,x=map(math.radians,coords[a]);v,u=map(math.radians,coords[b])
 return 12742*math.asin(math.sqrt(math.sin((v-y)/2)**2+math.cos(y)*math.cos(v)*math.sin((u-x)/2)**2))
root='https://qible.app/tr/camiler/'
enroot='https://qible.app/en/mosques/'
from collections import defaultdict
towns=defaultdict(list);cities=defaultdict(list)
for city,town,n,folder,*_ in pages:
 towns[city,town].append((n,folder));cities[city].append((town,n,folder))
def listing(city):
 groups=defaultdict(list)
 for town,n,folder in cities[city]:groups[town].append((n,folder))
 return ''.join('<h2 id="'+slug(town)+'">'+h(town)+'</h2>'+''.join(f'<a class="row" href="/tr/camiler/{f}/">{h(n)}</a>' for n,f in batch) for town,batch in groups.items())
urls=[]
index='<h1>Türkiye camileri ve kıble yönleri</h1><p>Fotoğrafı, bina izi ve kaynaklı yapı bilgisi bulunan camilerden bir seçki. İl seçerek ilçelere ve camilere ulaşabilirsin.</p><a href="/en/mosques/">English</a>'
for city,batch in cities.items():
 folder='il-'+slug(city);url=root+folder+'/';urls.append(url)
 title=city+' camileri ve kıble yönleri'
 description=f'{city} için {len(batch)} caminin kıble açısını, yapı bilgilerini ve harita konumlarını ilçelere göre inceleyin.'
 index+='<a class="row" href="'+folder+'/">'+h(city)+' <small>'+str(len(batch))+' cami</small></a>'
 city_page=Path('public/tr/kible-yonu')/slug(city)/'index.html'
 if city_page.exists():
  marker='<h2 id="mosques264">'+h(city)+' camilerinin kıble yönleri</h2>'
  city_doc=city_page.read_text()
  panel=marker+'<p>Şehir merkezinin kıble açısı her camide aynı olmayabilir. Yapının konumuna göre hesaplanan yönü inceleyin.</p><div class="city-links">'+''.join(f'<a href="/tr/camiler/{f}/">{h(n)}</a>' for town,n,f in batch[:4])+f'<a href="/tr/camiler/{folder}/">İl rehberini aç</a></div><!--end264-->'
  city_doc=re.sub(r'<h2 id="mosques264">.*?<!--end264-->','',city_doc,flags=re.S)
  city_page.write_text(city_doc.replace('</main>',panel+'</main>'))
 write(folder,title,description,url,'<h1>'+h(title)+'</h1><p>'+h(description)+'</p>'+listing(city),{'@type':'CollectionPage','name':title})
def english(folder,title,description,body,schema,extra=''):
 dest=Path('public/en/mosques')/folder;dest.mkdir(parents=True,exist_ok=True)
 url=enroot+(folder+'/' if folder else '')
 urls.append(url)
 ld=json.dumps({'@context':'https://schema.org',**schema},ensure_ascii=False).replace('<',r'\u003c')
 (dest/'index.html').write_text(f'''<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>{h(title)} | Qible</title>
 <meta name="description" content="{h(description)}"><link rel="canonical" href="{url}"><link rel="stylesheet" href="/tr/camiler/guide.css"><meta property="og:title" content="{h(title)}"><meta property="og:url" content="{url}"><meta property="og:description" content="{h(description)}">{extra}
 <script type="application/ld+json">{ld}</script>{breadcrumbs270(url,schema,"en")}<script defer src="/metrics120.js?v=276"></script></head>
 <body><main><nav><a href="/en/">Qible</a> · <a href="/en/mosques/">Mosques in Türkiye</a></nav>{body}
 <footer><a href="/en/how-qibla-is-calculated/">How qibla is calculated</a> · <a href="/en/mosques-near-me/">Nearby mosques</a></footer></main></body></html>''')
def alt(url,en):
 return f'<link rel="alternate" hreflang="tr" href="{url}"><link rel="alternate" hreflang="en" href="{en}">'
enlist='<h1>Mosques in Türkiye</h1><p>Explore qibla bearings, building outlines and photographs by province.</p><a href="/tr/camiler/">Türkçe</a>'
bearings={fo:bearing(schema['geo']['latitude'],schema['geo']['longitude']) for _,_,_,fo,*_,schema in pages}
for city,batch in cities.items():
 folder='il-'+slug(city);url=root+folder+'/';en=enroot+folder+'/'
 path=base/folder/'index.html'
 path.write_text(path.read_text().replace('</head>',alt(url,en)+'</head>').replace('</nav>',f' · <a href="{en}" lang="en">English</a></nav>'))
 title=f'Mosques in {city}, Türkiye · Qibla directions'
 desc=f'Find qibla bearings for selected mosques in {city} by district. Open a mosque for its location, building axis and photo credits.'
 enlist+=f'<a class="row" href="{folder}/">{h(city)} <small>{len(batch)}</small></a>'
 body=f'<h1>{h(title)}</h1><p><a href="{url}" lang="tr">Türkçe</a></p><p>Bearings are measured clockwise from true north at each mosque. Select a mosque to compare its building axis with the direction to the Kaaba.</p>'
 groups=defaultdict(list)
 for town,n,fo in batch:groups[town].append((n,fo))
 for town,group in groups.items():
  body+=f'<h2 id="{slug(town)}">{h(town)}</h2>'
  for n,fo in group:body+=f'<a class="row" href="/en/mosques/{fo}/">{h(n)} <small>{bearings[fo]:.1f}°</small></a>'
 english(folder,title,desc,body,{'@type':'CollectionPage','name':title,'url':en},alt(url,en))
for city,town,n,folder,title,desc,url,html,schema in pages:
 en=enroot+folder+'/';pic=schema['image']
 meta=alt(url,en)+f'<meta property="og:image" content="{pic}"><meta name="twitter:card" content="summary_large_image"><meta name="twitter:image" content="{pic}">'
 place=town+', '+city
 loc=schema['geo'];y=loc['latitude'];x=loc['longitude']
 k=folder.rsplit('-',1)[-1];q=schema['sameAs'].split('/')[-1]
 path=re.search('href="(/tr/#geo/[^"]+)',html)[1]
 link=re.search('href="(https://www.openstreetmap.org/[^"]+)',html)[1]
 tag=photos[k]
 photo={'@type':'ImageObject','contentUrl':pic,'creator':{'@type':'Person','name':tag['by']},'creditText':tag['by'],'license':tag['link'],'isBasedOn':tag['url']}
 schema['image']=photo
 html=html.replace('<figure>',f'<p><a href="{en}" lang="en">English</a> · <a href="/tr/camiler/il-{slug(city)}/#{slug(town)}">{h(town)} camileri</a></p><figure>').replace('<img ','<img decoding="async" fetchpriority="high" ')
 related=sorted((distance(folder,fo),nm,fo) for _,nm,fo in cities[city] if fo!=folder)[:3]
 if related:html+='<h2>'+h(city)+' rehberinde en yakın camiler</h2><p>Kuş uçuşu mesafe</p>'+''.join(f'<a class="row" href="/tr/camiler/{fo}/">{h(nm)} <small>{distance_label(dist).replace(".",",")}</small></a>' for dist,nm,fo in related)
 write(folder,title,desc,url,html,schema)
 p=base/folder/'index.html';p.write_text(p.read_text().replace('</head>',meta+'</head>'))
 b=bearing(y,x);a=axes[k];gap=abs((a-b+90)%180-90)
 heading=f'{n} · Qibla direction {b:.1f}° in {place}'
 enbody=f'''<p><a href="/en/mosques/il-{slug(city)}/#{slug(town)}">{h(place)}</a> · <a href="{url}" lang="tr">Türkçe</a></p><h1>{h(n)}</h1>
 <figure><img src="{pic}" alt="{h(n)}, {h(place)}" decoding="async" fetchpriority="high"><figcaption><a href="{h(tag['url'])}">{h(tag['by'])}</a> · <a href="{h(tag['link'])}">{h(tag['license'])}</a> · Wikimedia Commons, resized preview</figcaption></figure>
 <h2>Which way is qibla?</h2><p>From this mosque in {h(town)}, the initial bearing to the Kaaba is <strong>{b:.1f}°</strong> clockwise from true north.</p>
 <a class="go" href="{path.replace('/tr/','/en/')}">Open on map →</a>
 <h2>How does the building align?</h2><p>The estimated axis is {a:.1f}°. The smallest angle to the qibla is {gap:.1f}°. Prayer rows can be offset from walls. The footprint alone cannot establish the indoor prayer direction.</p>
 <p><a href="https://www.wikidata.org/wiki/{q}">Wikidata</a> · <a href="{link}">© OpenStreetMap contributors</a></p>'''
 if related:enbody+='<h2>Nearest mosques in the '+h(city)+' guide</h2><p>Straight-line distance</p>'+''.join(f'<a class="row" href="/en/mosques/{fo}/">{h(nm)} <small>{distance_label(dist)}</small></a>' for dist,nm,fo in related)
 english(folder,heading,f'Find the qibla direction for {n} in {place} at {b:.1f}° from true north. Compare the building axis and open the map.',enbody,{**schema,'url':en},meta)
 urls.append(url)
write('','Türkiye camileri ve kıble yönleri','İllere göre camiler, fotoğrafları, mimarları ve kıble açıları.',root,index,{'@type':'CollectionPage','name':'Türkiye camileri'})
p=base/'index.html';p.write_text(p.read_text().replace('</head>',alt(root,enroot)+'</head>'))
english('','Mosques in Türkiye','Qibla directions and building information by province.',enlist,{'@type':'CollectionPage','name':'Mosques in Türkiye'},alt(root,enroot))
p=Path('public/sitemap.xml')
s=re.sub(r'\s*<url><loc>https://qible.app/(?:tr/camiler|en/mosques)/[^<]*</loc></url>','',p.read_text()).replace('</urlset>','')
p.write_text(s.rstrip()+'\n'+''.join(' <url><loc>'+u+'</loc></url>\n' for u in [root]+sorted(urls))+'</urlset>\n')
print(len(pages),len(cities),len(urls)+1)
