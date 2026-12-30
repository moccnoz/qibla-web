import math,re,json,unicodedata,html
from pathlib import Path
from urllib.parse import quote
data=json.load(open('public/yon/points.json'))
root=Path('public/tr/kible-yonu')
def bearing(point):
 a,b=map(math.radians,point);l=math.radians(39.8262)-b
 x=math.degrees(math.atan2(math.sin(l),math.cos(a)*math.tan(math.radians(21.4225))-math.sin(a)*math.cos(l)))%360
 return f'{x:.1f}°'.replace('.',',')
def slug(city):return unicodedata.normalize('NFKD',city.lower().replace('ı','i')).encode('ascii','ignore').decode()
def order(name):return [(" abcçdefgğhıijklmnoöprsştuüvyz".find(c)) for c in name.replace('I','ı').replace('İ','i').lower()]
def block(s,content,before):
 return re.sub('<!--district120-->.*?<!--end120-->','',s,flags=re.S).replace(before,'<!--district120-->'+content+'<!--end120-->'+before,1)
links=[]
site=Path('public/sitemap.xml')
xml=site.read_text()
for name in sorted(data,key=order):
 areas=data[name];y,x=areas[''];angle=bearing([y,x])
 base='/tr/kible-yonu/'+slug(name)+'/'
 url='https://qible.app'+base
 link='/yon/?lang=tr&amp;il='+quote(name)
 if '<loc>'+url+'</loc>' not in xml:xml=xml.replace('</urlset>',' <url><loc>'+url+'</loc></url>\n</urlset>')
 links.append(f'<a href="{base}">{name}</a>')
 f=root/slug(name)/'index.html';f.parent.mkdir(exist_ok=True)
 rows=''.join(f'<a href="{link}&amp;ilce={quote(d)}">{html.escape(d)} · {bearing(areas[d])}</a>\n' for d in sorted(areas,key=order) if d)
 section=f'''<h2>{name} ilçelerinde kıble açısı</h2>
<p>Değerler yaklaşık. Her ilçede cami kayıtlarının ortanca koordinatını kullandık. Tam konum için ilçe adına dokunup kendi noktanı seç.</p>
<div class="city-links">{rows}</div>
<p>© OpenStreetMap katkıcıları · GeoNames · Konya BŞB · erenfazlioglu · <a href="/tr/veri-kaynaklari/">Kaynaklar</a></p>'''
 if slug(name) in ['ankara','istanbul','bursa','izmir','konya','mardin']:
  s=block(f.read_text(),section,'<h2>İlgili şehirler')
 else:
  s=f'''<!doctype html>
<html lang="tr"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{name} kıble yönü ve açısı · {angle} | Qible</title>
<meta name="description" content="{name} için yaklaşık kıble açısı {angle}. İlçeni seç ve konumundan kıble yönünü haritada bul.">
<link rel="canonical" href="{url}"><link rel="stylesheet" href="/assets/css/seo-pages.css">
<script defer src="/metrics120.js"></script><script defer src="/feedback120.js"></script></head>
<body><main><header><b>Qible</b><a href="/tr/kible-yonu/">Tüm iller</a></header>
<section class="hero"><h1>{name} kıble yönü</h1>
<div class="city120"><strong>{angle}</strong><p>Gerçek kuzeyden saat yönünde, il referans noktası için yaklaşık değer. Bulunduğun yere göre değişir.</p>
<a class="cta" href="{link}">Konumumdan hesapla</a></div>
<a class="cta" href="/tr/#{name}/{y}/{x}/13">Haritada göster</a>
<p>Yönü bulabildin mi? <button data-answer120="yes">Evet</button> <button data-answer120="no">Hayır</button></p></section>
{section}
<footer><a href="/tr/kible-nasil-hesaplanir/">Kıble nasıl hesaplanır?</a></footer></main></body></html>
'''
 f.write_text(s)
site.write_text(xml)
index=root/'index.html'
index.write_text(block(index.read_text(),'<h2>81 il</h2><div class="city-links">'+'\n'.join(links)+'</div>','<h2>Kısa paylaşım'))
