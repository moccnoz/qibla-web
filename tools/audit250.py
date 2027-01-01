"""Offline checks of published profiles, samples and attribution."""
import json,re,xml.etree.ElementTree as ET
from pathlib import Path
root=Path('public')
def read(key):
 return json.loads((root/'atlas'/(key+'.json')).read_bytes())
data=read('report230')
for group in ('country','province','century','period','architect'):
 for key,(n,mean,median,*bins) in data[group].items():
  assert n>0 and sum(bins)==n and 0<=mean<=45 and 0<=median<=45,(group,key)
assert sum(v[0] for v in data['province'].values())==data['country']['TR'][0]
assert set(data['province'])==set(read('provinces87')['outline'])
credits=read('facades102/credits')['images']
for name in ('gallery250','interior121','town125'):
 for k,item in read(name).items():
  h=item['hash']
  assert (root/'atlas/facades102'/(h+'.webp')).is_file(),k
  assert all(item.get(a) and item[a]==credits[h][a] for a in ('by','url','license','link')),k
urls=[n.text for n in ET.parse(root/'sitemap.xml').iterfind('.//{*}loc')]
assert len(set(urls))==len(urls)
for url in urls:
 rel=url.removeprefix('https://qible.app/')
 assert (root/rel/('index.html' if url.endswith('/') else '')).is_file(),url
profiles=list((root/'en/mosques').glob('*/index.html'))
assert len(profiles)>=286
for f in profiles:
 for page in (f,root/'tr/camiler'/f.parent.name/'index.html'):
  html=page.read_text()
  url='https://qible.app/'+str(page.parent.relative_to(root))+'/'
  assert url in urls and f'rel="canonical" href="{url}"' in html,url
  for lang in ('en','tr'):assert f'hreflang="{lang}"' in html,url
  ld=re.findall('<script type="application/ld\\+json">(.*?)</script>',html,re.S)
  assert ld and all(json.loads(x) for x in ld),url
print(len(urls),'URLs',len(profiles),'profile pairs',len(credits),'credits')

# Each generated guide must have a valid path to its nearest neighbours.
for lang in ('en/mosques','tr/camiler'):
 for doc in (root/lang).glob('*/index.html'):
  for href in re.findall(r'<a class="row" href="(/[^"]+)"',doc.read_text()):
   assert (root/href.lstrip('/')/'index.html').is_file(),(doc,href)
for page in (root/'tr/kible-yonu').glob('*/index.html'):
 for href in re.findall(r'href="/tr/camiler/([^"]+)/"',page.read_text()):
  assert (root/'tr/camiler'/href/'index.html').is_file(),(page,href)

for lang,folder in [('tr','camiler'),('en','mosques')]:
 count=0
 for file in Path('public',lang,folder).glob('*/index.html'):
  blocks=[json.loads(t) for t in re.findall(r'<script type="application/ld\+json">(.*?)</script>',file.read_text(),re.S)]
  if not any(b.get('@type')=='Mosque' for b in blocks):continue
  crumb,=[b['itemListElement'] for b in blocks if b.get('@type')=='BreadcrumbList']
  assert [v['position'] for v in crumb]==[1,2,3]
  assert crumb[-1]['item']=='https://qible.app/'+str(file.parent.relative_to('public'))+'/'
  for v in crumb:assert v['name'] and (Path('public')/v['item'].split('qible.app/')[1]/'index.html').exists()
  count+=1
 assert count==286,(lang,count)

city_pages=list((root/'en/mosques').glob('il-*/index.html'))
assert len(city_pages)==41
targets=[]
for file in city_pages:
 html=file.read_text()
 assert 'CollectionPage' in html
 for link in re.findall(r'<a class="row" href="(/en/mosques/[^"]+)/"',html):
  targets.append(link)
  doc=(root/link.lstrip('/')/'index.html').read_text()
  assert '/en/mosques/'+file.parent.name+'/#' in doc
assert len(set(targets))==len(targets)==286
