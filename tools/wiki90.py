import json, pathlib, subprocess, hashlib, time, urllib.parse, re
from collections import Counter
import mwparserfromhell as mw
import argparse
root=pathlib.Path('public/atlas')
# The V89 dataset carries OSM keys, coordinates and existing Wikidata claims.
sites=json.loads((root/'profiles89.json').read_text())

def fetch(lang):
    titles=sorted({s['f'][lang] for s in sites.values() if s['f'].get(lang)})
    for offset in range(0,len(titles),25):
        query=dict(action='query',format='json',formatversion=2,prop='pageprops|revisions',ppprop='wikibase_item',rvprop='ids|content',rvslots='main',rvsection=0,maxlag=5,titles='|'.join(titles[offset:offset+25]))
        url=f'https://{lang}.wikipedia.org/w/api.php?'+urllib.parse.urlencode(query)
        path=cache/hashlib.sha256(url.encode()).hexdigest()
        if not path.exists():
            data=subprocess.check_output(['curl','--compressed','-fsS','--max-time','35','--retry','2','-A','QibleProfile/1.0 (https://qible.app/)',url])
            if 'query' not in json.loads(data):raise ValueError(str(data[:230]))
            path.write_bytes(data)
            time.sleep(1)
        yield from json.loads(path.read_bytes())['query']['pages']
def body(p):
    return p.get('revisions',[{}])[0].get('slots',{}).get('main',{}).get('content','')

fields={
    'tr':{'başlama':'started','inşaat_başlangıç_yılı':'started','tamamlanma':'completed',
          'inşaat_tamamlanma_yılı':'completed','açılış':'opened','minare_sayısı':'minarets',
          'kubbe_sayısı':'domes','mimar':'architect','yaptıran':'patron','malzeme':'material',
          'mimari_tarz':'style','yenileme':'renovation'},
    'en':{'groundbreaking':'started','completed':'completed','minaret_quantity':'minarets',
          'dome_quantity':'domes','architect':'architect','materials':'material','architecture_style':'style'}
}
boxes={'tr':{'cami bilgi kutusu','dinî yapı bilgi kutusu','dini yapı bilgi kutusu'},
       'en':{'infobox religious building','infobox mosque'}}
def clean(key,raw):
    code=mw.parse(raw)
    for tag in code.filter_tags(recursive=False):
        if str(tag.tag).lower()=='ref':code.remove(tag)
        elif str(tag.tag).lower()=='br':code.replace(tag,' · ')
        else:return
    if code.filter_templates() or code.filter_external_links():return
    value=' '.join(code.strip_code().split())
    if not value or len(value)>96 or re.search(r'[<>{}|?=;/\[\]]|bilinm|belirsiz|unknown|unspecified|^yok$|^none$',value,re.I):return
    if key in ('architect','patron') and re.search(r'dönemi|devri|period|century|yüzyıl',value,re.I):return
    if key=='style' and re.search(r'(^| )(mosque|camii?)$',value,re.I):return
    if key in ('minarets','domes'):
        if value.isdecimal() and 0<int(value)<=(12 if key=='minarets' else 100):return int(value)
    elif key in ('started','completed','opened','renovation'):
        if re.fullmatch(r'[1-9][0-9]{2,3}',value) and int(value)<=2026:return int(value)
    elif len(value)>=3 and value[0].isalpha() and value[-1].isalpha() and not re.search(r'\d|http|www\.',value):return value

def parse(lang,page):
    if page.get('ns')!=0 or not body(page):return
    templates=[t for t in mw.parse(body(page)).filter_templates(recursive=False)
               if str(t.name).lower().strip().replace('_',' ') in boxes[lang]]
    if len(templates)!=1:return
    result={}
    for param in templates[0].params:
        name=str(param.name).strip().replace('İ','i').lower().replace(' ','_')
        key=fields[lang].get(name)
        if not key:continue
        value=clean(key,str(param.value))
        if value and key in result and result[key]!=value:return
        if value:result[key]=value
    return result

def build():
    for lang in ('tr','en'):
        pages={page['title']:page for page in fetch(lang)}
        for site in sites.values():
            page=pages.get(site['f'].get(lang))
            if not page or page.get('pageprops',{}).get('wikibase_item')!=site['q']:continue
            data=parse(lang,page)
            if not data:continue
            record=site.setdefault('box',{})
            previous=record.get('tr',{})
            data={k:v for k,v in data.items() if k not in previous and k not in site['f']}
            if data:record[lang]=dict(id=page['revisions'][0]['revid'],**data)
    for site in sites.values():
        box=site.get('box',{})
        values={k:v for rec in box.values() for k,v in rec.items() if k!='id'}
        if 'started' in values and 'completed' in values and not 0<=values['completed']-values['started']<=120:
            for rec in box.values():
                rec.pop('started',None)
                rec.pop('completed',None)
        for lang in list(box):
            if len(box[lang])<2:del box[lang]
        if not box:site.pop('box',None)
    print(Counter(k for site in sites.values() for rec in site.get('box',{}).values() for k in rec))
    (root/'profiles90.json').write_text(json.dumps(sites,ensure_ascii=False,separators=(',',':')))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description="Enrich verified Qible sites from Wikipedia infoboxes")
    parser.add_argument('cache', type=pathlib.Path, help='Use a fresh directory for a new snapshot')
    cache=parser.parse_args().cache
    cache.mkdir(exist_ok=True,parents=True)
    build()
