"""Build from the V89 Wikidata cache and the V90 snapshot. Use a fresh input directory to refresh OSM."""
import argparse, collections, hashlib, json, math, pathlib, re, subprocess, time

parser=argparse.ArgumentParser()
parser.add_argument('wd',type=pathlib.Path)
parser.add_argument('cache',type=pathlib.Path)
args=parser.parse_args()
folder=args.cache
folder.mkdir(exist_ok=True,parents=True)
root=pathlib.Path('public/atlas')
def read(p):
    return json.loads(p.read_text())
def save(p,obj):
    p.write_text(json.dumps(obj,ensure_ascii=False,separators=(',',':'))+'\n')
def curl(*params):
    return subprocess.check_output(['curl','-fsS','--compressed','--max-time','60','--retry','2',
        '-A','QibleProfile/1.0 (https://qible.app/)',*params])
entities={q:e for f in sorted(args.wd.glob('?'*64)) for q,e in read(f)['entities'].items() if 'claims' in e}
sites=read(root/'profiles90.json')
if any(site['q'] not in entities for site in sites.values()):
    raise ValueError('Wikidata cache incomplete')
def vals(q,prop):
    claims=[c for c in entities[q].get('claims',{}).get(prop,[]) if c.get('rank')!='deprecated' and 'datavalue' in c['mainsnak']]
    preferred=[c for c in claims if c.get('rank')=='preferred']
    return [c['mainsnak']['datavalue']['value'] for c in preferred or claims]

ids=sorted({v['id'] for h in sites.values() for p in ('P138','P5816') for v in vals(h['q'],p)})
labelpath=folder/'labels.json'
labels=read(labelpath) if labelpath.exists() else {}
missing=[q for q in ids if q not in labels]
for i in range(0,len(missing),45):
    url='https://www.wikidata.org/w/api.php?action=wbgetentities&format=json&maxlag=5&props=labels&languages=tr%7Cen&ids='+'%7C'.join(missing[i:i+45])
    for q,e in json.loads(curl(url))['entities'].items():
        labels[q]={l:v['value'] for l,v in e.get('labels',{}).items()}
    time.sleep(1)
save(labelpath,labels)
for h in sites.values():
    for prop,key,pattern in [('P11729','ke',r'[1-9]\d{0,7}'),('P7314','tdv',r'[a-z0-9-]{1,160}')]:
        v=vals(h['q'],prop)
        if len(v)==1 and re.fullmatch(pattern,v[0]):h[key]=v[0]
    for prop,key in [('P138','named'),('P5816','condition')]:
        v=vals(h['q'],prop)
        if len(v)==1 and labels.get(v[0]['id']):h[key]=labels[v[0]['id']]
print('Wikidata',collections.Counter(k for h in sites.values() for k in h))

rows=read(root/'tr20/index.json')['r']
inventory={r[0]:r for r in rows if not r[5]&4}
official=read(root/'tr21/check.json')
packs=[{} for _ in range(16)]
def entry(k):
    r=inventory[k]
    return packs[int(k[1:])%16].setdefault(k,dict(y=r[2],x=r[3]))
for k,refs in official['official'].items():
    if k in inventory:entry(k)['refs']=refs
keys=set('name name:tr official_name alt_name addr:place addr:city addr:district addr:postcode denomination religion building height ref:diyanet start_date building:start_date construction_date opening_date architect building:architect architect:tr architect:en architectural_style building:style building:material building:levels capacity wheelchair heritage operator patron founder restoration_date renovated addr:street addr:housenumber addr:neighbourhood addr:suburb addr:full'.split())
stats=collections.Counter()
dates=set()
for prefix,t in [('w','way'),('n','node'),('r','relation')]:
    ids=[k[1:] for k in inventory if k[0]==prefix]
    for i in range(0,len(ids),4000):
        q='[out:json][timeout:40];'+t+'(id:'+','.join(ids[i:i+4000])+');out tags center;'
        path=folder/hashlib.sha256(q.encode()).hexdigest()
        if not path.exists():
            raw=curl('--data-urlencode','data='+q,'https://overpass-api.de/api/interpreter')
            data=json.loads(raw)
            if not data.get('elements') or 'remark' in data:raise ValueError('Incomplete response')
            path.write_bytes(raw)
            time.sleep(6)
        data=read(path)
        dates.add(data['osm3s']['timestamp_osm_base'][:10])
        for e in data['elements']:
            k=e['type'][0]+str(e['id'])
            r=inventory.get(k)
            tags=e.get('tags',{})
            pt=e.get('center',e)
            stats['returned']+=1
            if not r or 'lat' not in pt or 'lon' not in pt:continue
            if tags.get('access') in ('private','no') or tags.get('tower:type')=='minaret' or tags.get('religion','muslim') not in ('muslim','islam','sunni','shia'):continue
            if tags.get('building')!='mosque' and tags.get('amenity') not in ('mosque','place_of_worship','musalla'):continue
            if math.hypot((pt['lat']-r[2]/1e6)*111200,(pt['lon']-r[3]/1e6)*84000)>45:continue
            subset={key:v.strip() for key,v in sorted(tags.items()) if key in keys and 0<len(v.strip())<=120 and not re.search(r'[<>]|https?://',v,re.I)}
            if 'addr:street' not in subset:subset.pop('addr:housenumber',None)
            for key in list(subset):
                if key in ('start_date','building:start_date','construction_date','opening_date','restoration_date','renovated') and not re.fullmatch(r'[1-9]\d{2,3}(?:-\d\d(?:-\d\d)?)?',subset[key]):del subset[key]
            if subset.get('building')!='mosque':subset.pop('building',None)
            if subset.get('height') and not re.fullmatch(r'[1-9]\d{0,2}(?:\.\d+)?(?: m)?',subset['height']):subset.pop('height')
            if not subset:continue
            h=entry(k)
            h['tags']=subset
            if re.fullmatch('Q[1-9][0-9]+',tags.get('wikidata','')):h['q']=tags['wikidata']
            stats.update(subset.keys())
            stats['osm']+=1
print('OSM',stats,dates)
for i,pack in enumerate(packs):
    save(root/f'local91-{i}.json',{'items':pack,'files':official['files'],'dates':sorted(dates)})
save(root/'profiles91.json',sites)
# Put direct OSM names in the compact inventory before constructing its search index.
# A blank record must not inherit the name of an unrelated neighbouring feature.
generic=lambda name:name.lower() in ('','mosque','cami','camii','mescit')
direct={}
for key,record in inventory.items():
    if not generic(record[1]):continue
    tags=packs[int(key[1:])%16].get(key,{}).get('tags',{})
    for field in ('name:tr','name','official_name'):
        if not generic(tags.get(field,'')):
            direct[key]=tags[field]
            break
script=root/'turkey20.js'
line=' const tagged102='+json.dumps(direct,ensure_ascii=False)+';'
updated,count=re.subn(r'^ const tagged102=.*;$',lambda _:line,script.read_text(),flags=re.M)
if count!=1:raise ValueError('Missing name index')
script.write_text(updated)
