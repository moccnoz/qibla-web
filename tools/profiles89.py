import json,pathlib,subprocess,time,math,re
root=pathlib.Path('public/atlas')
import tempfile, os
folder=tempfile.TemporaryDirectory()
cache=pathlib.Path(os.environ.get('QIBLE_WD_CACHE',folder.name))
cache.mkdir(parents=True,exist_ok=True)
read=lambda x:json.loads((root/x).read_text())
rows=read('tr20/index.json')['r']
index=read('tr21/commons.json')
sites={r[0]:[r[2],r[3],index[r[0]][0]] for r in rows if r[0] in index and index[r[0]][0] and not r[5]&4}
for f in json.loads(re.search(r'const Cards75=(\[.*?\])',next(root.glob('start75-0cf*')).read_text())[1]):
 for k,h in read(f).items():
  if h.get('q') and k not in sites and k[0] in 'wrn':sites[k]=[h['y'],h['x'],h['q']]
def batches(ids,props):
 import hashlib
 result={}
 for i in range(0,len(ids),45):
  q='|'.join(ids[i:i+45])
  url='https://www.wikidata.org/w/api.php?action=wbgetentities&format=json&maxlag=5&props='+props+'&languages=tr%7Cen&sitefilter=trwiki%7Cenwiki&ids='+q.replace('|','%7C')
  target=cache/hashlib.sha256(url.encode()).hexdigest()
  if not target.exists():
   time.sleep(.65)
   data=subprocess.check_output(['curl','-fsS','--max-time','35','-A','QibleProfile/1.0 (https://qible.app/)',url])
   j=json.loads(data)
   if 'entities' not in j:raise Exception(str(j)[:160])
   target.write_bytes(data)
  result.update(json.loads(target.read_bytes())['entities'])
  print(len(result),flush=True)
 return result
entities=batches(sorted(set(r[2] for r in sites.values())),'claims%7Csitelinks')
def vals(e,p):
 a=[x for x in e.get('claims',{}).get(p,[]) if x.get('rank')!='deprecated' and 'datavalue' in x['mainsnak']]
 return [x['mainsnak']['datavalue']['value'] for x in ([x for x in a if x['rank']=='preferred'] or a)]
out={};ids=set()
fields={'architect':'P84','patron':'P88','material':'P186','style':'P149','heritage':'P1435','operator':'P137'}
for k,(y,x,q) in sites.items():
 e=entities.get(q,{})
 pt=next(iter(vals(e,'P625')),{})
 if not pt or math.hypot(pt['latitude']-y/1e6,(pt['longitude']-x/1e6)*math.cos(math.radians(y/1e6)))*111200>80:continue
 if k[0]=='w' and vals(e,'P10689') and k[1:] not in vals(e,'P10689'):continue
 if not any(t['id']=='Q32815' for t in vals(e,'P31')):continue
 f={}
 for name,prop in [('year','P571'),('open','P1619')]:
  years=sorted(set(int(t['time'][1:].split('-')[0]) for t in vals(e,prop) if t['precision']>=9 and t['time'].startswith('+')))
  if years:f[name]=' / '.join(str(a) for a in years if 0<a<=2026)
 for l in ['tr','en']:
  title=e.get('sitelinks',{}).get(l+'wiki',{}).get('title')
  if title:f[l]=title
 for name,prop in fields.items():
  a=[v['id'] for v in vals(e,prop) if v.get('id')]
  if a:f[name]=a;ids.update(a)
 out[k]=dict(x=x,y=y,q=q,f=f)
labels=batches(sorted(ids),'labels')
for h in out.values():
 for name in fields:
  if name in h['f']:
   values=[labels.get(a,{}).get('labels',{}) for a in h['f'].pop(name)]
   names=[(v.get('tr') or v.get('en'))['value'] for v in values if v.get('tr') or v.get('en')]
   if names:h['f'][name]=' · '.join(dict.fromkeys(names))
(root/'profiles89.json').write_text(json.dumps(out,ensure_ascii=False,separators=(',',':')))
import collections
print(len(out),collections.Counter(k for h in out.values() for k in h['f']))
