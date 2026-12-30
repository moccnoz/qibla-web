"""Audit published totals. Optionally verify against the original registry CSV."""
import collections,csv,hashlib,json,re,sys
from pathlib import Path
A=Path(__file__).resolve().parents[1]/'public/atlas'
def read(f):return json.loads((A/f).read_text())
source=(A/'totals19.js').read_text()
c,p,v,s,d=[json.loads(l.split('=',1)[1].strip().rstrip(';')) for l in source.splitlines()[:5]]
tr=c['countries'][0][1];info=c['info'];provs=dict(c['provinces'])
assert len(provs)==len(c['provinces'])==81 and set(provs)==set(p['provinces'])
assert sum(p['provinces'].values())==p['pops']['TR']
assert all(sum(x.get(k,0) for x in provs.values())==y for k,y in tr.items())
assert info['raw']-info['duplicates']+info['added']+info['scan']['added']==tr['m']+tr['r']
a=read('tr20/index.json');m=read('matches30.json');st=read('tr20/stats.json')
assert info['sha256']==m['sha256'] and len(a['r'])==len(m['codes'])==len(a['a'])==st['total']
assert sum(st['raw'].values())-sum(st['excluded'].values())-sum(st['merges'].values())==st['total']
keys={r[0] for r in a['r']}
assert len(keys)==st['total'] and set(m['grouped'])<=keys and not set(m['links'])&set(m['grouped'])
raw=collections.Counter();grouped=collections.Counter();links=collections.Counter();waiting=collections.Counter()
for row,code in zip(a['r'],m['codes']):
 k=row[0];area=a['d'][row[4]][0];raw[area]+=1
 assert int(k in m['links'])+int(k in m['grouped'])+int(code!='0')==1
 if k not in m['grouped']:grouped[area]+=1
 if k in m['links']:links[area]+=1
 if code!='0':waiting[area]+=1
assert len(m['links'])==tr['linked'] and len(m['grouped'])==st['total']-tr['mapped']
for name,r in provs.items():
 assert (raw[name],grouped[name],links[name],waiting[name])==(st['areas'][name][0],r['mapped'],r['linked'],r['mapped']-r['linked']),name
assert sum(info['audit34']['remaining'].values())==sum(waiting.values())
if len(sys.argv)>1:
 f=Path(sys.argv[1]);assert hashlib.sha256(f.read_bytes()).hexdigest()==info['sha256']
 rows=list(csv.DictReader(f.open(encoding='utf-8-sig')))
 counts=collections.Counter(r['ILADI'] for r in rows)
 assert len(rows)==info['raw'] and len({tuple(r[x] for x in ['ILADI','ILCEADI','ADI','ADRES']) for r in rows})==len(rows)
 assert set(counts)==set(provs)
 print('extras',[(k,r['m']+r['r']-counts[k]) for k,r in provs.items() if counts[k]!=r['m']+r['r']])
assert len(set(p['pops'])|set(v['more'])|set(d['more']))==len(p['pops'])+len(v['more'])+len(d['more'])
for db in [v['records'],s,d['reports']]:
 for cc,r in db.items():
  x,y,z=[r.get(k) for k in ('m','r','total')]
  assert all(n is None or isinstance(n,int) and n>=0 for n in (x,y,z))
  if z!=None:assert (x or 0)+(y or 0)<=z,cc
  if x!=None and y!=None:assert x+y==z,cc
assert all(0<=(r[1] or 0)<=r[0] for r in d['records'].values())
assert all(x>=0 and y>=0 for x,y,*_ in p['osm'].values())
cities=read('metros87.json')+read('trCities88.json');centers=read('centers95.json')
assert all(-90<=lat<=90 and -180<=lng<=180 and type(n)==int and n>=0 for name,cc,lat,lng,i,n in cities)
assert len(cities)==len({x[4] for x in cities}) and set(centers)<={x[4] for x in cities} and len(centers)==len(set(centers))
center_ids=set(centers)
assert len({tuple(r[2:4]) for r in cities if r[4] in center_ids})==len(centers)
print('OK',len(provs),st['total'],tr['mapped'],len(cities),len(centers))
snapshot=json.loads(re.search(r'^const snapshot137=(.+);$',source,re.M)[1])
assert set(snapshot)==set(provs) and sum(n for n,_ in snapshot.values())==info['raw']
for id,(n,points) in snapshot.items():
 assert points==raw[id] and 0<n<=provs[id]['m']+provs[id]['r']
 if len(sys.argv)>1:assert n==counts[id]
coverage=json.loads((A/'coverage45.js').read_text().split('=',1)[1].strip().rstrip(';'))
country=collections.Counter();ids=set()
for f in (A/'regions45').glob('g*.json'):
 for k,y,x,cc,*_ in json.loads(f.read_text())['records']:
  assert k not in ids and abs(y)<=90000000 and abs(x)<=180000000
  ids.add(k);country[cc]+=1
assert dict(country)==coverage['counts']
directory=read('directory133.json')['rows']
assert len({r['id'] for r in directory})==len(directory)
for r in directory:assert abs(r['lat'])<=90 and abs(r['lng'])<=180
rank=read('rank136.json');glob=read('global129.json')
for measure,values in glob.items():
 for r in values:
  assert r['name'][0] in rank['locations'] and r['source'].startswith('https://')
  if measure!='undated':assert r['value']>0
for r in rank['started']+rank['total']:assert r['value']>0 and r['source'].startswith('https://')
assert {r[2][1] for r in rank['foot']}==set(provs)
assert len({r[2][4] for r in rank['foot']})==len(rank['foot'])
print('OK: map rows by country',len(country),len(ids),'supplements',len(directory),'grouped',len(m['grouped']))
