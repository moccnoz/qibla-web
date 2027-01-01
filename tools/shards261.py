"""Split Indonesian OSM outlines by atlas longitude. Input is the staging JSON from pbf261.py."""
from pathlib import Path
import json,collections,sys
a=Path('public/atlas')
source=Path(sys.argv[1])
pack=json.loads(source.read_bytes())
items=pack.pop('items')
groups=collections.defaultdict(dict)
for p in (a/'regions45').glob('g*.json'):
 for k,y,x,cc,*_ in json.loads(p.read_bytes())['records']:
  if cc=='ID' and k in items:
   groups[x//1000000][k]=items[k]
assert sum(map(len,groups.values()))==len(items)>0
assert all(95<=i<=141 for i in groups)
for i in range(95,142):
 (a/f'axes132-ID-{i}.json').write_text(json.dumps(dict(**pack,items=groups[i]),sort_keys=True,separators=(',',':'))+'\n')
print(len(items),max(map(len,groups.values())))
