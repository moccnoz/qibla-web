"""Aggregate only search referrals and internal article links, no pageview estimates."""
from pathlib import Path
from collections import defaultdict
import gzip, json, sys, re
articles=json.loads(Path('tools/articles131.json').read_bytes())
period=sys.argv[1]
assert re.fullmatch(r'20\d\d-(0[1-9]|1[012])',period)
totals=defaultdict(lambda:[0,0])
for lang in ('tr','ar','en'):
    index=defaultdict(list)
    for key,links in articles.items():
        if lang in links:
            index[links[lang].replace(' ','_').encode()].append(key)
    with gzip.open(Path(sys.argv[2])/(lang+'.gz')) as stream:
        for row in stream:
            src,target,kind,n=row.rstrip().split(b'\t')
            if target not in index: continue
            if src==b'other-search' and kind==b'external': slot=0
            elif kind==b'link': slot=1
            else: continue
            for key in index[target]: totals[key][slot]+=int(n)
if len(totals)<100 or not totals.get('w109862851') or not totals.get('r18055570'):
    raise SystemExit('Incomplete clickstream')
print(len(totals),sorted(totals.items(),key=lambda x:-sum(x[1]))[:6])
Path('public/atlas/interest131.json').write_text(json.dumps(dict(period=period,
    source='Wikimedia Clickstream tr/ar/en · CC0',url='https://dumps.wikimedia.org/other/clickstream/'+period+'/',
    counts=totals),sort_keys=True,separators=(',',':'))+'\n')
