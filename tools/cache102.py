"""Build bundled preview files from the existing, attributed Commons inventory."""
import tempfile,json, re, pathlib, subprocess, concurrent.futures, threading, time, collections, os
from urllib.parse import urlsplit
root=pathlib.Path('public/atlas')
dest=root/'facades102';dest.mkdir(exist_ok=True)
def data(f):return json.loads((root/f).read_text())
assets={}
for row in [*data('photos101.json').values(),*data('interior121.json').values(),*(v.get(k) for f in sorted(root.glob('istanbul75-*.json')) for v in data(f.name).values() for k in ('cover','cover72','cover73','photo'))]:
 if not row or not all(row.get(k) for k in ('hash','title','by','license','url','img','link')):continue
 if not re.fullmatch('[0-9a-f]{40}',row['hash']) or not re.fullmatch('CC BY(-SA)? [1-4].0|CC0|Public domain',row['license']):continue
 if not re.match(r'https://(thumb|upload)\.wikimedia\.org/wikipedia/commons/thumb/',row['img']) or not row['url'].startswith('https://commons.wikimedia.org/wiki/File:'):continue
 assets[row['hash']]=row
print('eligible',len(assets),flush=True)
stop=threading.Event()
def build(item):
 h,o=item
 file=dest/(h+'.webp')
 if file.exists():return 'cached'
 if stop.is_set() or os.getenv('OFFLINE'):return 'missing'
 time.sleep(.12)
 attempt=subprocess.run(['curl','-sS','--max-time','13','--max-filesize','5000000','-A','QibleProfile/1.0 (https://qible.app/)','-w','%{http_code}',o['img']],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
 buf,code=attempt.stdout[:-3],attempt.stdout[-3:]
 if code==b'429':stop.set()
 if code!=b'200' or attempt.returncode:return code.decode(errors='replace')
 cmd=['cwebp','-quiet','-q','76','-resize',*(['640','0'] if o['meta']['w']>=o['meta']['h'] else ['0','640']),'-','-o','-']
 with tempfile.NamedTemporaryFile() as source:
  source.write(buf);source.flush();cmd[-3]=source.name
  result=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
 if result.returncode or result.stdout[8:12]!=b'WEBP':return 'invalid'
 file.write_bytes(result.stdout);return 'ok'
stats=collections.Counter()
with concurrent.futures.ThreadPoolExecutor(4) as pool:
 for i,x in enumerate(pool.map(build,assets.items())):
  stats[x]+=1
  if i%50==0:print(i,stats,flush=True)
print(stats)
credits={h:{k:o[k] for k in ('title','by','license','url','link')} for h,o in assets.items() if (dest/(h+'.webp')).exists()}
if credits:
 (dest/'credits.json').write_text(json.dumps({'modification':'Resized to 640 px and converted to WebP. Each preview retains its source license.','images':credits},ensure_ascii=False)+'\n')
 (root/'facades102.json').write_text(json.dumps({'hashes':sorted(credits)})+'\n')
