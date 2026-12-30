"""Stage only OSM-linked image metadata. Review before publishing."""
from pathlib import Path
import json,re,subprocess,sys,time,urllib.parse
A=Path('public/atlas');dest=Path(sys.argv[2]);dest.mkdir(exist_ok=True)
skip=set(json.load(open(A/'town125.json')))|set(json.load(open(A/'photos101.json')))
ids={k for k,n,y,x,d,f,*_ in json.load(open(A/'tr20/index.json'))['r'] if not f&4}
cats={}
for line in open(sys.argv[1]):
 k,y,x,t,_=json.loads(line)
 if k not in ids or k in skip:continue
 s=t.get('wikimedia_commons','')
 if s.startswith('Category:') and re.search('cami|mosque|mesci|masjid',s,re.I):cats[k]=s
print('categories',len(cats),flush=True)
for k,cat in sorted(cats.items())[:int(sys.argv[3])]:
 file=dest/k
 if file.exists():continue
 q=dict(action='query',format='json',formatversion=2,generator='categorymembers',gcmtitle=cat,gcmtype='file',gcmlimit=12,prop='imageinfo|coordinates',colimit='max',iiprop='url|sha1|size|extmetadata',iiextmetadatafilter='Artist|LicenseShortName|LicenseUrl',iiurlwidth=640)
 r=subprocess.run(['curl','--compressed','-fsS','--max-time','18','-A','QibleProfile/1.0 (https://qible.app/)','https://commons.wikimedia.org/w/api.php?'+urllib.parse.urlencode(q)],capture_output=True)
 if r.returncode:
  print(k,r.stderr[:85],flush=True)
  if b'429' in r.stderr or b'403' in r.stderr:break
 elif b'"error":' not in r.stdout:file.write_bytes(r.stdout)
 time.sleep(1)
