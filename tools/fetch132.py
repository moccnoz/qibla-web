"""Retrieve the specific OSM objects in the atlas and nearby mapped mosque buildings."""
import json,sys,time,subprocess
from pathlib import Path

# Candidate footprints inside mapped mosque compounds. Both OSM objects
# are refreshed and containment checked again on every build.
COMPOUNDS={
    'w406275340':'w1201094761', 'w506577972':'w506577897',
    'w923111377':'w830605936', 'w1017304619':'w1017304620',
    'w1304555047':'w1378804637', 'w1355204490':'w1355204489',
    'w1383977883':'w465403878', 'w1383977891':'w1383977890',
}

def inventory():
    return {r[0]:r for f in sorted(Path('public/atlas/regions45').glob('g*.json'))
            for r in json.loads(f.read_bytes())['records'] if r[3] in ('CN','HK','KR','KP','JP','US')}

def fetch(dest,query):
    if dest.exists(): return
    for attempt in range(4):
        server=['overpass-api.de','overpass.private.coffee'][attempt%2]
        try:
            data=subprocess.check_output(['curl','-fsS','--compressed','--max-time','120','-A','QibleAtlas/1.0 (https://qible.app/)', '--data-urlencode','data=[out:json][timeout:85];'+query,'https://'+server+'/api/interpreter'])
            obj=json.loads(data)
            if 'remark' in obj or 'elements' not in obj: raise ValueError(obj.get('remark','invalid response'))
            if dest.name=='compounds.json' and len(obj['elements'])!=len(COMPOUNDS):
                raise ValueError('Incomplete compound lookup')
            print(dest,len(obj['elements']),flush=True)
            dest.write_bytes(data)
            time.sleep(5)
            return
        except (ValueError,subprocess.CalledProcessError) as e:
            print(str(e)[:100],flush=True)
            time.sleep(10*(attempt+1))
    raise RuntimeError(dest)

if __name__=='__main__':
    folder=Path(sys.argv[1]);folder.mkdir(exist_ok=True,parents=True)
    rows=inventory()
    for prefix,kind,size in [('w','way',1000),('r','relation',100),('n','node',220)]:
        ids=sorted(k[1:] for k in rows if k.startswith(prefix))
        for i in range(0,len(ids),size):
            q=kind+'(id:'+','.join(ids[i:i+size])+')'
            if prefix=='n':q+='->.pts;way(around.pts:85)["building"="mosque"]'
            fetch(folder/(prefix+str(i)+'.json'),q+';out geom;')
    fetch(folder/'compounds.json','way(id:'+','.join(k[1:] for k in COMPOUNDS)+');out geom;')
