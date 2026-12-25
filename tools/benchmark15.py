"""Reproduce the model audit. Holds the 200, 35 and 64 out of training."""
import offline15
from train15 import train, load, locate, read, tools, dist, samples
import json, sys
from pathlib import Path
from dino15 import extract, catalogue
def run(cache,more):
    m=read(dist/'head15.json')
    oof=read(cache/'oof.json')
    audit=[]
    ids=set()
    for folder,records in [(cache,read(tools/'audit14.json')),(more,read(tools/'baseline15.json'))]:
        keys=read(folder/'records.json')
        assert len(keys)==len(records)
        for i,(r,(key,sha)) in enumerate(zip(records,keys)):
            assert r['hash']==key and key not in ids
            ids.add(key)
            x,y,score=locate(load(folder,i),m)
            record={'hash':key,'group':r['group'],'live':[x,y,score]}
            if r['group']=='archive':
                assert samples[i]['hash']==key
                record['held']=oof[i]
            audit.append(record)
    assert len(audit)==431
    return audit
if __name__=='__main__':
    cache,more=map(Path,sys.argv[1:3])
    if len(sys.argv)==8:
        weights,archive,extra,trial,fresh=sys.argv[3:]
        extract(weights,cache,catalogue(archive,extra,trial))
        extract(weights,more,[(Path(fresh)/(o['hash']+'.jpg'),o['hash'],o['sha256']) for o in read(tools/'extra15.json')])
        m,oof=train(cache)
        assert m==read(dist/'head15.json')
        (cache/'oof.json').write_text(json.dumps(oof))
    audit=run(cache,more)
    (tools/'audit15.json').write_text(json.dumps(audit,separators=(',',':'))+'\n')
