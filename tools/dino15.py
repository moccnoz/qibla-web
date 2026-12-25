"""DINOv2-S/14, frozen feature extractor. No network access in inference."""
import offline15  # must be first, before native modules or threads
import hashlib, json, sys
from pathlib import Path
import numpy as np
from PIL import Image, ImageOps
import onnxruntime as ort
ort.disable_telemetry_events()
root = Path(__file__).resolve().parent.parent
dist = root / ('dist' if (root/'dist/vision10.js').is_file() else 'public/atlas')
tools = root/'tools'
def read(path):
    return json.loads(path.read_text())
def check(data,sha):
    if hashlib.sha256(data).hexdigest()!=sha:
        raise ValueError("Unexpected digest")
def model(path):
    meta=read(dist/'dino15.json')
    check(Path(path).read_bytes(),meta['sha256'])
    cfg=ort.SessionOptions()
    cfg.intra_op_num_threads=3
    cfg.inter_op_num_threads=1
    return ort.InferenceSession(str(path),cfg,providers=['CPUExecutionProvider'])
def features(s,im):
    image=ImageOps.exif_transpose(im).convert('RGB').resize((336,336),Image.Resampling.BILINEAR)
    x=np.asarray(image,np.float32)/255
    x=(x-np.array([.485,.456,.406],np.float32))/np.array([.229,.224,.225],np.float32)
    out=s.run(['last_hidden_state'],{'pixel_values':x.transpose(2,0,1)[None].copy()})[0][0,1:]
    assert out.shape==(576,384) and np.isfinite(out).all()
    return out.reshape(24,24,384)
def catalogue(archive,extra,trial):
    sums=read(tools/'frames10.json')
    for o in read(dist/'samples10.json'):
        yield Path(archive)/(o['id']+'.jpg'),o['hash'],sums[o['id']]
    for folder,name in [(extra,'extra13'),(trial,'extra14')]:
        for o in read(tools/(name+'.json')):
            yield Path(folder)/(o['hash']+'.jpg'),o['hash'],o['sha256']
    for record in read(tools/'audit14.json'):
        if record['group']=='asset':
            yield dist/record['hash'],record['hash'],None
def extract(weights,cache,items):
    s=model(weights)
    cache=Path(cache)
    cache.mkdir(exist_ok=True)
    records=[]
    for i,(src,key,sha) in enumerate(items):
        data=src.read_bytes()
        if sha: check(data,sha)
        with Image.open(src) as im:
            out=features(s,im)
        np.save(cache/(str(i)+'.npy'),out)
        records.append([key,hashlib.sha256(data).hexdigest()])
        if i%40==0: print(i+1,flush=True)
    (cache/'records.json').write_text(json.dumps(records))
    print('Processed',len(records))
def locate(data,m):
    grid=(np.arange(24)+.5)/24
    a=data@np.asarray(m['w'])+m['b']
    pad=np.pad(a,((1,1),(0,0)),mode='edge')
    v=.25*pad[:-2]+.50*pad[1:-1]+.25*pad[2:]
    y,x=np.unravel_index(v.argmax(),v.shape)
    # Weighted centre within one coherent response, not necessarily the peak of the arch.
    weights=np.where((v>=v.max()-3.0)&(np.abs(np.arange(24)-x)[None,:]<=7),np.exp(.55*(v-v.max())),0)
    px=np.average(grid,weights=weights.sum(axis=0))
    return [round(px,5),round(float(grid[y]),5),round(float(v[y,x]),5)]
if __name__=='__main__':
    if sys.argv[1] in ('--stdin','--tokens'):
        s=model(sys.argv[2])
        with Image.open(sys.stdin.buffer,formats=['JPEG']) as im:
            if max(im.size)>2048: raise ValueError('Oversize')
            z=features(s,im)
        if sys.argv[1]=='--tokens':
            sys.stdout.buffer.write(z.astype('<f4').tobytes())
            sys.exit(0)
        head=read(dist/'head15.json')
        x,y,score=locate(z/np.linalg.norm(z,axis=2,keepdims=True),head)
        print(json.dumps(x if score>=head['threshold'] else None))
    else:
        extract(sys.argv[1],sys.argv[2],catalogue(*sys.argv[3:]))
