"""Train a dense linear mihrab probe on the original 89 only. Group by mosque."""
import offline15
from dino15 import read, tools, dist, locate
import json, sys
from pathlib import Path
import numpy as np
from sklearn.linear_model import LogisticRegression
samples=read(dist/'samples10.json')
centres=read(tools/'labels10.json')['mihrab']
boxes={**read(tools/'regions11.json')['m'], **read(tools/'regions15.json')}
assert boxes.keys()==centres.keys()
groups=np.array([o['key'] for o in samples])
grid=(np.arange(24)+.5)/24
def load(cache,i):
    x=np.load(cache/(str(i)+'.npy'),allow_pickle=False)
    return x/np.linalg.norm(x,axis=2,keepdims=True)
def targets(o):
    box=boxes.get(o['id'])
    mask=np.zeros((24,24),np.int8)
    if box:
        x,t,w,b=np.array(box)/100
        u=np.abs(grid[None,:]-x)/w
        v=np.abs(grid[:,None]-(b+t)/2)/(b-t)
        mask[(u<.85)&(v<.72)]=-1
        mask[(u<.43)&(v<.43)]=1
        assert np.max(mask)==1
    return mask
def fit(data,indices):
    patches=[];y=[];weights=[]
    for i in indices:
        mask=targets(samples[i])
        y0,x0=np.indices(mask.shape)
        neg=(mask==0)&((x0+2*y0+i)%4==0)
        pos=mask==1
        good=pos|neg
        patches.append(data[i][good])
        y.extend(pos[good])
        weights.extend(np.where(pos[good],80/max(1,pos.sum()),1))
    model=LogisticRegression(C=4,max_iter=300,tol=1e-6,solver='lbfgs')
    model.fit(np.concatenate(patches),y,sample_weight=weights)
    return dict(w=model.coef_[0].round(6).tolist(),b=round(float(model.intercept_[0]),6))
def train(cache):
    data=[load(cache,i) for i in range(89)]
    scores=[None]*89
    for key in sorted(set(groups)):
        m=fit(data,np.where(groups!=key)[0])
        for i in np.where(groups==key)[0]:
            scores[i]=locate(data[i],m)
    def count(t):
        true=false=0
        for i,(x,y,score) in enumerate(scores):
            if score<t:continue
            label=centres.get(samples[i]['id'])
            if label is not None and abs(label-x)<=.12000001:true+=1
            else:false+=1
        return true,false
    choices=[]
    for k in range(-24,33):
        t=k/4
        a,b=count(t)
        choices.append((2*a/(a+b+len(centres)),a,-b,t))
    best=max(choices)
    threshold=best[-1]
    print('OOF F1, hits, -mistakes, threshold',best)
    print('candidates',[(k/2,count(k/2)) for k in range(-9,11)])
    for i,s in enumerate(scores):
        print(samples[i]['id'],centres.get(samples[i]['id']),s)
    m=fit(data,range(89))
    m.update(threshold=threshold)
    return m,scores
if __name__=='__main__':
    cache=Path(sys.argv[1])
    m,scores=train(cache)
    (cache/'oof.json').write_text(json.dumps(scores))
    (cache/'head15.json').write_text(json.dumps(m,separators=(',',':'))+'\n')
