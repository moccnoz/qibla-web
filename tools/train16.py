"""Two spatial verifiers on frozen DINOv2 tokens. Leave each mosque out in turn."""
import offline15
from train15 import load, samples, groups, grid, boxes, read, tools, dist, Path, sys, json, np, LogisticRegression

labels=read(tools/'labels10.json')['rows']
geometry=read(tools/'geometry16.json')
def pool(z,x,y,r):
    return z[max(0,y-r):y+r+1,max(0,x-r):x+r+1].mean(axis=(0,1))
def descriptor(z,x,y):
    return np.concatenate([pool(z,x,y,1),pool(z,x,y,4),
                           pool(z,x,max(0,y-4),2),pool(z,x,min(23,y+4),2)])
def training(i,z):
    id=samples[i]['id']
    box=boxes.get(id)
    feat=[]; target=[]
    for y in range(1,24,3):
        for x in range(1,24,3):
            if box and abs(grid[x]-box[0]/100)<max(.16,box[2]/100) and box[1]-10<grid[y]*100<box[3]+10:
                continue
            feat.append(descriptor(z,x,y)); target.append(False)
    if box:
        x,t,w,b=np.array(box)/100
        for row in np.linspace(t+.2*(b-t),b-.2*(b-t),5):
            for col in (x-w*.22,x,x+w*.22):
                feat.append(descriptor(z,int(24*col),int(24*row))); target.append(True)
    ratio=geometry[i]['ratio']
    distance=np.ones((24,24))
    for a,h in labels.get(id,[]):
        v=1-h/(420*ratio)+(grid-.5)*np.tan(np.radians(a))/ratio
        distance=np.minimum(distance,np.abs(grid[:,None]-v))
    pos=distance<.055
    y,x=np.indices((24,24))
    neg=(distance>.125)&(y>=8)&((x+y*3+i)%5==0)
    keep=pos|neg
    return [(np.array(feat),np.array(target)),(z[keep],pos[keep])]

def fit(data,ids,k):
    feats=[]; targets=[]; weights=[]
    for i in ids:
        a,t=data[i][k]
        feats.append(a);targets.append(t)
        weights.extend(np.where(t,100/max(1,sum(t)),1))
    model=LogisticRegression(C=4,max_iter=300,solver='lbfgs',tol=1e-6)
    model.fit(np.concatenate(feats),np.concatenate(targets),sample_weight=weights)
    return dict(w=model.coef_[0].round(6).tolist(),b=round(float(model.intercept_[0]),6))
if __name__=='__main__':
    cache=Path(sys.argv[1])
    assert [s['hash'] for s in samples]==[o[0] for o in read(cache/'records.json')[:89]]
    data=[training(i,load(cache,i)) for i in range(89)]
    out=Path(sys.argv[2])
    out.mkdir(exist_ok=True)
    for j,key in enumerate(sorted(set(groups))+[None]):
        ids=[i for i,g in enumerate(groups) if g!=key]
        m=dict(context=fit(data,ids,0),carpet=fit(data,ids,1))
        (out/(str(j)+'.json')).write_text(json.dumps(dict(m,held=key),separators=(',',':'))+'\n')
        print(j,key,flush=True)
