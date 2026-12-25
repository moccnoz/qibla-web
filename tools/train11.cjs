// Usage: node tools/train11.cjs <frozen JPEG directory> [--istanbul]
const fs=require('node:fs'),crypto=require('node:crypto'),{execFileSync}=require('node:child_process');
const root=fs.existsSync('dist/structure11.js')?'dist':'public/atlas';
const V=require('../'+root+'/vision10.js'),A=require('../'+root+'/structure11.js');
const boxes=require('./regions11.json'),labels=require('./labels10.json'),digests=require('./frames10.json');
const sample=require('../'+root+'/samples10.json'),old=require('../'+root+'/results10.json');
const development=process.argv.includes('--istanbul'),dir=process.argv[2];
const data=sample.filter(o=>!development||o.city==='ist').map(o=>{
 const file=dir+'/'+o.id+'.jpg';
 if(crypto.createHash('sha256').update(fs.readFileSync(file)).digest('hex')!==digests[o.id])throw Error(o.id);
 const buf=execFileSync('magick',[file,'-auto-orient','-resize','480x480>','-depth','8','-colorspace','sRGB','ppm:-']);
 const [head,w,h]=buf.subarray(0,64).toString('latin1').match(/^P6\s+(\d+)\s+(\d+)\s+255\s/);
 const im=V.frame(buf.subarray(head.length),+w,+h),patch=A.grid(im),features=A.windows(im,patch),objects=[];
 for(const [i,t] of A.types.entries()){
  const z=boxes[t][o.id];if(!z)continue;
  for(const l of (Array.isArray(z[0])?z:[z])){
   const [x,y,width,b]=l.map(v=>v/100);
   for(const shift of [0,-.1,.1]){
    const region=[x+shift*width,y,width,b];
    objects.push({label:i,feat:patch(region),box:region})
   }
  }
 }
 for(const {box,feat} of features.filter((_,i)=>i%37===0)){
  if(!objects.some(a=>a.label>=0&&Math.abs(a.box[0]-box[0])<a.box[2]*.45&&Math.abs(a.box[3]-box[3])<.2))objects.push({label:-1,feat,box})
 }
 return {o,im,features,objects,layout:A.context(im),base:old.items.find(x=>x.hash===o.hash)}
});
function solve(A,n,k){
 for(let i=0;i<n;i++){
  const v=A[i][i];if(!(v>0))throw Error('invalid covariance');
  for(let j=i;j<n+k;j++)A[i][j]/=v;
  for(let r=0;r<n;r++)if(i!==r){
   const f=A[r][i];for(let j=i;j<n+k;j++)A[r][j]-=A[i][j]*f
  }
 }
}
const weights=a=>a.map(x=>+x.toFixed(7));
function fit(train){
 const items=train.flatMap(a=>a.objects).flatMap(o=>[o,{...o,feat:A.reflect(o.feat)}]),N=items[0].feat.length,K=A.types.length;
 const counts=Array.from({length:K},(_,i)=>items.filter(t=>t.label===i).length);
 const M=Array.from({length:N},(_,i)=>{const a=new Float64Array(N+K);a[i]=4;return a});
 for(const {feat:f,label} of items){
  const wt=label<0?.34:105/counts[label];
  for(let i=0;i<N;i++){
   const u=f[i]*wt;
   for(let j=0;j<N;j++)M[i][j]+=u*f[j];
   if(label>=0)M[i][N+label]+=u
  }
 }
 solve(M,N,K);
 const n=train.length,mat=train.map((a,i)=>Float64Array.from([...train.map((b,j)=>V.dot(a.im.front,b.im.front)+(i===j?.48:0)),labels.mihrab[a.o.id]?1:-1]));
 solve(mat,n,1);
 const scene=weights(train[0].im.front.map((_,i)=>train.reduce((s,a,j)=>s+a.im.front[i]*mat[j][n],0)));
 const a=train.map((x,i)=>Float64Array.from([...train.map((b,j)=>V.dot(x.layout,b.layout)+(i===j?.56:0)),labels.mihrab[x.o.id]?1:-1]));
 solve(a,n,1);
 const layout=weights(train[0].layout.map((_,i)=>train.reduce((s,x,j)=>s+x.layout[i]*a[j][n],0)));
 return {scene,layout,object:A.types.map((_,i)=>weights(M.map(a=>a[N+i])))}
}
const ist=data.filter(d=>d.o.city==='ist'),full=fit(ist);
const folds=new Map([...new Set(ist.map(d=>d.o.key))].map(k=>[k,fit(ist.filter(a=>a.o.key!==k))]));
const items=data.map(({o,im,features,base})=>{
 const r=A.infer(im,base,folds.get(o.key)||full,features),x=labels.mihrab[o.id];
 r.front=!!x&&r.x!=null&&Math.abs(r.x-x)<=.12000001;
 if(process.env.VERBOSE)console.log(o.id,x||'-',base.x??'-',r.x??'-',r.rank,r.front?'Y':'',r.features11.map(a=>a.type+':'+a.box[0]).join(' '));
 return r
});
const report={items};
for(const city of ['ist','par']){
 const rows=items.filter((_,i)=>data[i].o.city===city),count=f=>rows.filter(f).length;
 if(!rows.length)continue;
 report[city]=[old[city][0],{match:count(t=>t.front),proposed:count(t=>t.x!=null),visible:count(t=>t.hasFront),falseOnEmpty:count(t=>!t.hasFront&&t.x!=null),total:rows.length}];
 console.log(city,report[city][1])
}
if(!development){
 fs.writeFileSync(root+'/weights11.js','const weights11='+JSON.stringify(full)+';\n');
 fs.writeFileSync(root+'/results11.json',JSON.stringify(report)+'\n')
}
