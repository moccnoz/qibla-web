// node tools/train10.cjs /path/to/frames [--istanbul]
// Images are read only from disk. See ATLAS.md for the frozen manifest and index order.
const fs=require('node:fs'),path=require('node:path'),{execFileSync}=require('node:child_process');
const root=fs.existsSync('dist/vision10.js')?'dist':'public/atlas',dir=process.argv[2];
const V=require(path.resolve(root,'vision10.js')),L=require('./labels10.json');
// class-balanced ridge regression, solve in sample space, return a compact linear predictor
function fit(pairs){
 const n=pairs.length,nPos=pairs.filter(x=>x[1]).length;
 const A=pairs.map(([a,y],i)=>Float64Array.from([...pairs.map(([b],j)=>V.dot(a,b)+(i===j?.24*2*(y?nPos:n-nPos)/n:0)),y?1:-1]));
 for(let i=0;i<n;i++){
  const p=A[i][i];if(!(p>0))throw Error('ridge');
  for(let j=i;j<=n;j++)A[i][j]/=p;
  for(let k=0;k<n;k++)if(k!==i){
   const t=A[k][i];for(let j=i;j<=n;j++)A[k][j]-=t*A[i][j]
  }
 }
 return pairs[0][0].map((_,k)=>+pairs.reduce((s,[a],j)=>s+a[k]*A[j][n],0).toFixed(6))
}
function train(rows){
 return {front:fit(rows.map(a=>[a.im.front,!!a.x])),floor:fit(rows.map(a=>[a.im.floor,!!a.bands])),
 crop:fit(rows.filter(a=>a.x).flatMap(({im,x})=>[[im.crop(x),true],...[.18,.38,.62,.82].filter(t=>Math.abs(t-x)>.17).map(t=>[im.crop(t),false])]))}
}
module.exports={train};
if(require.main===module){
const samples=require(path.resolve(root,'samples10.json')),only=process.argv.includes('--istanbul');
const all=samples.filter(o=>!only||o.city==='ist').map(o=>{
 const file=path.resolve(dir,o.id+'.jpg');
 const checksum=require('node:crypto').createHash('sha256').update(fs.readFileSync(file)).digest('hex');
 if(checksum!==require('./frames10.json')[o.id])throw Error('Thumbnail changed: '+file);
 const b=execFileSync('magick',[file,'-auto-orient','-resize','480x480>','-depth','8','-colorspace','sRGB','ppm:-']);
 const [head,w,h]=b.subarray(0,64).toString('latin1').match(/^P6\s+(\d+)\s+(\d+)\s+255\s/);
 const im=V.frame(b.subarray(head.length),+w,+h),geo=V.geometry(im);
 return {o,im,geo,x:L.mihrab[o.id],bands:L.rows[o.id]}
});
const ist=all.filter(a=>a.o.city==='ist'),model=train(ist);
const folds=new Map([...new Set(ist.map(a=>a.o.key))].map(k=>[k,train(ist.filter(a=>a.o.key!==k))]));
const items=all.map(({o,im,geo,x,bands})=>{
 const pred=V.predict(im,folds.get(o.key)||model,geo);
 const r=pred.rows[0],ratio=im.h/im.w;
 const angle=r?Math.atan2((r[3]-r[1])*ratio,r[2]-r[0])*180/Math.PI:null;
 const bottom=r?(1-r[1]-(.5-r[0])*(r[3]-r[1])/(r[2]-r[0]))*ratio*420:null;
 const matchRow=!!(r&&bands?.some(([a,b])=>Math.abs(angle-a)<=3&&Math.abs(bottom-b)<=.04*ratio*420));
 const matchX=pred.x!=null&&!!x&&Math.abs(pred.x-x)<=.12+1e-9;
 if(process.env.VERBOSE)console.log(o.id,angle?.toFixed(1),bottom?.toFixed(0),bands?'R':'-',matchRow?'✓':'',pred.x,x,matchX?'✓':'');
 return {id:o.id,hash:o.hash,...pred,angle:angle==null?null:+angle.toFixed(2),row:matchRow,front:matchX,hasRow:!!bands,hasFront:!!x}
});
function stats(city){
 const a=items.filter((_,i)=>all[i].o.city===city);
 return ['row','front'].map((k,i)=>{
  const count=f=>a.filter(f).length,proposed=t=>i?t.x!=null:!!t.rows.length,visible=t=>i?t.hasFront:t.hasRow;
  return {match:count(t=>t[k]),proposed:count(proposed),visible:count(visible),falseOnEmpty:count(t=>proposed(t)&&!visible(t)),total:a.length}
 })
}
const report={ist:stats('ist'),par:stats('par')};
console.log(report);
if(!only){
 fs.writeFileSync(root+'/weights10.js','const weights10='+JSON.stringify(model)+';\n');
 fs.writeFileSync(root+'/results10.json',JSON.stringify({...report,items})+'\n')
}

}
