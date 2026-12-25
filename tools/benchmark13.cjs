// node tools/benchmark13.cjs <frozen 89 dir> <35 additional JPEGs by source SHA1> [--write] [--refresh-feed]
'use strict';
const fs=require('node:fs'),path=require('node:path'),{execFileSync}=require('node:child_process'),{createHash}=require('node:crypto');
const root=path.resolve(fs.existsSync('dist/rows13.js')?'dist':'public/atlas'),at=n=>path.join(root,n);
const V=require(at('vision10.js')),R=require(at('rows13.js')),A=require(at('structure11.js'));
const {train}=require('./train10.cjs'),labels=require('./labels10.json'),digests=require('./frames10.json'),extra=require('./extra13.json');
const samples=require(at('samples10.json')),old=require(at('results11.json')),assert=require('node:assert/strict');
const weights=n=>JSON.parse(fs.readFileSync(at('weights'+n+'.js'),'utf8').trim().split('=')[1].slice(0,-1));
const W=weights(10),B=weights(11),[dir,more]=process.argv.slice(2);
function frame(file,check,size=480){
 const buf=fs.readFileSync(file);
 if(check)assert.equal(createHash('sha256').update(buf).digest('hex'),check,file);
 const pixels=execFileSync('magick',['-limit','memory','96MiB','-limit','disk','0',file,'-auto-orient','-resize',size+'x'+size+'>','-depth','8','-colorspace','sRGB','ppm:-']);
 const [head,w,h]=pixels.subarray(0,64).toString('latin1').match(/^P6\s+(\d+)\s+(\d+)\s+255\s/);
 return V.frame(pixels.subarray(head.length),+w,+h)
}
const all=samples.map(o=>{
 const im=frame(path.resolve(dir,o.id+'.jpg'),digests[o.id]);
 V.geometry(im);
 return {o,im,bands:labels.rows[o.id],x:labels.mihrab[o.id]}
});
const ist=all.filter(d=>d.o.city==='ist'),folds=new Map([...new Set(ist.map(d=>d.o.key))].map(k=>[k,train(ist.filter(a=>a.o.key!==k))]));
assert.deepEqual(train(ist).floor,W.floor);
function measure(r,im,bands){
 const l=r.rows[0],ratio=im.h/im.w;
 if(!l)return {row:false,angle:null};
 const [x,y,u,v]=l,angle=Math.atan2((v-y)*ratio,u-x)*180/Math.PI;
 const center=(1-y-(.5-x)*(v-y)/(u-x))*420*ratio;
 return {row:!!bands?.some(([a,b])=>Math.abs(angle-a)<=3&&Math.abs(center-b)<=.04*420*ratio),angle:+angle.toFixed(2)}
}
const items=all.map(({o,im,bands},i)=>{
 const before=old.items[i],model=folds.get(o.key)||W;
 assert.equal(o.hash,before.hash);
 const pre=V.predict(im,model);
 assert.deepEqual(pre.rows,before.rows);assert.equal(measure(pre,im,bands).row,before.row);
 const pred=R.predict(V,im,model),metrics=measure(pred,im,bands);
 const {x,...lines}=pred;
 // Preserve the separate, mosque-held-out niche benchmark, never substitute full-fit predictions.
 if(process.env.VERBOSE)console.log(o.id,metrics.angle,metrics.row,pred.method13);
 return {...before,...lines,...metrics}
});
const report={items};
for(const city of ['ist','par']){
 const subset=items.filter((_,i)=>samples[i].city===city),count=f=>subset.filter(f).length;
 report[city]=[{match:count(t=>t.row),proposed:count(t=>t.rows.length),visible:count(t=>t.hasRow),falseOnEmpty:count(t=>!t.hasRow&&t.rows.length),total:subset.length},old[city][1]];
 console.log(city,report[city][0])
}
const live=new Map(),audit={};
function run(im,key,group){
 const prev=A.infer(im,V.predict(im,W),B),r=R.predict(V,im,W,prev);
 const mask=q=>Number(q.rows.length>0)+2*Number(q.x!=null);
 assert.equal(r.x,prev.x);
 (audit[group]??=[]).push([key,mask(prev),mask(r)]);
 live.set(key,mask(r))
}
for(const {o,im} of all)run(im,o.hash,'catalogue');
for(const o of extra)run(frame(path.resolve(more,o.hash+'.jpg'),o.sha256),o.hash,'additional');
assert.equal(live.size,124);
for(const file of fs.readdirSync(at('photos')).sort()){
 if(!/\.(jpg|jpeg|webp|png)$/i.test(file))continue;
 run(frame(at('photos/'+file)),file,'assets')
}
run(frame(at('suleymaniye.webp')),'suleymaniye.webp','assets');
for(const [g,list] of Object.entries(audit))console.log(g,list.length,'before / after',...[1,2].map(k=>list.filter(a=>a[k]&1).length));
if(process.argv.includes('--scales'))for(const size of [420,360]){
 const counts=[[0,0],[0,0]];
 for(const o of samples.filter(o=>o.city==='par')){
  const im=frame(path.resolve(dir,o.id+'.jpg'),digests[o.id],size);
  for(const [i,r] of [V.predict(im,W),R.predict(V,im,W)].entries()){
   counts[i][0]+=Number(measure(r,im,labels.rows[o.id]).row);
   counts[i][1]+=Number(r.rows.length>0)
  }
 }
 console.log('Paris',size,'matched / proposed before and after',counts)
}
if(process.argv.includes('--write')){
 fs.writeFileSync(at('results13.json'),JSON.stringify(report)+'\n');
 fs.writeFileSync(path.join(__dirname,'audit13.json'),JSON.stringify(audit)+'\n')
}else{
 assert.deepEqual(report,require(at('results13.json')));
 assert.deepEqual(audit,require('./audit13.json'))
}
if(process.argv.includes('--refresh-feed')){
 const target=at('evidence12.json'),feed=JSON.parse(fs.readFileSync(target));
 for(const s of feed.sites)for(const o of s.rows){
  assert(live.has(o.hash));o.pixels=live.get(o.hash);o.detector=13
 }
 feed.updated=new Date().toISOString();
 fs.writeFileSync(target,JSON.stringify(feed)+'\n')
}
