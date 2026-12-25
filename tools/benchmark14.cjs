'use strict';
const fs=require('node:fs'),path=require('node:path'),{execFileSync}=require('node:child_process'),{createHash}=require('node:crypto');
const root=path.resolve(fs.existsSync('dist/rows13.js')?'dist':'public/atlas'),at=n=>path.join(root,n);
const V=require(at('vision10.js')),R=require(at('rows13.js')),A=require(at('structure11.js'));
const labels=require('./labels10.json'),digests=require('./frames10.json'),extra=require('./extra13.json');
const samples=require(at('samples10.json')),old=require(at('results13.json')),assert=require('node:assert/strict');
const weights=n=>JSON.parse(fs.readFileSync(at('weights'+n+'.js'),'utf8').trim().split('=')[1].slice(0,-1));
const W=weights(10),B=weights(11),[dir,more,blind]=process.argv.slice(2);
function frame(file,check,size=480){
 const buf=fs.readFileSync(file);
 if(check)assert.equal(createHash('sha256').update(buf).digest('hex'),check,file);
 const pixels=execFileSync('magick',['-limit','memory','96MiB','-limit','disk','0',file,'-auto-orient','-resize',size+'x'+size+'>','-depth','8','-colorspace','sRGB','ppm:-']);
 const [head,w,h]=pixels.subarray(0,64).toString('latin1').match(/^P6\s+(\d+)\s+(\d+)\s+255\s/);
 return V.frame(pixels.subarray(head.length),+w,+h)
}
const N=require(at('niche14.js')),fresh=require('./extra14.json'),live=new Map(),audit=[];
const match=(x,t)=>x!=null&&t!=null&&Math.abs(x-t)<=.12000001;
function run(im,hash,group){
 const p=R.predict(V,im,W,A.infer(im,V.predict(im,W),B)),q=N.refine(A,im,p);
 const record={hash,group,rows:p.rows.length,x13:p.x,x14:q.x,cue:q.cue14};
 audit.push(record);live.set(hash,Number(p.rows.length>0)+2*Number(q.x!=null||p.x!=null))
}
const items=old.items.map((r,i)=>{
 assert.equal(samples[i].hash,r.hash);
 const im=frame(path.resolve(dir,r.id+'.jpg'),digests[r.id]),q=N.refine(A,im,r);
 run(im,r.hash,'archive');
 return {...q,front:match(q.x,labels.mihrab[r.id])}
});
const summary={items};
for(const city of ['ist','par']){
 const a=items.filter((r,i)=>samples[i].city===city),count=f=>a.filter(f).length;
 summary[city]=[old[city][0],{match:count(t=>t.front),proposed:count(t=>t.x!=null),visible:count(t=>t.hasFront),falseOnEmpty:count(t=>!t.hasFront&&t.x!=null),total:a.length}];
 console.log(city,summary[city][1])
}
for(const [group,list,folder] of [['extra',extra,more],['blind',fresh,blind]])for(const o of list){
 assert(!live.has(o.hash));run(frame(path.resolve(folder,o.hash+'.jpg'),o.sha256),o.hash,group)
}
assert.equal(live.size,324);
for(const f of [...fs.readdirSync(at('photos')).filter(f=>/\.(jpg|jpeg|webp|png)$/i.test(f)).sort().map(f=>'photos/'+f),'suleymaniye.webp'])run(frame(at(f)),f,'asset');
if(process.argv.includes('--predict')){
 fs.writeFileSync(path.join(__dirname,'audit14.json'),JSON.stringify(audit)+'\n');
 fs.writeFileSync(at('results14.json'),JSON.stringify(summary)+'\n')
}else{
 assert.deepEqual(audit,require('./audit14.json'));
 const {trial,...saved}=require(at('results14.json'));assert.deepEqual(summary,saved)
}
if(process.argv.includes('--refresh-feed')){
 const target=at('evidence12.json'),feed=JSON.parse(fs.readFileSync(target));
 for(const s of feed.sites)for(const o of s.rows){
  assert(live.has(o.hash));o.pixels=live.get(o.hash);o.detector=14
 }
 fs.writeFileSync(target,JSON.stringify(feed)+'\n')
}
