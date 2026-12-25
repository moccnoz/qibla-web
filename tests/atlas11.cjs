const assert=require('node:assert/strict'),fs=require('node:fs'),vm=require('node:vm');
const read=n=>fs.readFileSync('public/atlas/'+n,'utf8'),O=vm.runInNewContext(read('optics.js')+';Optics');
const obs=(axis,d,params={})=>({axis,lines:[[]],date:'2025-01-0'+d,uncertainty:3,confirmed:true,...params});
const merge=(...rows)=>O.combine(rows,0,15);
const a=obs(359,1),b=obs(1,2);
assert.equal(merge(a).axis,null);
assert.equal(merge(a,obs(1,1)).reason,'single');
assert.equal(merge(a,b).axis,0);
assert.equal(merge(a,b).kind,'inside');
assert.equal(merge(b,...Array(8).fill(a)).axis,0);
assert.equal(merge(b,a).score,merge(a,b).score);
assert.equal(merge(a,obs(21,2)).kind,'conflict');
assert.equal(merge(a,obs(180,2)).axis,null);
assert.equal(merge(obs(45,1),obs(44,2)).kind,'outside');
assert.equal(merge(obs(14,1),obs(17,2)).kind,'boundary');
assert.equal(merge(a,obs(1,2,{confirmed:false})).axis,null);
assert.equal(merge(a,obs(1,2,{unstable:true})).axis,null);
assert.equal(merge(a,obs(1,2,{uncertainty:22})).reason,'wide');
assert.equal(merge(a,obs(1,2,{uncertainty:NaN})).reason,'invalid');
assert.equal(merge(obs(1,1,{lines:null,direct:1})).reason,'field');
for(const key of ['hash','video','original','source']){
 const r=merge(obs(0,1,{[key]:'same'}),obs(0,2,{[key]:'same'}),obs(1,2));
 assert.equal(r.groups,1);assert.equal(r.axis,null)
}
const prev=JSON.parse(read('results10.json')),results=JSON.parse(read('results11.json')),photos=JSON.parse(read('samples10.json')),labels=require('../tools/labels10.json');
assert.equal(results.items.length,89);
for(const [i,r] of results.items.entries()){
 assert.equal(r.hash,photos[i].hash);
 assert.equal(r.front,r.x!=null&&Math.abs(r.x-labels.mihrab[r.id])<=.12000001);
 assert.deepEqual(r.rows,prev.items[i].rows);
 for(const a of r.features11){
  assert(['m','b','d','w','c'].includes(a.type));assert(a.box.length===4&&a.box.every(Number.isFinite));if(a.type==='m')assert.equal(a.box[0],r.x);
 }
}
for(const [city,n,m,p] of [['ist',67,12,25],['par',22,4,9]]){
 const subset=results.items.filter((_,i)=>photos[i].city===city);
 assert.equal(subset.length,n);assert.equal(subset.filter(r=>r.front).length,m);assert.equal(subset.filter(r=>r.x!=null).length,p);
 assert.equal(results[city][1].proposed,p);assert.equal(results[city][1].match,m)
}
const sandbox={postMessage:v=>sandbox.result=v,importScripts:(...files)=>files.forEach(n=>vm.runInContext(read(n),ctx))},ctx=vm.createContext(sandbox);
vm.runInContext(read('worker11.js'),ctx);
for(const [width,height] of [[320,480],[480,320],[40,40]]){
 sandbox.onmessage({data:{width,height,pixels:new Uint8ClampedArray(4*width*height)}});
 assert.equal(sandbox.result.x,null);assert.equal(sandbox.result.rows.length,0);assert(Number.isFinite(sandbox.result.rank))
}
assert(!/fetch\(|XMLHttpRequest|sendBeacon/.test(read('structure11.js')+read('worker11.js')));
assert.match(read('atlas11.css'),/body:not\(\.dark\) #map:not\(\.sat5\) #grid\{filter:grayscale\(1\)/);
assert.match(read('world.js'),/'#e4e4e4'/);
console.log('PASS · V11 grouped evidence, conflicting ranges, north wrap, 89 outputs, worker and map palette');
