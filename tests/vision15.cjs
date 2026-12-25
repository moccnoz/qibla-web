const assert=require('node:assert/strict'),fs=require('fs');
const read=n=>JSON.parse(fs.readFileSync('public/atlas/'+n+'.json'));
const r=read('results15'),before=read('results14'),head=read('head15');
const probe=require('../public/atlas/probe15.js'),audit=require('../tools/audit15.json');
require('../tools/score15.cjs');
assert.equal(audit.length,431);assert.equal(head.w.length,384);
assert.equal(new Set(audit.filter(o=>o.group!=='asset').map(o=>o.hash)).size,388);
for(const [i,o] of r.items.entries()){
 assert.equal(o.hash,before.items[i].hash);
 assert.deepEqual(o.rows,before.items[i].rows);
 assert.equal(o.x14,before.items[i].x);
 const [x,y,s]=audit[i].held;
 assert.equal(o.x,s>=head.threshold?x:null);assert.equal(o.score15,s);
 assert.equal(o.peakY,y);assert(!o.features11.some(b=>b.type==='m'))
}
const hit=(x,t)=>x!=null&&Math.abs(x-t)<=.12000001;
const cases=r.cases;
assert.equal(cases.length,17);
assert.equal(cases.filter(o=>!hit(o.x14,o.t)&&hit(o.x,o.t)).length,13);
assert.deepEqual(cases.filter(o=>!hit(o.x,o.t)).map(o=>o.id),[75,156]);
for(const [key,m,n,f] of [['ist',22,24,4],['par',7,7,5],['blind',15,17,11],['fresh',4,6,4],['extra',11,16,2]]){
 const a=r.scores[key][2];assert.deepEqual([a.match,a.visible,a.falseOnEmpty],[m,n,f])
}
for(const o of read('evidence12').sites.flatMap(s=>s.rows)){
 const d=audit.find(d=>d.hash===o.hash);
 if(d&&o.detector===15){
  assert.equal(o.niche15,d.live[2]>=head.threshold?d.live[0]:null);
  assert.equal(!!(o.pixels&2),o.niche15!=null);
  assert.equal(o.review,'candidate')
 }
}
const z=new Float32Array(577*384);
assert.throws(()=>probe.locate(z,head));
for(let i=1;i<=576;i++)z[i*384]=1;
const w=Array(384).fill(0);w[1]=5;
for(let i=7;i<=11;i++)z[(1+24*i+6)*384+1]=50;
assert.equal(probe.locate(z,{w,b:0,threshold:2})[0],.27083);
assert.equal(probe.locate(z,{w,b:0,threshold:6})[0],null);
assert.equal(probe.apply({x:.7,features11:[{type:'m'}]},[null,.5,1]).x,null);
console.log('PASS · V15 grouped evaluation, 431 files, model head, feed and unchanged row geometry');
