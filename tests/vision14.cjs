const fs=require('node:fs'),assert=require('node:assert/strict'),vm=require('node:vm');
const read=f=>fs.readFileSync('public/atlas/'+f,'utf8'),json=f=>JSON.parse(read(f+'.json'));
const r=json('results14'),old=json('results13'),audit=require('../tools/audit14.json'),truth=require('../tools/labels10.json');
require('../tools/score14.cjs');
assert.equal(new Set(audit.filter(o=>o.group!=='asset').map(o=>o.hash)).size,324);
assert.equal(r.items.length,89);
r.items.forEach((o,i)=>{
 assert.equal(o.x13,old.items[i].x);
 assert.deepEqual(o.rows,old.items[i].rows);
 assert.equal(o.front,o.x!=null&&Math.abs(o.x-truth.mihrab[o.id])<=.12000001);
 if(o.cue14==='symmetry')assert(!o.features11.some(f=>f.type==='m'))
});
for(const [city,count,match,proposed] of [['ist',67,12,17],['par',22,7,7]]){
 const group=r.items.filter((o,i)=>json('samples10')[i].city===city);
 assert.equal(group.length,count);assert.equal(group.filter(o=>o.front).length,match);
 assert.equal(group.filter(o=>o.x!=null).length,proposed);
 assert.equal(r[city][1].match,match);assert.equal(r[city][1].proposed,proposed);
 assert.deepEqual(r[city][0],old[city][0])
}
for(const o of json('evidence12').sites.flatMap(s=>s.rows)){
 const rec=audit.find(a=>a.hash===o.hash);if(!rec||o.detector!==14)continue;
 assert.equal(o.review,'candidate');assert.equal(o.pixels,Number(rec.rows>0)+2*Number(rec.x13!=null||rec.x14!=null))
}
const ctx=vm.createContext({importScripts:(...files)=>files.forEach(f=>vm.runInContext(read(f),ctx)),postMessage:r=>ctx.result=r});
vm.runInContext(read('worker14.js'),ctx);
ctx.onmessage({data:{width:120,height:80,pixels:new Uint8ClampedArray(120*80*4)}});
assert.equal(ctx.result.x,null);assert.equal(ctx.result.x13,null);
const O=vm.runInNewContext(read('optics.js')+';Optics');
const entries=[358,0,2].map((axis,i)=>({axis,date:`2026-11-0${i+1}`,uncertainty:3,confirmed:true,lines:[[]]}));
assert.equal(O.combine(entries,0,15).drift,1);
assert.equal(O.combine([...entries,...entries],0,15).drift,1);
assert.equal(O.combine(entries.slice(0,2),0,15).spread,2);
console.log('PASS · V14 archive, proposal preservation, independent trial, worker and source sensitivity');
