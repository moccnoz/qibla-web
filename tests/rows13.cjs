const fs=require('node:fs'),assert=require('node:assert/strict'),vm=require('node:vm');
const root='public/atlas/',read=n=>fs.readFileSync(root+n,'utf8'),json=n=>JSON.parse(read(n+'.json'));
const prev=json('results11'),next=json('results13'),photos=json('samples10'),labels=require('../tools/labels10.json');
const audit=require('../tools/audit13.json'),extra=require('../tools/extra13.json');
const codes=new Map(audit.catalogue.concat(audit.additional).map(([key,a,b])=>[key,b]));
assert.equal(codes.size,124);assert.equal(extra.length,35);
assert.equal(audit.assets.length,43);
for(const entries of Object.values(audit))for(const [,before,after] of entries)assert.equal(before&2,after&2);
assert.equal(next.items.length,89);
for(const [i,r] of next.items.entries()){
 const b=prev.items[i],o=photos[i];
 assert.equal(r.hash,o.hash);assert.equal(r.hash,b.hash);assert.equal(r.hasRow,!!labels.rows[r.id]);
 assert.equal(r.x,b.x);assert.equal(r.front,b.front);assert.deepEqual(r.features11,b.features11);
 assert(!b.row||r.row);
 for(const l of [...r.rows,...r.refs])assert(l.length===4&&l.every(n=>n>=0&&n<=1));
 if(['p5','p17','p20'].includes(r.id)){assert.equal(r.method13,'strip');assert(r.row);assert(!b.rows.length)}
 if(r.id==='p18')assert(!r.rows.length);
 assert(r.rows.length?Number.isFinite(r.angle):r.angle===null)
}
for(const [k,matched,proposed,visible,negative] of [['ist',20,27,23,4],['par',12,12,13,0]]){
 const subset=next.items.filter((r,i)=>photos[i].city===k);
 assert.equal(subset.filter(r=>r.row).length,matched);
 assert.equal(subset.filter(r=>r.rows.length).length,proposed);
 assert.equal(subset.filter(r=>r.rows.length&&!r.hasRow).length,negative);
 assert.deepEqual(next[k][0],{match:matched,proposed,visible,falseOnEmpty:negative,total:subset.length});
 assert.deepEqual(next[k][1],prev[k][1])
}
for(const s of json('evidence12').sites)for(const o of s.rows){
 if(codes.has(o.hash)&&o.detector===13)assert.equal(o.pixels,codes.get(o.hash));
 assert.equal(o.review,'candidate')
}
const sandbox={postMessage:r=>sandbox.result=r,importScripts:(...files)=>files.forEach(n=>vm.runInContext(read(n),ctx))},ctx=vm.createContext(sandbox);
vm.runInContext(read('worker13.js'),ctx);
for(const [width,height] of [[100,140],[40,40],[180,120]]){
 sandbox.onmessage({data:{width,height,pixels:new Uint8ClampedArray(4*width*height)}});
 assert.equal(sandbox.result.rows.length,0);assert.equal(sandbox.result.x,null)
}
assert(!/fetch\(|XMLHttpRequest|sendBeacon|\.hash\b|\.id\b/.test(read('rows13.js')+read('worker13.js')));
assert(read('inspection10.js').includes("new Worker('worker14.js')"));
console.log('PASS · 89 frozen photos, 35 extra candidates, 43 assets, no loss of existing matches, same niche outputs');
