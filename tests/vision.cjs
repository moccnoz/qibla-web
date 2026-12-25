const fs=require('node:fs'),assert=require('node:assert/strict'),vm=require('node:vm');
const root='public/atlas/',read=n=>fs.readFileSync(root+n,'utf8'),V=require('../'+root+'vision10.js');
const data=JSON.parse(read('samples10.json')),res=JSON.parse(read('results10.json'));
assert.equal(new Set(data.map(a=>a.hash)).size,89);
assert.equal(new Set(data.filter(a=>a.city==='ist').map(a=>a.key)).size,7);
assert.equal(res.items.length,89);
for(const city of ['ist','par']){
 const a=data.filter(o=>o.city===city).map(o=>{
  assert.equal(o.key==='way:437812893',city==='par');
  const r=res.items.find(x=>x.id===o.id);
  assert.equal(o.hash,r.hash);assert(o.license&&o.link&&o.url&&o.by);
  for(const l of [...r.refs,...r.rows])assert(l.length===4&&l.every(v=>v>=0&&v<=1));
  assert(r.x==null||r.x>=.1&&r.x<=.9);
  return r
 });
 assert.equal(a.length,city==='ist'?67:22);
 for(const [i,k] of ['row','front'].entries()){
  const count=f=>a.filter(f).length,positive=t=>i?t.hasFront:t.hasRow,detected=t=>i?t.x!=null:!!t.rows.length;
  assert.deepEqual(res[city][i],{match:count(t=>t[k]),proposed:count(detected),visible:count(positive),falseOnEmpty:count(t=>!positive(t)&&detected(t)),total:a.length})
 }
}
const sandbox={postMessage:x=>sandbox.reply=x,importScripts:n=>vm.runInContext(read(n),ctx)},ctx=vm.createContext(sandbox);
vm.runInContext(read('vision10.js'),ctx);
for(const angle of [0,9,-11]){
 const w=320,h=240,pixels=new Uint8ClampedArray(w*h*4);
 for(let j=0;j<h;j++)for(let i=0;i<w;i++){
  const axis=j-(i-w/2)*Math.tan(angle*Math.PI/180);
  const v=axis>165&&axis%17<4?245:35;
  pixels.set([v,v,v,255],4*(j*w+i))
 }
 const image=V.frame(pixels,w,h),g=V.geometry(image);
 assert(g.rows.length>=2);
 const [x,y,a,b]=g.rows[0];assert(Math.abs(Math.atan2((b-y)*h,(a-x)*w)*180/Math.PI-angle)<1);
 sandbox.onmessage({data:{width:w,height:h,pixels}});
 const weights=vm.runInContext('weights10',ctx);
 assert.equal(JSON.stringify(sandbox.reply),JSON.stringify(V.predict(image,weights,g)))
}
assert.throws(()=>V.frame(new Uint8Array(1),480,200));
assert.equal(V.geometry(V.frame(new Uint8Array(120*120*3),120,120)).rows.length,0);
assert(!/fetch\(|XMLHttpRequest|sendBeacon/.test(read('vision10.js')));
console.log('PASS · 89 samples, two cities, RGB geometry, slopes, worker, blank and malformed frames');
