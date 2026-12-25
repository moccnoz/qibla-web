const fs=require('fs'),assert=require('assert/strict'),vm=require('vm');
const P=require('../public/atlas/probe16.js'),D=require('../public/atlas/discovery12.js');
const report=require('../public/atlas/results16.json'),feed=require('../public/atlas/evidence12.json');
const A=require('../tools/audit16.json'),G=require('../tools/geometry16.json');
const O=vm.runInNewContext(fs.readFileSync('public/atlas/optics.js','utf8')+';Optics');
require('../tools/score16.cjs');
assert.equal(A.length,431);
assert.equal(G.length,431);
assert.equal(A.filter(o=>o.held).length,89);
for(const [key,m,n,f] of [['ist',22,24,0],['par',7,7,0],['blind',13,17,6],['extra',10,16,0],['fresh',3,6,2]]){
 const s=report.scores[key][3];assert.deepEqual([s.match,s.visible,s.falseOnEmpty],[m,n,f])
}
assert.deepEqual(report.items.filter(o=>o.reviewX!=null).map(o=>o.id),['0','22','40','65','p1','p2','p9','p11','p16']);
assert.equal(report.review.length,13);assert.equal(report.review.filter(r=>r.t!=null).length,4);
assert.deepEqual(report.carpet.map(o=>[o.match,o.falseOnEmpty]),[[13,24],[13,9]]);
assert.equal(report.par[0].match,12);assert.equal(report.ist[0].match,20);
for(const item of feed.sites.flatMap(o=>o.rows)){
 assert(D.safe(item));
 if(item.detector!==16)continue;
 const i=A.findIndex(o=>o.hash===item.hash);if(i<0)continue;
 const d=require('../tools/audit15.json')[i].live;
 const q=P.decide(d,A[i].live,require('../tools/audit14.json')[i]?.x14);
 assert.equal(item.probe16.x,q.x);
 assert.deepEqual(item.probe16.lines,G[i].rows.filter((_,j)=>q.keep[j]));
 assert(!D.safe({...item,probe16:{...item.probe16,x:2}}));
 assert(!D.safe({...item,pixels:item.pixels^1}))
}
const z=new Float32Array(577*384),head=require('../public/atlas/head16.json');
assert.throws(()=>P.measure(z,head,[.5,.5,2],[]));
for(let i=1;i<=576;i++)z[i*384]=1;
assert(Number.isFinite(P.measure(z,head,[0,1,2],[[0,0,1,1]]).context));
const photo=(day,ref,delta=3)=>({axis:O.wrap(ref+delta),err:2,delta,ref,lines:[[],[],[],[]],confirmed:true,niche16:true,uncertainty:4,hash:String(day),date:'2024-03-0'+day});
const a=photo(1,359),b=photo(2,1);
const check=(r,t)=>assert.equal(O.compare16(r,178).reason,t);
check([a],'single');check([a,{...b,hash:a.hash}],'single');check([a,{...b,date:a.date}],'single');
check([a,{...b,confirmed:false}],'invalid');check([a,{...b,side:true}],'single');check([a,{...b,niche16:false}],'single');
check([a,photo(2,179)],'conflict');check([a,photo(2,0,25)],'conflict');
check([a,{...b,ref:181,flip:true}],'compared');
const c=O.compare16([a,b],178);
assert.deepEqual([c.wall,c.rows,c.wallOuter,c.rowOuter,c.rowWall],[0,3,2,5,3]);
const s=require('../public/atlas/samples10.json').filter((o,i)=>report.items[i].x!=null&&report.items[i].rows.length);
assert.equal(s.length,20);assert.equal([...new Set(s.map(o=>o.key))].filter(k=>O.groups(s.filter(o=>o.key===k)).length>=2).length,3);
const hits=require('../public/atlas/samples10.json').filter((o,i)=>report.items[i].front&&report.items[i].row);
assert.equal(hits.length,18);
assert.equal([...new Set(hits.map(o=>o.key))].filter(k=>O.groups(hits.filter(o=>o.key===k)).length>=2).length,2);
console.log('PASS · V16 context, carpet support, data integrity, dates, repeats, conflicts and north crossing')
