const assert=require('node:assert/strict');
const E=require('../public/atlas/evidence9.js'),api=require('../public/atlas/scan.cjs'),{harvest}=require('../public/atlas/harvest.cjs'),snapshot=require('../public/atlas/evidence9.json');
const {maquette,atelier}=require('../public/atlas/maquette.js'),camera=require('../public/atlas/camera9.js');
const valid=new Map(E.sites.map(s=>[s[1],s]));
assert.equal(new Set(snapshot.items.map(x=>x.hash)).size,snapshot.items.length);
assert(snapshot.items.length>0&&snapshot.items.length<=96);
assert(snapshot.items.every(x=>E.accept(valid.get(x.key),x,api)?.review==='candidate'));
const row=snapshot.items[0],site=valid.get(row.key);
for(const changes of [{img:'https://example.org/image.jpg'},{url:'javascript:alert(1)'},{date:'2100-01-01'},{license:'copyright'},{hash:'none'},{title:'Exterior dome'},{key:'way:42'}])assert(!E.accept(site,{...row,...changes},api));
assert.equal(E.select(site,[row,{...row,url:row.url+'duplicate'}],api).length,1);
assert(!E.accept(E.sites[2],{...row,key:E.sites[2][1],title:'Hagia Sophia interior',description:'',date:'2019-01-01'},api));
for(const id of [0,1,2,6]){
 const mesh=maquette(id,7),draw=atelier(mesh,208);
 assert(mesh.v.every(Number.isFinite));
 const frames=[0,.3,.7,1].map(t=>draw(.35*(1-t),t).slice());
 assert(frames.every(a=>a.some(x=>x)));
 const open=frames.at(-1),far=draw(0,1,false);
 assert(open.some((x,i)=>x!==far[i]));
 assert(camera(1).zoom>camera(0).zoom);
 assert.equal(camera(1,false).zoom,1)
}
(async()=>{
 let calls=0;
 const test=await harvest(snapshot,async(m,method)=>{
  calls++;
  if(method==='near')throw Error('offline');
  return m===site?[row,row]:[]
 },0);
 assert.equal(calls,24);
 assert.equal(test.items.length,snapshot.items.length);
 assert(test.status.every(s=>s.failed.join()==='near'));
 await assert.rejects(()=>harvest(snapshot,async()=>{throw Error('network')},0),/preserved/);
 await assert.rejects(()=>harvest(snapshot,async()=>[],0),/preserved/);
 let throttled=0;
 await assert.rejects(()=>harvest(snapshot,async()=>{throttled++;throw Error('rate')},0),/preserved/);
 assert.equal(throttled,1);
 console.log('Pass: eight sites, validated Commons feed, rate limit, offline retention, camera & cutaway')
})().catch(e=>{console.error(e);process.exitCode=1})
