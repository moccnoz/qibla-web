const {chromium,webkit}=require('playwright'),{setup}=require('./mobile96.cjs'),assert=require('node:assert/strict');
const t=require('../public/atlas/tr20/index.json'),patch=require('../public/atlas/updates142.json'),keys=new Map(t.r.map((r,j)=>[r[0],j]));
const items=Object.entries(patch).filter(([,v])=>v.municipal271).map(([key,v])=>{
 const i=keys.get(key),j=keys.get(v.peer),r=t.r[i],peer=t.r[j];
 assert(v.d<=18&&v.distance271<=24&&r[4]===peer[4]&&!((r[5]|peer[5])&4)&&peer[1]===v.hint);
 return [i,j,v]
});
assert.equal(items.length,8);assert.equal(new Set(items.map(r=>r[1])).size,items.length);
(async()=>{for(const driver of [chromium,webkit]){
 const b=await driver.launch();
 try{
 const p=await setup(b);
 if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
 await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
 await p.evaluate(async()=>{await Turkey20.start();await Enrich121.start();await UX120.load()});
 const result=await p.evaluate(({items,n})=>{
 const bad=[];
 for(const [i,j,v] of items){
  const a=Turkey20.preview(i),b=Turkey20.preview(j);
  if(Locale52.name102(a)!=='≈ '+v.hint||Locale52.name102(b)!==v.hint||!Routes67.same97(a,b,v.d))bad.push([i,v.peer,Locale52.name102(a),Locale52.name102(b)])
 }
 let missing=0;for(let i=0;i<n;i++)if(!Locale52.name102(Turkey20.preview(i)))missing++;
 return {bad,missing}
 },{items,n:t.r.length});
 console.log(driver.name(),items.length,result.missing,result.bad.length,result.bad.slice(0,5));assert.equal(result.bad.length,0)
 }finally{await b.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
