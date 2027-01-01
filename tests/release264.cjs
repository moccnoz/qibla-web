const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
const A='../public/atlas/',t=require(A+'tr20/index.json'),ids=new Map(t.r.map((r,i)=>[r[0],i]));
const names=Object.entries(require(A+'updates142.json')).filter(([,v])=>v.q259).map(([k,v])=>[ids.get(k),v]);
assert.equal(names.length,16);
const photos=Object.entries(require(A+'town125.json')).filter(([,v])=>v.cover260).map(([k,v])=>[ids.get(k),v.hash]);
(async()=>{for(const driver of [chromium,webkit]){
 const b=await driver.launch();
 try{
  const p=await setup(b),errors=[];p.on('pageerror',e=>errors.push(e.message));
  if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
  await p.addInitScript(()=>localStorage.setItem('qible-live67','false'));
  await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
  await p.evaluate(async()=>{await Turkey20.start();await Enrich121.start();await UX120.load()});
  assert.deepEqual(await p.evaluate(()=>Scan126.years('١٩٨٤ ۱۲۲۳ 1984 1500 m² Kapasite 1300 1700 kişi 1905')),['1223','1905','1984']);
  const bad=await p.evaluate(async({names,photos})=>{
   const bad=[];
   for(const [i,v] of names){
    const a=Turkey20.preview(i);
    if(Locale52.name102(a)!=='≈ '+v.hint||!Plus200.detail(a).includes('/wiki/'+v.q259))bad.push(i)
   }
   for(const [i,h] of photos)if((await Enrich121.town125(Turkey20.preview(i)))?.hash!==h)bad.push(i);
   return bad
  },{names,photos});
  assert.deepEqual(bad,[]);
  for(const width of [320,390,820]){
   await p.setViewportSize({width,height:740});
   await p.evaluate(j=>{Turkey20.pick(j);showDetail(0)},names[0][0]);await p.waitForTimeout(400);
   assert.deepEqual(await p.evaluate(inspect),[]);
   await p.locator('.map263').click();assert(await p.evaluate(()=>!dlg.open));
   assert.equal(await p.evaluate(()=>selectedPlace().id),+t.r[names[0][0]][0].slice(1));
  }
  assert.deepEqual(errors,[]);console.log(driver.name(),names.length,photos.length,'OK')
 }finally{await b.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
