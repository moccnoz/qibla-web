const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
const t=require('../public/atlas/tr20/index.json'),patch=require('../public/atlas/updates142.json'),keys=new Map(t.r.map((r,j)=>[r[0],j]));
const changes=[];
for(const [key,v] of Object.entries(patch)){
 if(!v.estimated201&&!v.near201)continue;
 const j=keys.get(key),r=t.r[j];
 if(v.near201){
  const peer=t.r[keys.get(v.peer)];
  assert.equal(peer[1],v.hint);assert.equal(peer[4],r[4]);assert(v.d<=18);assert(!(peer[5]&4))
 }
 if(v.estimated201)assert.equal(t.a[j],null);
 changes.push([j,v])
}
(async()=>{for(const driver of [chromium,webkit]){
 const browser=await driver.launch();
 try{
  const p=await setup(browser),errors=[];p.on('pageerror',e=>errors.push(e.message));
  if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
  await p.addInitScript(()=>localStorage.setItem('qible-live67','false'));
  await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
  await p.evaluate(async()=>{await Turkey20.start();await Enrich121.start();await UX120.load()});
  const bad=await p.evaluate(items=>items.filter(([j,v])=>{
   const p=Turkey20.preview(j);
   return v.estimated201? p.axis!==v.axis||!Number.isFinite(p.delta):Locale52.name102(p)!=='≈ '+v.hint
  }).map(([j])=>j),changes);
  assert.deepEqual(bad,[]);
  async function pick(key,n=1){
   await p.evaluate(([j,n])=>{if(dlg.open)dlg.close();Turkey20.pick(j);showDetail(n)},[keys.get(key),n]);await p.waitForTimeout(700)
  }
  await pick('e504581',0);assert.match(await p.innerText('.angles200 + small + small'),/yaklaşık/);
  await pick('w392401023');assert.match(await p.innerText('.rev-head h2'),/≈ İmamağa/);
  await pick('w142870654');await p.waitForFunction(()=>document.querySelector('#outside101 img')?.naturalWidth>0,null,{timeout:12000});
  for(const [id,year] of [['w255550130','1950'],['w523266742','1992'],['w235332175','1223']]){
   await pick(id);const box=p.locator('.factsBody121 .plus200');
   assert((await box.innerText()).includes(year));
   await box.locator('summary').click();
   await p.waitForFunction(()=>document.querySelector('.factsBody121 .plus200 img')?.naturalWidth>0,null,{timeout:12000});
   for(const width of [320,390,820]){
    await p.setViewportSize({width,height:800});await p.waitForTimeout(190);
    assert.deepEqual(await p.evaluate(inspect),[]);
   }
  }
  assert.deepEqual(errors,[]);console.log(driver.name(),changes.length,'checked')
 }finally{await browser.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
