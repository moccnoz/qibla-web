const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
(async()=>{for(const driver of [chromium,webkit]){
 const b=await driver.launch();
 try{
  const p=await setup(b),errors=[];p.on('pageerror',e=>errors.push(e.message));
  if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
  await p.addInitScript(()=>localStorage.setItem('qible-live67','false'));
  await p.setViewportSize({width:390,height:844});
  await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
  assert.deepEqual(await p.evaluate(()=>Scan126.fields273('YAPIM YILI ١٩٥٠; Onarım 2001\nMimarı: Ali Usta\n1500 m²\nYapım 1950 ve onarım 2020').map(a=>a.kind)),['build','repair','architect','date']);
  assert.deepEqual(await p.evaluate(()=>Plus200.repeat274([[.1,.55,.8,.6],[.1,.6,.8,.7]],[[.2,.6,.9,.55]])),[true,false]);
  await p.evaluate(()=>moveTo(6));
  const grip=p.locator('.grip97'),map=p.locator('.map275');
  for(const width of [320,390,430]){
   await p.setViewportSize({width,height:740});await map.click();
   assert.equal(await p.getAttribute('#card','data-level97'),'0');
   await map.click();assert.equal(await p.getAttribute('#card','data-level97'),'1');
   await grip.press('ArrowUp');assert.equal(await p.getAttribute('#card','data-level97'),'2');
   await grip.press('ArrowDown');assert.deepEqual(await p.evaluate(inspect),[])
  }
  const report=await p.evaluate(async()=>{
   const el=document.createElement('div');el.id='lab-status';document.body.prepend(el);
   await Plus200.batch(['floor6-0','floor11-3'].map(n=>({img:'/atlas/photos/'+n+'.webp'})),()=>true);
   return [el.querySelectorAll('line').length,el.querySelectorAll('line:not([stroke-dasharray])').length]
  });
  console.log(driver.name(),report);assert(report[0]>=report[1]&&report[1]>0);
  await p.goto('https://qible.app/en/mosques/il-istanbul/');
  await p.locator('a.row').first().click();await p.waitForSelector('figure');
  assert(await p.locator('a[href*="/en/mosques/il-istanbul/#"]').count());
  assert.deepEqual(errors,[])
 }finally{await b.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
