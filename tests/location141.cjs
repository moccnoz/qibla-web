const {chromium,webkit}=require('playwright'),assert=require('node:assert/strict'),{setup}=require('./mobile96.cjs');
(async()=>{for(const driver of [chromium,webkit]){
 const browser=await driver.launch();
 try{
 const p=await setup(browser),errors=[];
 p.on('pageerror',e=>errors.push(e.message));p.setDefaultTimeout(6500);
 if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
 await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
 const tap=a=>p.locator('[data-geo="'+a+'"]').tap();
 await p.evaluate(()=>{
  navigator.geolocation.getCurrentPosition=(yes,no)=>no({code:1});
  Object.defineProperty(navigator,'permissions',{value:{query:async()=>({state:'denied'})}})
 });
 await p.locator('.locate87').tap();
 await p.locator('[data-a=pick141]').tap();
 for(const width of [320,375,768,1280]){
  await p.setViewportSize({width,height:760});
  const size=await p.evaluate(()=>{const b=document.querySelector('#geo141');return [b.scrollWidth,b.clientWidth]});
  assert(size[0]<=size[1]+1,JSON.stringify(size))
 }
 await p.keyboard.press('ArrowLeft');await tap('confirm');
 assert(await p.evaluate(()=>Location76.get().manual&&!document.querySelector('.fix76').hidden));
 await p.locator('[data-a="feature:compass"]:visible').first().click();
 await p.waitForFunction(()=>nav7?.point.manual);
 await p.locator('[data-a="nav7:map"]').click();
 await tap('clear');assert(await p.evaluate(()=>!Location76.get()));
 await p.evaluate(()=>{window.stopped=0;
 navigator.geolocation.watchPosition=ok=>{window.sendFix=ok;return 79};
 navigator.geolocation.clearWatch=n=>{if(n===79)stopped++};
 navigator.geolocation.getCurrentPosition=ok=>ok({coords:{latitude:41,longitude:29,accuracy:140},timestamp:Date.now()})});
 await p.locator('.locate87').tap();
 const fix=(lat,accuracy)=>p.evaluate(([latitude,accuracy])=>sendFix({coords:{latitude,longitude:29,accuracy},timestamp:Date.now()}),[lat,accuracy]);
 await fix(41,160);assert.equal(await p.evaluate(()=>Location76.get().accuracy),140);
 await fix(41,10);assert.equal(await p.evaluate(()=>stopped),1);
 for(const width of [320,390,768,1280]){
  await p.setViewportSize({width,height:760});await p.waitForTimeout(200);
  const ok=await p.evaluate(()=>[...document.querySelectorAll('[data-geo]')].every(b=>{
   const r=b.getBoundingClientRect();return r.left>=0&&r.right<=innerWidth&&b.contains(document.elementFromPoint(r.x+r.width/2,r.y+r.height/2))
  }));assert(ok,String(width))
 }
 await tap('follow');await fix(41.001,12);
 assert(await p.evaluate(()=>Math.abs(cy-xy5(41.001,29)[1])<.001));
 await tap('stop');await fix(41.002,12);assert.equal(await p.evaluate(()=>Location76.get().lat),41.001);
 await tap('follow');await p.evaluate(()=>dispatchEvent(new Event('pagehide')));
 assert.equal(await p.evaluate(()=>stopped),3);
 assert.deepEqual(errors,[]);console.log(driver.name(),'manual, controls, refinement, follow, stop OK')
 }finally{await browser.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
