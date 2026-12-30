const assert=require('node:assert/strict'),{chromium,webkit}=require('playwright'),{setup}=require('./mobile96.cjs');
(async()=>{
 const b=await (process.env.KIT?webkit:chromium).launch();
 try{
 const p=await setup(b),ev=s=>p.evaluate(s),errors=[];
 p.on('pageerror',e=>{errors.push(e.message);console.log(e.message)});
 p.setDefaultTimeout(6500);
 await p.addInitScript(()=>{
  Object.defineProperty(navigator,'platform',{value:'iPhone'});
  window.gpsCalls=0;
  Object.defineProperty(navigator,'permissions',{value:{query:async()=>({state:window.grant101?'granted':'denied'})}});
  Object.defineProperty(navigator,'geolocation',{value:{getCurrentPosition(ok,no){
   window.gpsCalls++;
   if(window.gpsCalls===1||window.gpsCalls===3)return no({code:1});
   ok({coords:{latitude:41.0086,longitude:28.9802,accuracy:12},timestamp:Date.now()})
  }}})
 });
 if(process.env.REAL)await p.route('https://*.wikimedia.org/**',r=>r.continue());
 await p.goto('https://qible.app/tr/');await p.waitForTimeout(1150);
 await ev('moveTo(6)');await p.waitForTimeout(750);
 for(const trigger of ['.name101','.openPhoto']){
  await p.locator('#card '+trigger).tap();
  await p.waitForFunction(()=>document.querySelector('#outside101 img')?.naturalWidth>0);
  assert(await ev("section===0&&document.querySelector('#outside101 img').src===card.querySelector('.facade19').src"));
  await p.waitForTimeout(450);
  if(process.env.SHOT)await p.screenshot({path:'../a101.png'});
  await p.locator('[data-a=zoom101]').tap();
  assert.equal(await p.locator('[data-a=zoom101]').getAttribute('aria-expanded'),'true');
  await p.locator('#dialog [data-a=close]').first().tap()
 }
 await p.locator('.locate87').tap();await p.waitForSelector('.help101');
 assert((await p.locator('.help101').innerText()).includes('Safari Web Siteleri'));
 await p.waitForTimeout(350);if(process.env.SHOT)await p.screenshot({path:'../g101.png'});
 await p.locator('[data-a=retryGPS101]').tap();
 await p.waitForFunction(()=>!!Location76.get());assert.equal(await ev('gpsCalls'),2);
 await ev('Location76.clear();window.grant101=true');
 await p.locator('.locate87').tap();
 await p.waitForFunction(()=>!!Location76.get());assert.equal(await ev('gpsCalls'),4);
 console.log('GPS and analysis OK');
 await ev('Turkey20.start()');
 const idx=await ev("Turkey20.number({type:'way',id:1372798302})");
 console.log('record',idx);
 assert(Number.isInteger(idx));await ev('Turkey20.pick('+idx+')');
 await p.waitForFunction(()=>!!Selected67.state(selectedPlace())?.image101);
 console.log(await ev("[selectedPlace().n,Selected67.state(selectedPlace()).image101.title]"));
 if(process.env.REAL){
  await p.waitForFunction(()=>card.querySelector('img.facade19')?.naturalWidth>0);
  await p.locator('#card .name101').tap();await p.waitForFunction(()=>document.querySelector('#outside101 img')?.naturalWidth>0);
  await ev("document.querySelector('#outside101 img').decode()");await p.waitForTimeout(550);await p.screenshot({path:'../adana101.png'})
 }
 const native=await setup(b);
 await native.context().grantPermissions(['geolocation'],{origin:'https://qible.app'});
 await native.context().setGeolocation({latitude:41.0086,longitude:28.9802,accuracy:12});
 await native.goto('https://qible.app/tr/');await native.waitForTimeout(1100);
 await native.locator('.locate87').tap({timeout:5000});
 await native.waitForFunction(()=>Location76.get()?.lat===41.0086,null,{timeout:7000});
 assert.deepEqual(errors,[]);console.log('mobile101 OK')
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
