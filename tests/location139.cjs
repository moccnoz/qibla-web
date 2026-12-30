const {chromium,webkit}=require('playwright'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
(async()=>{for(const driver of [chromium,webkit]){
 const browser=await driver.launch();
 try{for(const mobile of [false,true]){
 const p=await browser.newPage({isMobile:mobile,hasTouch:mobile,viewport:{width:mobile?375:1360,height:810},locale:'tr-TR',permissions:['geolocation'],geolocation:{latitude:39.93,longitude:32.85,accuracy:18},serviceWorkers:'block'});
 p.setDefaultTimeout(8500);
 if(process.env.MOCK_GEO)await p.addInitScript(()=>{
  Object.defineProperty(navigator,'geolocation',{value:{
   getCurrentPosition(success){setTimeout(()=>success({coords:{latitude:39.93,longitude:32.85,accuracy:18},timestamp:Date.now()}),150)}
  }})
 });
 const errors=[];p.on('pageerror',e=>errors.push(e.message));
 await p.route('**/*',r=>{
  const u=new URL(r.request().url());
  if(u.host!=='qible.app')return r.abort();
  if(process.env.LIVE)return r.continue();
  const f=path.resolve('public','.'+decodeURIComponent(u.pathname)+(u.pathname.endsWith('/')?'index.html':''));
  return fs.existsSync(f)&&fs.statSync(f).isFile()?r.fulfill({path:f}):r.abort()
 });
 const click=s=>p.locator(s).first()[mobile?'tap':'click'](),wait=f=>p.waitForFunction(f),ev=f=>p.evaluate(f);
 await p.goto('https://qible.app/tr/',{waitUntil:'domcontentloaded'});
 await wait(()=>globalReady8);
 await click('.locate87');
 await wait(()=>Location76.get()?.lat===39.93);
 await p.waitForTimeout(550);
 assert(await ev(()=>!document.querySelector('.fix76').hidden&&Math.abs(cx-xy5(39.93,32.85)[0])<.001));
 console.log(driver.name(),mobile,'map OK');
 await click('[data-a="feature:compass"]:visible');
 await wait(()=>nav7?.gps&&nav7.point.lat===39.93);
 await click('[data-a="nav7:map"]');
 await wait(()=>!dlg.open);
 console.log('compass OK');
 await ev(()=>{Location76.clear();window.calls=0;
 navigator.geolocation.getCurrentPosition=(yes,no)=>{calls++;yes({coords:{latitude:42,longitude:30,accuracy:30},timestamp:Date.now()-(calls===1?90000:0)})}});
 await click('.locate87');await wait(()=>dlg.open||Location76.get());
 console.log('stale retry',await ev(()=>[calls,Location76.get()?.lat,dlg.open]));
 assert.equal(await ev(()=>Location76.get()?.lat),42);
 await ev(()=>{
  Location76.clear();
  window.cleared=false;
  navigator.geolocation.getCurrentPosition=(yes,no)=>no({code:2});
  navigator.geolocation.watchPosition=(yes,no)=>{
   no({code:2});
   setTimeout(()=>yes({coords:{latitude:40,longitude:31,accuracy:45},timestamp:Date.now()}),100);
   return 37
  };
  navigator.geolocation.clearWatch=id=>window.cleared=id===37
 });
 await click('.locate87');
 await wait(()=>Location76.get()?.lat===40&&window.cleared);
 await ev(()=>{
  Location76.clear();
  Object.defineProperty(navigator,'permissions',{value:{query:async()=>({state:'granted'})}});
  navigator.geolocation.getCurrentPosition=(yes,no)=>no({code:1})
 });
 await click('.locate87');
 await p.waitForSelector('.help101');
 assert.match(await p.locator('.help101').innerText(),/Site izni açık/);
 await ev(()=>{window.calls=0;navigator.geolocation.getCurrentPosition=yes=>{
  calls++;setTimeout(()=>yes({coords:{latitude:41,longitude:30,accuracy:18},timestamp:Date.now()}),450)
 }});
 await click('[data-a=retryGPS101]');
 await ev(()=>{Location76.clear(false);window.joined=Location76.request()});
 await wait(()=>Location76.get()?.lat===41);
 assert.equal(await ev(()=>calls),1);
 console.log('watch, cleanup, permissions and retry OK');
 await p.goto('https://qible.app/yon/',{waitUntil:'domcontentloaded'});
 await click('#gps');
 await wait(()=>Number(document.querySelector('#lat').value)===39.93&&!document.querySelector('#gps').disabled);
 assert.deepEqual(errors,[]);console.log('guide OK');await p.close()
 }}finally{await browser.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
