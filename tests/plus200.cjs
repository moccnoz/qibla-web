const {chromium,webkit}=require('playwright'),assert=require('node:assert/strict'),{setup,inspect}=require('./mobile96.cjs');
(async()=>{for(const driver of [chromium,webkit]){
 const browser=await driver.launch();
 try{
 const p=await setup(browser),errors=[];p.on('console',m=>{if(m.type()==='error'&&m.text().includes('plus200'))console.log(m.text().slice(0,450))});p.on('pageerror',e=>{console.log(e.message);errors.push(e.message)});p.setDefaultTimeout(10000);
 if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
 await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
 const ev=f=>p.evaluate(f),click=k=>p.locator('[data-plus='+k+']').first().click();
 await ev(()=>Tools87.open());await click('home');await click('times');
 await p.waitForSelector('.times200 strong');
 assert.equal(await p.locator('.times200 strong').count(),6);
 console.log(driver.name(),await p.locator('.times200 strong').allTextContents());
 for(const w of [320,390,820,1280]){
  await p.setViewportSize({width:w,height:780});await p.waitForTimeout(200);
  const issues=await p.evaluate(inspect);console.log(w,issues.slice(0,4));
  assert(await ev(()=>dlg.scrollWidth<=dlg.clientWidth+2))
 }
 await click('home');await click('camera');await click('home');
 await ev(()=>{
  window.stopped200=false;Object.defineProperty(screen,'orientation',{value:{angle:0}});
  Object.defineProperty(window,'DeviceOrientationEvent',{value:class{}});
  Object.defineProperty(navigator,'mediaDevices',{value:{getUserMedia:async()=>({getTracks:()=>[{stop:()=>window.stopped200=true}]})}});
  Object.defineProperty(HTMLMediaElement.prototype,'srcObject',{writable:true,value:null});
  HTMLMediaElement.prototype.play=async()=>{}
 });
 await click('camera');
 await ev(()=>window.dispatchEvent(Object.assign(new Event('deviceorientationabsolute'),{absolute:true,alpha:160,beta:90,gamma:0})));
 console.log(await p.locator('.plus200 [role=status]').textContent());assert(await p.locator('.lens200 b').isVisible());await click('home');assert(await ev(()=>window.stopped200));
 await ev(()=>showDetail(0));await click('visit');await ev(()=>Plus200.home());await click('visits');
 await p.waitForSelector('#journal200 path.leaflet-interactive');await click('item');await p.waitForTimeout(650);
 await ev(()=>Turkey20.start());
 const axis=await ev(()=>Turkey20.preview(Turkey20.number({type:'way',id:394091691})).axis);
 assert.equal(axis,172.13);
 const duplicate=await ev(()=>{const r=Turkey20.number({type:'eren',id:279288}),p=Turkey20.preview(r);const all=[];Turkey20.near(p,300,all);
 return [p.d,Routes67.rank(p,all.map(o=>o.p),300).map(o=>o.p.n).filter(n=>/selman/i.test(n))]});assert.equal(duplicate[1].length,1);
 await ev(()=>Plus200.home());await click('route');await click('pan');await ev(()=>{cx+=2;paint()});await ev(()=>Plus200.home());await click('route');await click('add');await click('run');await p.waitForTimeout(450);console.log(await p.locator('.plus200 [role=status]').textContent());
 await p.waitForSelector('#along200 button');
 await p.locator('#along200 button').first().click();assert(await ev(()=>!dlg.open));
 const batch=await ev(async()=>{
  const el=document.createElement('div');el.id='lab-status';document.body.prepend(el);
  await Plus200.batch(['floor6-0','floor6-0','floor11-3'].map(s=>({img:'/atlas/photos/'+s+'.webp'})),()=>true);
  return el.textContent
 });
 console.log(batch);assert.match(batch,/^2 /);
 assert.deepEqual(errors,[]);console.log('plus OK')
 }finally{await browser.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
