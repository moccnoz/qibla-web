const {setup,inspect}=require('./mobile96.cjs'),{chromium,webkit}=require('playwright'),assert=require('node:assert/strict');
(async()=>{for(const d of [chromium,webkit]){
 const b=await d.launch();try{
 const p=await setup(b);
 if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
 p.setDefaultTimeout(8000);
 const url='https://qible.app/tr/camilerin-kiblesi-dogru-mu/';
 if(process.env.MOCK_GEO)await p.addInitScript(()=>{
 Object.defineProperty(navigator,'geolocation',{value:{getCurrentPosition:ok=>ok({coords:{latitude:41.0086,longitude:28.9802,accuracy:12},timestamp:Date.now()})}})
});
await p.goto(url);
 assert.equal(await p.locator('link[rel="canonical"]').getAttribute('href'),url);
 assert.equal(JSON.parse(await p.locator('script[type="application/ld+json"]').textContent()).url,url);
 for(const width of [320,390,820]){
  await p.setViewportSize({width,height:780});
  assert.deepEqual(await p.evaluate(inspect),[]);
 }
 await p.goto('https://qible.app/tr/?rehber=52');
 await p.waitForSelector('.guideBody52');
 const failures=[];
 for(const [width,height] of [[320,568],[360,640],[390,844],[768,1024],[820,680],[920,640],[921,700],[970,680],[1024,768],[1050,760],[1051,740],[1120,720],[1121,710],[1280,800]]){
  await p.setViewportSize({width,height});await p.waitForTimeout(90);
  const info=await p.evaluate(()=>{
   const buttons=[...document.querySelectorAll('#top button')].filter(e=>e.offsetWidth);
   const empty=buttons.filter(e=>e.closest('.navi')&&!e.querySelector('svg')?.getBoundingClientRect().width&&!e.querySelector('span')?.offsetWidth);
   const overlap=buttons.filter((e,i)=>i&&e.getBoundingClientRect().left<buttons[i-1].getBoundingClientRect().right-1);
   return [dlg.scrollHeight-dlg.clientHeight,empty.length,overlap.length,document.querySelector('.guideBody52').scrollHeight]
  });
  if(process.env.SHOT&&[320,390,970].includes(width))await p.screenshot({path:'../v135/'+d.name()+width+'.png'});
  if(info.slice(0,3).some(x=>x>0))failures.push([width,info]);
 }
 console.log(d.name(),failures);
 await p.locator('#dialog [data-a=close]').first().click();
 await p.context().grantPermissions(['geolocation'],{origin:'https://qible.app'});
 await p.context().setGeolocation({latitude:41.0086,longitude:28.9802,accuracy:12});
 await p.locator('.locate87').click();
 await p.waitForFunction(()=>Location76.get()?.lat===41.0086&&!document.querySelector('.fix76').hidden);
 await p.locator('.live52').first().click();
 await p.waitForFunction(()=>nav7?.gps&&Math.abs(nav7.point.q-151.6)<0.2);
 console.log(d.name(),'map + compass OK');
 await p.evaluate(()=>{dlg.close();Location76.clear();Object.defineProperty(navigator.geolocation,'watchPosition',{value:undefined});Object.defineProperty(navigator.geolocation,'getCurrentPosition',{value:(_,err)=>err({code:2})})});
 await p.locator('.locate87').click();
 await p.locator('.help101 [data-a="v33:find52"]').click();
 await p.waitForFunction(()=>!dlg.open&&document.activeElement.id==='query');
 assert.deepEqual(failures,[]);
 }finally{await b.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
