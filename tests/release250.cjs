const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
(async()=>{for(const driver of [chromium,webkit]){
 const browser=await driver.launch();
 try{
 const p=await setup(browser),errors=[];p.on('pageerror',e=>{errors.push(e.message);console.log(e.message)});
 if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
 p.setDefaultTimeout(15000);await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
 const ev=f=>p.evaluate(f),click=s=>p.locator(s).first().click();
 await ev(()=>Tools87.open());
 const check=async key=>{for(const w of [320,390,820,1280]){
  await p.setViewportSize({width:w,height:760});await p.waitForTimeout(210);
  const errors=await p.evaluate(inspect);if(errors.length)console.log(key,w,errors.slice(0,4));
  if(process.env.SCREEN&&w===390&&driver===chromium)await p.screenshot({path:'../v203/'+key+'.png'});
  assert(await ev(()=>dlg.scrollWidth<=dlg.clientWidth+2))
 }};
 await check('tools');await click('[data-dash250=report]');await p.waitForSelector('.dash250 svg path');assert.equal(await p.locator('.dash250 svg path').count(),81);
 await check('report');
 const html=await ev(()=>{
  const create=URL.createObjectURL;let blob;
  URL.createObjectURL=b=>{blob=b;return create(b)};
  const click=HTMLAnchorElement.prototype.click;
  try{HTMLAnchorElement.prototype.click=()=>{};Array.from(document.querySelectorAll('.dash250 button')).find(b=>b.textContent.includes('HTML')).click()}
  finally{URL.createObjectURL=create;HTMLAnchorElement.prototype.click=click}
  return blob.text()
 });
 assert.equal((html.match(/<tr>/g)||[]).length,82);assert(!html.includes('<script'));
 await p.locator('.dash250 select').selectOption('country');assert.equal(await p.locator('.dash250 details').count(),Object.keys(require('../public/atlas/report230.json').country).length);
 await ev(()=>Extend250.discovery());await p.waitForSelector('.place250');await check('guide');
 await p.locator('.dash250 select').first().selectOption('sinan');await click('.place250 button:last-child');await p.locator('.dash250 select').first().selectOption('saved');assert.equal(await p.locator('.place250').count(),1);
 await ev(()=>Plus200.home());await click('[data-plus=route]');
 const track='<gpx><trk><trkseg><trkpt lat="41.008" lon="28.975"/><trkpt lat="41.009" lon="28.98"/></trkseg></trk></gpx>';
 await p.setInputFiles('.track217 input',{name:'test.gpx',mimeType:'application/gpx+xml',buffer:Buffer.from(track)});
 await click('[data-plus=run]');await p.waitForSelector('#along200 button');await check('track');
 await ev(()=>{dlg.close();const j=Turkey20.number({type:'way',id:305128418});Turkey20.pick(j);showDetail(1)});
 await p.waitForFunction(()=>document.querySelectorAll('#outside101 img').length===2);
 await click('.zoom250');await p.keyboard.press('ArrowRight');assert.match(await p.innerText('.viewer250'),/2 \/ [23]/);await p.keyboard.press('Escape');
 await p.waitForSelector('.viewer250',{state:'detached'});assert.deepEqual(errors,[]);console.log(driver.name(),'OK')
 }finally{await browser.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
