const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
(async()=>{
 for(const driver of [chromium,webkit]){
  const browser=await driver.launch();
  try{
   const p=await setup(browser);
   if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
   p.setDefaultTimeout(12000);
   for(const path of ['tr/yakinimdaki-camiler/','en/mosques-near-me/','tr/hakkinda/','en/about/','tr/?rehber=52']){
    await p.goto('https://qible.app/'+path);
    if(!path.includes('?')){
     assert.equal(await p.locator('[rel=canonical]').getAttribute('href'),p.url());
     JSON.parse(await p.locator('script[type="application/ld+json"]').first().textContent());
     assert.equal(await p.locator('[data-guide79]').count(),0);
     for(const width of [320,390,820]){
      await p.setViewportSize({width,height:844});
      assert.deepEqual(await p.evaluate(inspect),[],path);
     }
     continue
    }
    await p.waitForSelector('.roots134');
    await p.evaluate(()=>{window.events134=[];window.gtag=(...args)=>events134.push(args);document.addEventListener('click',e=>{if(e.target.closest('.roots134'))e.preventDefault()},true)});
    for(const surface of ['how_it_works','about']){
     if(surface==='about')await p.locator('[data-a="v33:about52"]').click();
     const a=p.locator('#dialog .roots134');
     assert.equal(await a.count(),1);
     assert.equal(new URL(await a.getAttribute('href')).searchParams.get('utm_content'),surface);
     assert(!/İstanbul camileri/.test(await p.locator('#dialog').innerText()));
     for(const width of [320,390,820]){
      await p.setViewportSize({width,height:760});
      await a.scrollIntoViewIfNeeded();
      assert.deepEqual(await p.evaluate(inspect),[]);
      assert((await a.locator('b').boundingBox()).height>=44);
      if(width===390&&process.env.SHOT)await a.screenshot({path:'../v134/'+surface+'.png'});
     }
     await a.locator('b').click();
     assert.deepEqual(await p.evaluate(()=>events134.filter(x=>x[1]==='editorial_outbound_click').at(-1)[2].surface),surface);
    }
   }
   console.log(driver.name(),'OK')
  }finally{await browser.close()}
 }
})().catch(e=>{console.error(e);process.exitCode=1})
