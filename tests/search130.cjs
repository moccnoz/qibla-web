const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
(async()=>{
 for(const driver of [chromium,webkit]){
  const b=await driver.launch();
  try{
   const p=await setup(b);
   const errors=[];
   p.on('pageerror',e=>errors.push(e.message));
   await p.goto('https://qible.app/tr/');
   const input=p.locator('#query'),rows=p.locator('#results .searchrow');
   await input.fill('Sarıyer');
   await p.waitForFunction(()=>document.querySelector('#results .searchrow')?.innerText.includes('İlçe · İstanbul'));
   await p.waitForFunction(()=>!Turkey20.pending()&&cities5.length>10000&&globalReady8);
   await input.fill('Büyük Sofulu Köyü');
   await p.waitForFunction(()=>document.querySelector('#results .searchrow')?.innerText.includes('Aladağ'));
   for(const [q,re] of [['Sarıyer',/Sarıyer\s+İlçe · İstanbul/],["Sarıyer’i",/İlçe · İstanbul/],['sariyer istanbul',/İlçe · İstanbul/],['İstanbul Sarıyer',/İlçe · İstanbul/],['Sarıyer Camii',/Sarıyer Cami/i],['Türkiye',/Türkiye\s+Ülke/],['Fransa',/Fransa\s+Ülke/],['İstanbul',/İstanbul\s+Türkiye/],['Paris',/Paris\s+Fransa/],['Sultanahmet Mahallesi',/Mahalle · Fatih/],['Sultan Ahmet',/Sultan Ahmet Camii\s+Fatih/],['Blue Mosque',/Sultan Ahmet Camii\s+Fatih/],['Trabzon Ayasofya',/Ayasofya Camii ve Müzesi\s+Ortahisar/],['Hagia Sophia',/Ayasofya\s+Fatih/],['Ayasofya',/Ayasofya\s+Fatih/]]){
    await input.fill(q);
    assert.match(await rows.first().innerText(),re,q+' '+await rows.first().innerText());
   }
   assert.match(await rows.nth(1).innerText(),/Trabzon/);
   assert.match(await rows.nth(2).innerText(),/İznik/);
   for(const width of [320,390,820,1180]){
    await p.setViewportSize({width,height:width<400?720:900});
    await input.fill(width===320?'Sultanahmet':width===820?'Ayasofya':'Sarıyer');
    await p.waitForTimeout(250);
    assert.deepEqual(await p.evaluate(inspect),[]);
    if(process.env.SCREEN)await p.screenshot({path:'../v130/'+driver.name()+width+'.png'})
   }
   assert.equal(await p.locator('#results [data-a^="remote:"]').count(),2);
   await p.locator('#results [data-a="page6:c:2"]').click();
   assert(await p.locator('#results [data-a^="remote:"]').count()>2);
   await input.press('Enter');
   assert(await p.evaluate(()=>selectedPlace().city&&selectedPlace().n==='Sarıyer'&&Math.abs(selectedPlace().lat-41.16858)<.0001&&manualZoom===.13));
   await input.fill('Sultanahmet');
   assert.match(await rows.nth(1).innerText(),/Mahalle · Fatih/);
   await rows.first().click();
   assert.equal(await p.evaluate(()=>selectedPlace().id),18055570);
   assert.deepEqual(errors,[]);
   console.log(driver.name(),'OK')
  }finally{await b.close()}
 }
})().catch(e=>{console.error(e);process.exitCode=1});
