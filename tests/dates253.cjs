const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
(async()=>{for(const driver of [chromium,webkit]){
 const b=await driver.launch();
 try{
  const p=await setup(b);
  await p.route('**/ocr126/tesseract.min.js',r=>r.fulfill({contentType:'application/javascript',body:`
   window.Tesseract={createWorker:async()=>{let n=0;return {
    setParameters:async()=>{},terminate(){},
    recognize:async()=>({data:{text:window.singleTest?(n++?'1985':'1500 m²'):(window.longTest?'a'.repeat(900)+'\\n':'')+'Yapım tarihi '+(n++?'1223':'1227'),confidence:90}})
   }}}
  `}));
  await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
  assert.deepEqual(await p.evaluate(()=>Scan126.years('12345 1227 1227 1223 2088')),['1223','1227']);
  const png=await p.evaluate(()=>{UX120.contribute(selectedPlace());const c=document.createElement('canvas');return c.toDataURL().split(',')[1]});
  const field=p.locator('.edit120 textarea');await field.fill('Not');
  await p.setInputFiles('[data-file126]',{name:'test.png',mimeType:'image/png',buffer:Buffer.from(png,'base64')});
  const choices=p.locator('.dates253 button');await choices.first().waitFor({timeout:5000});
  assert.equal(await choices.count(),2);assert.equal(await field.inputValue(),'Not');
  for(const width of [320,390,820]){
   await p.setViewportSize({width,height:740});assert.deepEqual(await p.evaluate(inspect),[])
  }
  await choices.last().click();assert.equal(await field.inputValue(),'Not\nYapım tarihi 1223');
  assert.equal(await choices.count(),0);
  await p.evaluate(()=>window.longTest=true);
  await field.fill('Önceki not');
  await p.setInputFiles('[data-file126]',{name:'long.png',mimeType:'image/png',buffer:Buffer.from(png,'base64')});
  await choices.first().waitFor({timeout:5000});assert.match(await choices.first().innerText(),/Tarih satırlarını/);
  await choices.last().click();assert.equal(await field.inputValue(),'Önceki not\nYapım tarihi 1223');
  await p.evaluate(()=>window.singleTest=true);
  await field.fill('Not');
  await p.setInputFiles('[data-file126]',{name:'one.png',mimeType:'image/png',buffer:Buffer.from(png,'base64')});
  await choices.first().waitFor({timeout:5000});
  assert.equal(await field.inputValue(),'Not');
  assert.equal(await choices.filter({hasText:'Tarih bulunamadı'}).count(),1);
  await choices.filter({hasText:'1985'}).click();assert.equal(await field.inputValue(),'Not\n1985');
  console.log(driver.name(),'OK')
 }finally{await b.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
