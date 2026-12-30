const {chromium,webkit}=require('playwright'),{setup}=require('./mobile96.cjs'),assert=require('node:assert/strict');
(async()=>{for(const driver of [chromium,webkit]){
 const b=await driver.launch();try{
 const p=await setup(b),errors=[];
 p.on('pageerror',e=>errors.push(e.message));p.setDefaultTimeout(9000);
 if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
 await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
 const open=async()=>{await p.evaluate(()=>Malls30.show());await p.waitForSelector('.toggle138')};
 await open();
 assert.equal(await p.locator('.toggle138').count(),89);
 for(const width of [820,390,320,500,740,1024,1440]){
  await p.setViewportSize({width,height:800});await p.waitForTimeout(240);
  if(process.env.SHOT&&[820,390,320].includes(width))await p.screenshot({path:'../v138/'+driver.name()+width+'.png'});
  const info=await p.evaluate(()=>[dlg.clientWidth,dlg.scrollWidth,Math.max(...Array.from(document.querySelectorAll('#list30 article'),a=>a.offsetHeight)),[...document.querySelectorAll('.action138 button,.floor138')].filter(e=>e.scrollWidth>e.clientWidth+1).length]);
  console.log(driver.name(),width,info);assert(info[0]>=info[1]-1&&info[2]<=54&&!info[3]);
 }
 const first=p.locator('.toggle138').first();await first.click();
 assert(await p.locator('.detail138:visible a').first().isVisible());await first.click();
 await p.fill('.filters30 input','AHL Park');await p.locator('.pins30 button').first().click();
 await p.waitForFunction(()=>!dlg.open&&selectedPlace().type==='node');
 await open();await p.locator('[data-filter31=near]').click();assert.equal(await p.locator('.toggle138').count(),64);
 await p.setViewportSize({width:320,height:700});assert.equal(await p.locator('.distance138:visible').count(),64);
 await p.locator('[data-filter31=room]').click();assert.equal(await p.locator('.toggle138').count(),16);
 await p.locator('[data-filter31=all]').click();await p.locator('.filters30 select').selectOption('TR');
 await p.fill('.filters30 input','212 Outlet');await p.locator('.building31 button').click();
 await p.waitForFunction(()=>!dlg.open&&selectedPlace().type==='point');
 assert.deepEqual(errors,[])
 }finally{await b.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
