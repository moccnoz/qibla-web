const assert=require('node:assert/strict'),{chromium}=require('playwright'),{setup}=require('./mobile96.cjs');
(async()=>{
 const b=await chromium.launch();
 try{
  const p=await setup(b);p.setDefaultTimeout(5000);
  p.on('pageerror',e=>console.error(e.message));
  await p.goto('https://qible.app/tr/');
  await p.waitForTimeout(1000);
  for(const width of [320,390,430]){
   await p.setViewportSize({width,height:760});
   await p.locator('#query').fill('şehzade');
   await p.setViewportSize({width,height:350});
   await p.waitForTimeout(550);
   const r=await p.locator('#results').boundingBox();
   assert(r.y+r.height<=350&&r.width>=width-50);
   assert(!await p.locator('#card').isVisible());
   await p.locator('#end98').click();
   assert(await p.locator('#results').isHidden())
  }
  console.log('search98 OK')
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
