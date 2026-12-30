const assert=require('node:assert/strict'),{chromium}=require('playwright'),{setup}=require('./mobile96.cjs');
(async()=>{
 const b=await chromium.launch();
 try{
  const p=await setup(b);p.setDefaultTimeout(8000);
  p.on('pageerror',e=>console.error(e.message));
  await p.goto('https://qible.app/tr/');await p.waitForTimeout(1100);
  await p.evaluate('Turkey20.open(null)');
  await p.locator('#flag20').selectOption('near99');
  await p.locator('#items20 [data-op="info"]').first().click();
  await p.locator('.vote20 [data-v="different"]').first().click();
  assert.equal(await p.locator('.vote20 [data-v="different"]').first().getAttribute('aria-pressed'),'true');
  console.log('inventory99 OK')
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
