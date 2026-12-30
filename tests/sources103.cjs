const assert=require('node:assert/strict'),{chromium}=require('playwright'),{setup}=require('./mobile96.cjs');
(async()=>{
 const b=await chromium.launch();
 try{
  const p=await setup(b);p.setDefaultTimeout(9500);
  await p.addInitScript(()=>localStorage.setItem('qible-live67','false'));
  await p.goto('https://qible.app/tr/');await p.waitForTimeout(1200);
  await p.evaluate('Turkey20.start()');
  const names=await p.evaluate(`['w496659626','e2795429','e974969'].map(k=>{
   const o=Turkey20.preview(Turkey20.number({type:k[0]==='w'?'way':'eren',id:+k.slice(1)}));
   return [Locale52.label(o),Turkey20.suggestion103(o)]
  })`);
  console.log(names);
  assert(names.every(([name,h])=>h&&name==='≈ '+h));
  for(const [key,term] of [['r1653339','32 m'],['w26434413','55 × 69 m'],['w874965679','1413'],['w928922066','1392'],['w155197582','Tuğla']]){
   await p.evaluate(`if(dlg.open)dlg.close();Turkey20.pick(Turkey20.number({type:'${key[0]==='w'?'way':'relation'}',id:${key.slice(1)}}));showDetail(1)`);
   await p.waitForSelector('.refs91 a[href*="ktb.gov.tr"]');
   assert((await p.locator('.facts').innerText()).includes(term),key)
  }
  console.log('sources103 OK')
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
