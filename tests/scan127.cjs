const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
const t=require('../public/atlas/tr20/index.json');
(async()=>{
 for(const driver of (process.env.WK?[webkit]:[chromium,webkit])){
 const b=await driver.launch();
 try{
 const p=await setup(b),errors=[],requests=[];
 p.on('console',m=>{if(m.text().includes('scan126'))console.log(m.text())});p.on('pageerror',e=>{errors.push(e.message);console.log(e.message)});
 p.on('request',r=>{if(r.url().includes('ocr126')||r.method()==='POST')requests.push(r.method()+' '+r.url())});
 await p.addInitScript(()=>localStorage.setItem('qible-live67','false'));
 await p.goto('https://qible.app/tr/');await p.waitForTimeout(1100);
 await p.evaluate('Turkey20.start()');await p.evaluate('Enrich121.start()');
 const pick=async key=>{
  const j=t.r.findIndex(r=>r[0]===key);assert(j>=0);
  await p.evaluate(j=>{if(dlg.open)dlg.close();Turkey20.pick(j);showDetail(1)},j);
  await p.waitForTimeout(650)
 };
 await pick('w1108110168');assert.match(await p.innerText('.local121'),/Bursa BŞB/);assert.match(await p.innerText('.rev-head h2'),/Bayındır/);
 await pick('w322722702');assert.match(await p.innerText('.local121'),/1565/);
 await pick('w1564691715');await p.waitForFunction(()=>document.querySelector('#outside101 img')?.naturalWidth>0,null,{timeout:4500});
 await p.locator('[data-a=correct120]').click();
 assert(!requests.some(v=>v.includes('ocr126')));
 for(const [width,height] of [[320,568],[390,844],[820,1180],[1180,820]]){
  await p.setViewportSize({width,height});await p.waitForTimeout(180);
  if(process.env.SCREEN)await p.screenshot({path:'../v127/'+driver.name()+width+'.png'});
  assert.deepEqual(await p.evaluate(inspect),[])
 }
 const png=await p.evaluate(()=>{
  const c=document.createElement('canvas');c.width=1000;c.height=310;
  const ctx=c.getContext('2d');ctx.fillStyle='white';ctx.fillRect(0,0,1000,310);ctx.fillStyle='black';ctx.font='bold 68px Arial';
  ctx.fillText('MERKEZ CAMİİ',100,120);ctx.fillText('YAPIM YILI 1985',100,225);return c.toDataURL().split(',')[1]
 });
 await p.setInputFiles('[data-file126]',{name:'kitabe.png',mimeType:'image/png',buffer:Buffer.from(png,'base64')});
 await p.waitForFunction(()=>!document.querySelector('[data-file126]').disabled,null,{timeout:45000});
 console.log(driver.name(),requests,await p.innerText('[data-scan126]'),await p.inputValue('.edit120 textarea'));
 assert.match(await p.inputValue('.edit120 textarea'),/1985/);
 assert(!requests.some(v=>v.startsWith('POST')));
 await p.fill('.edit120 input[name=ref]','https://example.org/source');
 await p.click('.edit120 button.primary');
 assert.match(await p.innerText('.review127 pre'),/1985/);
 const [download]=await Promise.all([p.waitForEvent('download',{timeout:8000}),p.click('.review127 [download]')]);
 const record=JSON.parse(require('fs').readFileSync(await download.path(),'utf8'));
 assert.equal(record.category,'Künye');assert.match(record.record,/1564691715/);
 await p.fill('.edit120 textarea','Düzeltme');assert(await p.isHidden('.review127'));
 await p.click('.edit120 header button');assert.deepEqual(errors,[])
 }finally{await b.close()}
 }
})()
