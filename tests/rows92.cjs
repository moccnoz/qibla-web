const {chromium}=require('playwright'),fs=require('fs'),path=require('path');
(async()=>{
const b=await chromium.launch({});
try{
const page=await b.newPage({viewport:{width:390,height:844},locale:'tr-TR'});
const errors=[];page.on('pageerror',e=>errors.push(e.message));await page.addInitScript(()=>localStorage.setItem('qible-live67','true'));
let missing=new Set,requests=[];
await page.route('**/*',route=>{
 let u=new URL(route.request().url()),f=path.resolve('public','.'+u.pathname+(u.pathname.endsWith('/')?'index.html':''));
 if(u.host==='qible.app'&&fs.existsSync(f))return route.fulfill({path:f});
 if(u.host==='qible.app')missing.add(u.pathname);else requests.push(u.host);
 return route.abort()
});
await page.goto('https://qible.app/tr/',{waitUntil:'domcontentloaded'});
const wait=ms=>page.waitForTimeout(ms),ev=s=>page.evaluate(s);
await wait(1150);
const assert=require('node:assert/strict');
const examples=fs.readdirSync('public/atlas/photos').filter(n=>/^(floor|in\d|v10-)/.test(n));
const results=await page.evaluate(async names=>{
 const manifest=await (await fetch('samples10.json')).json();
 const result=[],worker=new Worker('worker14.js?v=84');
 for(const name of names){
  const image=new Image();image.src='photos/'+name;await image.decode();
  const w=image.naturalWidth,h=image.naturalHeight,scale=Math.min(1,480/Math.max(w,h));
  const c=document.createElement('canvas'),width=c.width=Math.round(w*scale),height=c.height=Math.round(h*scale);
  const ctx=c.getContext('2d');ctx.drawImage(image,0,0,width,height);
  const pixels=ctx.getImageData(0,0,width,height).data;
  const pred=await new Promise((resolve,reject)=>{
   worker.onmessage=e=>resolve(e.data);worker.onerror=reject;worker.postMessage({pixels,width,height},[pixels.buffer])
  });
  const o=[...Object.values(sourcesByIndex).flat(),...places.slice(0,3).flatMap(p=>p.interior||[])].find(o=>o.img===image.getAttribute('src'))||manifest.find(x=>'v10-'+x.id+'.jpg'===name)||{};
  const a=Selected67.calculate(places[6],o,Live67.screen(o,pred),w,h);
  result.push([name,pred.rows?.length,a.rows.length,a.reason,a.fit?.delta,a.slope]);
 }
 worker.terminate();return result
},examples);
console.log(JSON.stringify(results));assert.equal(results.find(r=>r[0]==='v10-p7.jpg')[3],'relative');assert(results.length>=10);assert(results.filter(r=>r[2]>=2).length>=7);
assert.equal(results.find(r=>r[0]==='in0-1.webp')[3],'crop');
await ev("moveTo(0);showDetail(0)");
await page.waitForFunction(()=>Selected67.state(selectedPlace())?.samples?.length>=2,null,{timeout:12000});
console.log('camera94',await ev("Selected67.state(selectedPlace()).samples.map(a=>[a.o.img,a.o.date,a.reason,a.o.focusHint94])"));
await ev("dlg.querySelector('#auto92').scrollIntoView({block:'end'})");await wait(400);
if(process.env.PREVIEW92)await page.screenshot({path:process.env.PREVIEW92+'camera.png'});
assert(await ev("dlg.querySelector('#auto92').innerText.includes('44,2 mm')&&resultFor(selectedPlace()).axis===null"));
for(const [img,date] of [['photos/in0-1.webp','2007-09-19'],['photos/in0-0.webp','2011-09-15']]){
 const i=await page.evaluate(img=>Selected67.state(selectedPlace()).samples.findIndex(a=>a.o.img===img),img);
 assert(i>=0);
 await page.locator('#auto92 .inspect93').nth(i).click({timeout:3000});
 await page.waitForFunction(()=>work.w>0&&work.h>0,null,{timeout:3000});
 assert.equal(await ev('work.date'),date);
 assert.equal(await page.locator('#focal').inputValue(),'');
 assert(await page.locator('#saveLab').isDisabled());
 await ev('closeLab();showDetail(0)');await wait(350)
}
await ev("dlg.close();moveTo(6);showDetail(0)");await page.waitForFunction(()=>Selected67.state(selectedPlace())?.samples?.some(a=>a.o.img==='photos/floor6-0.webp'),null,{timeout:10000});
await wait(800);
const scan=await ev("Selected67.state(selectedPlace()).analysis");
assert(scan.archived&&scan.fit&&scan.rows.length>=2&&!('axis' in scan.fit));
assert(await ev("!archiveFor(selectedPlace()).length&&resultFor(selectedPlace()).axis===null"));
console.log(await ev('[dlg.innerText,Selected67.state(selectedPlace())?.samples.map(a=>[a.o.img,a.rows.length,a.reason])]'));
const shot=async name=>{if(process.env.PREVIEW92)await page.screenshot({path:process.env.PREVIEW92+name+'.png'})};
await ev('dlg.querySelector(".directions92").scrollIntoView({block:"center"})');await ev("dlg.querySelector('#auto92').scrollIntoView({block:'end'})");await wait(350);await shot('analysis');
assert(await ev("dlg.querySelector('.turn93').innerText.includes('saat yönünde')&&dlg.querySelectorAll('.frames93 li').length===2&&dlg.scrollWidth<=dlg.clientWidth+1"));
await page.locator('#auto92 [data-a="preview67:1"]').click({timeout:3000});await wait(500);
assert(await ev("work.photos[work.index].img==='photos/floor6-4.webp'"));
await ev('closeLab();showDetail(0)');await wait(400);
await page.locator('#auto92 [data-a=preview67]').click({timeout:2000});await wait(1200);
console.log(await ev('labNode.innerText.slice(0,920)'));await shot('lab');
assert(await ev("!document.querySelector('#bearing').value&&document.querySelector('#saveLab').disabled&&work.show10&&!work.lines.length&&work.pred10&&resultFor(work.p).axis===null"));
await page.locator('[data-a="v10:apply"]').click({timeout:2500});
assert(await ev("!work.result&&Math.abs(Optics.solve({...work,ref:0,err:.1}).delta-Selected67.state(work.p).analysis.fit.delta)<.01&&work.autoWall10===work.lines[2]"));
await page.locator('[data-key="confirmed"]').check();
assert(await page.locator('#saveLab').isDisabled());
await page.locator('[data-a="lab-mode:1"]').click();
await page.locator('#direct').fill('241.6');
await page.locator('#bound').fill('2');
await page.locator('[data-key="date"]').fill('2025-08-01');
await page.locator('[data-key="row"]').check();
await page.locator('[data-key="confirmed"]').check();
await page.locator('#saveLab').click({timeout:2500});
assert(await ev("Math.abs(resultFor(work.p).axis-151.6)<.01&&Math.abs(work.p.axis-138.2)<.2"));
await ev("closeLab()");await wait(350);await ev("showDetail(0);dlg.querySelector('.directions92').scrollIntoView({block:'center'})");
console.log('field test',await ev("dlg.querySelector('.directions92').innerText"));
assert(await ev("dlg.querySelector('.directions92').innerText.includes('151,6°')"));
await shot('field');
await page.setViewportSize({width:1366,height:860});
await wait(300);
assert(await ev("dlg.scrollWidth<=dlg.clientWidth+1"));
console.log(errors, [...missing].slice(0,8));
assert.equal(errors.length,0);
}finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
