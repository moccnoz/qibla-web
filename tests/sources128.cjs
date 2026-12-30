const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
const A='../public/atlas/',t=require(A+'tr20/index.json'),keys=new Map(t.r.map((r,j)=>[r[0],j])),photos=require(A+'town125.json'),credits=require(A+'facades102/credits.json').images;
const profiles=Object.assign({},...Array.from({length:32},(_,i)=>require(A+'profiles121/'+i+'.json'))),labels=require(A+'profiles121/labels.json');
let peer=0,wd=0,place=0,photo=0;
for(const [k,[y,x,r]] of Object.entries(profiles)){
 const row=t.r[keys.get(k)];
 if(r.peer128){
  const [name,b,d,m]=r.peer128;peer++;
  assert.equal(labels[k][0],name);assert.equal(labels[k][4],b);assert(m<=6&&d<=16);
  assert.equal(row[4],t.r[keys.get(b)][4]);assert(!(t.r[keys.get(b)][5]&4))
 }
 if(r.place128){assert(r.place128[2]<=450);place++}
 if(r.wd128){
  wd++;const o=r.wd128;assert.match(o.q,/^Q\d+$/);assert(o.d<=65);
  if(o.candidate){assert(o.d<=22);assert.equal(labels[k][5],o.q)}
  if(photos[k]?.q){photo++;assert.equal(photos[k].q,o.q);assert.equal(credits[photos[k].hash].url,photos[k].url)}
 }
}
assert.deepEqual([peer,wd,place,photo],[253,1027,12025,96]);
(async()=>{
 for(const driver of [chromium,webkit]){
 const b=await driver.launch();
 try{
 const p=await setup(b),errors=[];
 p.on('pageerror',e=>{errors.push(e.message);console.log(e.message)});
 p.setDefaultTimeout(10000);
 await p.addInitScript(()=>localStorage.setItem('qible-live67','false'));
 await p.goto('https://qible.app/tr/');await p.waitForTimeout(1150);
 await p.evaluate('Turkey20.start()');await p.evaluate('Enrich121.start()');
 const pick=async key=>{
  await p.evaluate(j=>{if(dlg.open)dlg.close();Turkey20.pick(j);showDetail(1)},keys.get(key));
  await p.waitForTimeout(680)
 };
 await pick('w1190528033');assert.match(await p.innerText('.wd128'),/Akbulak/);
 assert.match(await p.innerText('.rev-head h2'),/≈/);
 await pick('w373829344');assert.match(await p.innerText('.local121'),/Sanayi/);
 assert.equal(await p.evaluate('Locale52.name102(selectedPlace())'),'');
 await pick('e533359');assert.match(await p.innerText('.local121'),/Olası mükerrer/);
 await pick('w322722702');assert.match(await p.innerText('.wd128'),/Mimar Sinan/);
 await p.waitForFunction(()=>document.querySelector('#outside101 img')?.naturalWidth>0);
 for(const [width,height] of [[320,568],[390,844],[820,1180],[1180,820]]){
  await p.setViewportSize({width,height});await p.waitForTimeout(250);
  if(process.env.SCREEN)await p.screenshot({path:'../v128/'+driver.name()+width+'.png'});
  const issues=await p.evaluate(inspect);console.log(driver.name(),width,issues);assert.deepEqual(issues,[])
 }
 const zoom=p.locator('#outside101 button').first();
 await zoom.click();assert.equal(await zoom.getAttribute('aria-expanded'),'true');
 await zoom.click();assert.equal(await zoom.getAttribute('aria-expanded'),'false');
 const [chooser]=await Promise.all([p.waitForEvent('filechooser'),p.click('[data-a=scan128]')]);
 assert.equal(await p.inputValue('.edit120 select'),'Künye');await chooser.setFiles([]);
 await p.click('.edit120 header button');
 await pick('e2222752');await p.waitForFunction(()=>document.querySelector('#outside101 img')?.naturalWidth>0);
 assert.match(await p.innerText('.wd128'),/2020/);assert.deepEqual(errors,[])
 }finally{await b.close()}
 }
})()
