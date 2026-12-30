const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
const A='../public/atlas/',inventory=require(A+'tr20/index.json').r;
const keys=new Map(inventory.map((r,j)=>[r[0],j])),labels=require(A+'profiles121/labels.json');
const items=Object.assign({},...Array.from({length:32},(_,i)=>require(A+'profiles121/'+i+'.json')));
(async()=>{
 for(const driver of [chromium,webkit]){
 const b=await driver.launch();
 try{
 const p=await setup(b),errors=[];
 p.on('pageerror',e=>{errors.push(e.message);console.log(e.message)});
 p.setDefaultTimeout(12000);
 await p.addInitScript(()=>localStorage.setItem('qible-live67','false'));
 await p.goto('https://qible.app/tr/');await p.waitForTimeout(1100);
 await p.evaluate('Turkey20.start()');await p.evaluate('Enrich121.start()');
 const pick=async key=>{
  await p.evaluate(j=>{if(dlg.open)dlg.close();Turkey20.pick(j);showDetail(1)},keys.get(key));
  await p.waitForTimeout(620)
 };
 await pick('w1219444875');
 assert.match(await p.innerText('.rev-head h2'),/≈ Tavullar/);
 assert.match(await p.innerText('.local121'),/Elmalı Müftülüğü/);
 assert.match(await p.innerText('.local121'),/120 m/);
 assert(await p.evaluate("Turkey20.search('tavullar',[]).length>0"));
 await pick('w488723854');
 assert.match(await p.innerText('.local121'),/1978/);
 assert.doesNotMatch(await p.innerText('.local121'),/Tavullar/);
 for(const [width,height] of [[320,568],[390,844],[820,1180],[1180,820]]){
  await p.setViewportSize({width,height});await p.waitForTimeout(350);
  await p.locator('.local121').scrollIntoViewIfNeeded();
  assert.deepEqual(await p.evaluate(inspect),[]);
  assert(await p.locator('.local121 a').evaluateAll(all=>all.length>0&&all.every(a=>a.getBoundingClientRect().height>=44)));
  if(process.env.SCREEN)await p.screenshot({path:'../v122/'+driver.name()+width+'.png'})
 }
 for(const key of ['w155248585','w333114634','w401967283','w376957664','w499172486','r7321116']){
  await pick(key);
  const hash=require(A+'photos101.json')[key].hash;
  // Existing curated covers take precedence over national index fallbacks.
  const cover={w499172486:'dc96d22d88216af2ea3bf9020a099d0b32a31acf',r7321116:'a23b1385530f8b5442c52b8a3c973b0e890c25b7'}[key]||hash;
  await p.waitForFunction(h=>[...document.querySelectorAll('#outside101 img')].some(i=>i.src.includes(h)&&i.naturalWidth>0),cover);
  assert.equal(await p.evaluate(()=>Selected67.state(selectedPlace()).image101?.hash),hash);
  console.log(driver.name(),key,'OK');
 }
 assert.deepEqual(errors,[])
 }finally{await b.close()}
 }
})()
