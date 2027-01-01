const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
const A='../public/atlas/',inventory=require(A+'tr20/index.json').r;
const keys=new Map(inventory.map((r,j)=>[r[0],j])),labels=require(A+'profiles121/labels.json');
const items=Object.assign({},...Array.from({length:32},(_,i)=>require(A+'profiles121/'+i+'.json')));
const inside=require(A+'interior121.json'),credits=require(A+'facades102/credits.json').images;
for(const [k,r] of Object.entries(items)){
 assert.deepEqual(inventory[keys.get(k)].slice(2,4),r.slice(0,2));assert(!(inventory[keys.get(k)][5]&4));
 if(r[2].g)assert(r[2].g[2]<=400&&(!labels[k][0]||r[2].office?.[3]===1||r[2].city123?.[4]===1||r[2].peer128||r[2].wd128?.candidate));
 if(r[2].s)assert(r[2].s[3]<=25)
}
for(const [k,r] of Object.entries(inside)){
 assert.equal(r.q,require(A+'profiles91.json')[k].q);assert.equal(credits[r.hash].url,r.url)
}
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
 const key='w1115224202';await pick(key);
 assert.match(await p.innerText('.rev-head h2'),/≈ .*Sultan/);
 await p.waitForSelector('.local121');
 assert.match(await p.innerText('.local121'),/Sakarya BŞB/);
 assert(await p.evaluate("Turkey20.search('dernekkiri',[]).length>0"));
 await pick('w500637879');assert.match(await p.innerText('.local121'),/GeoNames/);
 assert.equal(await p.evaluate('Locale52.name102(selectedPlace())'),'');
 await pick('e3131165');assert.match(await p.innerText('.local121'),/Sağkaya/);
 await pick('w683842187');
 await p.waitForFunction(()=>document.querySelector('.factsBody121')?.innerText.includes('1999'));
 await pick('w1375779022');await p.waitForSelector('#outside101 img');
 assert.match(await p.innerText('#outside101'),/İç mekân/);
 await pick('w305128418');
 await p.waitForFunction(()=>document.querySelectorAll('#outside101 img').length===2);
 await p.waitForFunction(()=>[...document.querySelectorAll('#outside101 img')].every(i=>i.naturalWidth>0));
 for(const [width,height] of [[320,568],[390,844],[820,1180],[1180,820]]){
  await p.setViewportSize({width,height});await p.waitForTimeout(330);
  const issues=await p.evaluate(inspect);console.log(driver.name(),width,issues);assert.deepEqual(issues,[]);
  if(process.env.SCREEN)await p.screenshot({path:'../v121/'+driver.name()+width+'.png'})
 }
 await p.locator('.inside121 button').tap();assert.equal(await p.locator('.inside121 button').getAttribute('aria-expanded'),'true');
 await pick(key);assert.equal(await p.locator('.inside121').count(),0);
 await p.setViewportSize({width:320,height:568});
 await pick('w774665932');assert.deepEqual(await p.evaluate(inspect),[]);
 if(process.env.SCREEN)await p.screenshot({path:'../v121/'+driver.name()+'-long.png'});
 await pick('w1115224202');assert.deepEqual(await p.evaluate(inspect),[]);
 if(process.env.SCREEN)await p.screenshot({path:'../v121/'+driver.name()+'-name.png'});
 const result=await p.evaluate(async()=>{
  let missing=0,names=0,context=0;
  for(let j=0;j<78354;j++){
   const p=Turkey20.preview(j),n=Locale52.name102(p);
   if(!n){missing++;if(Enrich121.context(p))context++}
   if(n.startsWith('≈ ')&&Enrich121.candidate(p))names++
  }
  return {missing,names,context}
 });
 console.log(result);assert.equal(result.names,770);assert.equal(result.context,11555);assert.equal(result.missing,17883);
 assert.deepEqual(errors,[])
 }finally{await b.close()}
 }
})()
