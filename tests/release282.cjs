const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
const a='../public/atlas/',t=require(a+'tr20/index.json'),ids=new Map(t.r.map((r,i)=>[r[0],i]));
const changes=Object.entries(require(a+'updates142.json')).filter(([,v])=>v.office278||v.reverse278).map(([k,v])=>[ids.get(k),v]);
assert.equal(changes.length,10);
(async()=>{for(const driver of [chromium,webkit]){
 const b=await driver.launch();
 try{
 const p=await setup(b),errors=[];p.on('pageerror',e=>errors.push(e.message));
 if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
 await p.addInitScript(()=>localStorage.setItem('qible-live67','false'));
 await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
 await p.evaluate(async()=>{await Turkey20.start();await Enrich121.start();await UX120.load()});
 assert.deepEqual(await p.evaluate(changes=>changes.filter(([j,v])=>{
  const place=Turkey20.preview(j);
  return Locale52.name102(place)!=='≈ '+v.hint||!Plus200.detail(place).includes(v.office278?'.diyanet.gov.tr/':'openstreetmap.org/way/'+v.peer.slice(1))
 }),changes),[]);
 const input=p.locator('#query'),clear=p.locator('#clear280');
 for(const width of [320,390,820,1280]){
  await p.setViewportSize({width,height:760});await input.fill('Sarıyer');
  await clear.waitFor({state:'visible',timeout:5000});
  await clear.click();assert.equal(await input.inputValue(),'');
  assert(await input.evaluate(e=>document.activeElement===e));
  assert(await clear.isHidden());await input.fill('Sultanahmet');await p.waitForTimeout(350);
  assert((await p.locator('#results').innerText()).toLowerCase().includes('sultan'));
  assert.deepEqual(await p.evaluate(inspect),[]);await input.press('Escape')
 }
 await p.goto('https://qible.app/en/check-mosque-qibla/');
 assert.equal(await p.locator('.card').count(),3);
 await p.locator('header a[lang=tr]').click();await p.waitForSelector('a[lang=en]');
 assert.deepEqual(errors,[]);console.log(driver.name(),'OK')
 }finally{await b.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
