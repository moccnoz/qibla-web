const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
const a='../public/atlas/',t=require(a+'tr20/index.json'),ids=new Map(t.r.map((r,i)=>[r[0],i]));
const changes=Object.entries(require(a+'updates142.json')).filter(([,v])=>v.office283).map(([k,v])=>[ids.get(k),v]);
assert.equal(changes.length,12);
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
  return Locale52.name102(place)!=='≈ '+v.hint||!Plus200.detail(place).includes(v.office283.split('?')[0])
 }),changes),[]);
 for(const [j,v] of changes){
  assert.match(v.office283,/^https:\/\/[a-z]+\.diyanet\.gov\.tr\//);
  await p.setViewportSize({width:320,height:700});
  await p.evaluate(j=>{if(dlg.open)dlg.close();Turkey20.pick(j);showDetail(0)},j);
  const link=p.locator('dialog[open] a[href*=".diyanet.gov.tr/"]').filter({hasText:'İlçe müftülüğü'});
  assert.equal(await link.first().getAttribute('href',{timeout:4000}),v.office283);
  assert.deepEqual(await p.evaluate(inspect),[]);
 }
 assert.deepEqual(errors,[]);console.log(driver.name(),'OK')
 }finally{await b.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
