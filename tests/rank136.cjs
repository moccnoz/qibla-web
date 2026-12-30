const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
const data=require('../public/atlas/rank136.json');
assert.equal(new Set(data.foot.map(r=>r[2][1])).size,81);
assert.equal(Object.keys(data.locations).length,36);
for(const [cc,pr,lat,lng,k] of [...Object.values(data.locations),...data.started.map(r=>r.geo),...data.foot.map(r=>r[2])]){
 assert(cc&&Math.abs(lat)<90&&Math.abs(lng)<=180&&/^[wnrpe]\d+$/.test(k));
 if(cc==='TR')assert(pr);
}
(async()=>{for(const d of [chromium,webkit]){
 const b=await d.launch();try{
 const p=await setup(b),err=[];
 p.on('pageerror',e=>{err.push(e.message);console.log(e.message)});
 p.setDefaultTimeout(7000);
 if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
 await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
 const click=m=>p.locator('[data-a="hub87:world:'+m+'"]').first().click();
 const choose=async(i,x)=>{await p.locator('.filters136 select').nth(i).selectOption(x);await p.waitForTimeout(110)};
 const screen=async n=>{
  if(process.env.SCREEN)await p.screenshot({path:'../v136/'+d.name()+n+'.png'});
  assert.deepEqual(await p.evaluate(inspect),[]);
  assert(await p.evaluate(()=>dlg.scrollWidth<=dlg.clientWidth+1))
 };
 const open=async()=>{await p.evaluate(()=>Tools87.open('countries','TR'));await click('total');await p.waitForSelector('.map136')};
 const row=p.locator('.map136');
 await open();await screen('world');
 assert.match(await row.first().innerText(),/Harâm/);
 await row.first().click();await p.waitForFunction(()=>!dlg.open&&Math.abs(selectedPlace().lat-21.4225)<.001);
 assert.match(await p.locator('#card').innerText(),/tanımsız/);
 await screen('mecca');
 await open();await choose(0,'TR');assert.equal(await row.count(),6);
 await screen('tr');await choose(1,'İstanbul');assert.equal(await row.count(),2);
 await click('old');await p.waitForSelector('.map136');await screen('oldtr');
 await p.locator(".more136").click();
 assert.equal(await row.count(),data.started.filter(r=>r.geo[1]==='İstanbul').length);
 await click('area');await click('foot');await p.waitForSelector('.map136');await screen('foot');
 const [file]=await Promise.all([p.waitForEvent('download'),p.locator('.global129 .download95 button').click()]);
 const csv=require('node:fs').readFileSync(await file.path(),'utf8').split('\r\n');
 assert.equal(csv.length,21);assert(csv.slice(1).every(s=>s.includes('İstanbul')));
 await choose(1,'Ankara');await p.setViewportSize({width:320,height:568});await screen('ank');
 assert.equal(await row.first().locator('i').innerText(),'1');
 await choose(1,'İstanbul');await click('total');await p.waitForSelector('.map136');
 await row.first().click();await p.waitForFunction(()=>!dlg.open&&selectedPlace().id===7534888);
 await open();await choose(0,'TR');await choose(1,'Ankara');
 assert.equal(await p.locator('[data-a="hub87:world:foot"]').getAttribute('aria-pressed'),'true');
 await click('old');await choose(1,'Artvin');await p.waitForSelector('.list129 p');
 assert.equal(await row.count(),0);assert(await p.locator('.download95 button').isDisabled());
 await click('area');await p.waitForSelector('.map136');await choose(0,'SA');await choose(1,'Medine');await click('old');
 await p.waitForSelector('.map136');assert.equal(await row.count(),3);
 await choose(0,'');assert.equal(await p.locator('.filters136 select').nth(1).inputValue(),'');
 await choose(1,'Hatay');await row.first().click();await p.waitForFunction(()=>!dlg.open&&selectedPlace().id===102165117);
 assert.deepEqual(err,[]);console.log(d.name(),'OK')
 }finally{await b.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
