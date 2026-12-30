const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict'),fs=require('node:fs');
(async()=>{for(const driver of [chromium,webkit]){
 const b=await driver.launch();try{
 const p=await setup(b),errors=[];
 p.on('pageerror',e=>{console.log(e.message);errors.push(e.message)});
 if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
 p.setDefaultTimeout(9500);
 await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
 const ev=s=>p.evaluate(s),click=k=>p.locator('[data-a="hub87:'+k+'"]').first().click();
 const audit=await ev(`(()=>{
 const atlas=Totals19.entries('atlas'),prov=Totals19.entries('provinces');
 const byKey=Object.fromEntries(['total','m','r'].map(k=>[k,['atlas','provinces'].map(mode=>new Map(Totals19.entries(mode,k==='total'?'both':k).map(o=>[o.id,o])))]));
 const issues=[],sum=k=>prov.reduce((n,a)=>n+a[k],0);
 for(const o of [...atlas,...prov]){
  for(const k of ['total','m','r']){
   const a=Tools87.record(o,k),u=byKey[k][o.world?0:1].get(o.id);
   if(a[k]!=null&&(a[k]!==u[k]||a.held||a[k]<0))issues.push([o.id,k,a[k],u[k]]);
   if(a[k]!=null&&!a.local&&a.pop&&Math.abs(Tools87.measure(o,k,'rate')-a[k]*1e5/a.pop)>1e-7)issues.push([o.id,k,'rate']);
  }
 }
 return [atlas.length,new Set(atlas.map(a=>a.id)).size,prov.length,sum('m'),sum('total'),sum('mapped'),sum('rawMap'),sum('pop'),issues]
 })()`);
 console.log(driver.name(),audit);assert.deepEqual(audit,[229,229,81,90711,90711,78294,78354,86092168,[]]);
 await ev("Tools87.open('countries','TR')");
 const check=async(n,w)=>{
  await p.setViewportSize({width:w,height:790});await p.waitForTimeout(270);
  if(process.env.SCREEN)await p.screenshot({path:'../v137/'+driver.name()+n+'.png'});
  assert.deepEqual(await p.evaluate(inspect),[]);assert(await ev('dlg.scrollWidth<=dlg.clientWidth+1'))
 };
 await check('country',390);
 assert.equal(await p.locator('.card88 strong').first().innerText(),'90.711');
 await p.locator('.split137 summary').click();
 for(const n of ['87.715','3.016','90.731','78.354','78.294'])assert((await p.innerText('.split137')).includes(n));
 await check('map',320);
 await click('fromstats');assert((await p.innerText('.results88')).includes('90.711'));
 await click('kind:r');assert((await p.innerText('.results88')).includes('3.016'));
 await click('back');await click('rank');
 await p.locator('.find88 input').fill('turkiye');
 await click('rankrow:TR');assert((await p.innerText('.card88')).includes('90.711'));
 await ev("Tools87.open('provinces','İstanbul')");await check('istanbul',390);
 assert((await p.innerText('.card88')).includes('3.645'));
 await click('rank');const [file]=await Promise.all([p.waitForEvent('download'),p.locator('.download95 button').click()]);
 const csv=fs.readFileSync(await file.path(),'utf8').trim().split('\r\n');
 assert.equal(csv.length,82);assert.equal(csv.slice(1).reduce((s,l)=>s+Number(l.split(',')[3].replaceAll('"','')),0),90711);
 await ev("compare6(true,true,'İstanbul')");await check('advanced',390);
 assert((await p.innerText('.totals19')).includes('90.711'));
 await p.locator('[data-a="counts19:pop"]').click();
 assert((await p.innerText('.summary19')).includes('86.092.168'));
 await p.locator('[data-a="counts19:count"]').click();await p.locator('[data-a="counts19:r"]').click();
 assert((await p.innerText('.summary19')).includes('3.016'));
 await p.locator('[data-a="counts19:mapped"]').click();
 assert((await p.innerText('.summary19')).includes('78.294'));
 await p.locator('[data-a="counts19:atlas"]').click();
 assert((await p.innerText('.totals19')).includes('90.711'));
 assert.deepEqual(errors,[]);console.log(driver.name(),'OK')
 }finally{await b.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
