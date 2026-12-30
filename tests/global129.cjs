const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict'),fs=require('node:fs');
const extra=require('../public/atlas/rank136.json');
const data=require('../public/atlas/global129.json');
data.old.push(...extra.started);data.total.push(...extra.total);
for(const [metric,rows] of Object.entries(data))for(const r of rows){
 assert.equal(new URL(r.source).protocol,'https:');
 assert(r.name.length===2&&r.location.length===2&&r.note.length===2);
 if(metric!=='undated')assert(r.value>0&&Number.isInteger(r.value))
}
(async()=>{
for(const driver of [chromium,webkit]){
 const b=await driver.launch();
 try{
 const p=await setup(b),errors=[];
 p.on('pageerror',e=>{errors.push(e.message);console.log(e.message)});
 p.setDefaultTimeout(6500);
 await p.goto('https://qible.app/tr/');await p.waitForTimeout(1300);
 const ev=s=>p.evaluate(s),click=key=>p.locator('[data-a="hub87:'+key+'"]').first().click();
 const rows=p.locator('.map136'),input=p.locator('.global129 input[type=search]');
 const screen=async(mode,width,height)=>{
  await p.setViewportSize({width,height});await p.waitForTimeout(250);
  if(process.env.SCREEN)await p.screenshot({path:'../v136/'+driver.name()+mode+width+'.png'});
  const issues=await p.evaluate(inspect);console.log(driver.name(),mode,width,issues);assert.deepEqual(issues,[]);
  assert(await ev('dlg.scrollWidth<=dlg.clientWidth+1'))
 };
 await ev("Tools87.open('countries','TR')");await screen('stats',390,844);
 await click('world:old');await rows.first().waitFor();await screen('old',390,844);
 assert.equal(await rows.count(),Math.min(40,data.old.length-2));assert.deepEqual((await p.locator('.list129 i').allTextContents()).slice(0,3),['1','1','3']);
 await p.check('.trad129 input');await p.waitForSelector('.list129 em');assert.equal(await rows.count(),Math.min(40,data.old.length));
 await input.fill('kerala');await input.fill('hindistan');assert.equal(await rows.count(),1);
 await input.fill('');await click('world:area');await p.waitForSelector('[data-a="hub87:world:site"]');
 assert.match(await rows.first().innerText(),/Harâm/);
 for(const [w,h] of [[320,568],[390,844],[820,1180],[1180,820]])await screen('area',w,h);
 await click('world:site');await input.fill('camlica');assert.equal(await rows.count(),1);
 assert.match(await rows.first().innerText(),/57.500/);
 await p.locator('.list129 summary').first().click();assert.match(await p.innerText('.list129 details[open]'),/350.000/);
 await input.fill('');await click('world:hall');assert.equal(await rows.count(),data.hall.length);
 assert.deepEqual((await p.locator('.list129 i').allTextContents()).slice(0,3),['1','1','3']);
 await p.locator('.list129 summary').first().click();await screen('hall',390,844);
 const [download]=await Promise.all([p.waitForEvent('download'),p.click('.global129 .download95 button')]);
 const lines=fs.readFileSync(await download.path(),'utf8').split('\r\n');assert.equal(lines.length,data.hall.length+1);
 await click('back');await p.waitForSelector('.card88');await click('rank');await click('world:total');await rows.first().waitFor();
 await click('back');await p.waitForSelector('.rankrow95');
 await p.goto('https://qible.app/en/');await p.waitForTimeout(1000);await ev("Tools87.open('countries','FR')");await click('world:old');await rows.first().waitFor();assert.match(await rows.first().innerText(),/Quba/);
 await screen('english',320,568);assert.deepEqual(errors,[])
 }finally{await b.close()}
}
})()
