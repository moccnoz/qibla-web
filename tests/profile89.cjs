const {chromium}=require('playwright'),fs=require('fs'),path=require('path');
(async()=>{
const b=await chromium.launch({});
try{
const page=await b.newPage({viewport:{width:390,height:844},locale:'tr-TR'});
const errors=[];page.on('pageerror',e=>errors.push(e.message));await page.addInitScript(()=>localStorage.setItem('qible-live67','false'));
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
const open=()=>page.locator('#card .route67[data-a="tab:1"],#card .pair67 [data-a="tab:1"]').first().click({timeout:3000});
await open();await wait(400);
console.log(await ev('dlg.innerText.slice(0,270)'));
assert(await ev('dlg.open&&dlg.querySelector(".facts").innerText.includes("1550")'));
await ev('dlg.close();moveTo(1)');await wait(450);await open();await wait(400);
assert(await ev('dlg.innerText.includes("Sedefkar")&&dlg.innerText.includes("Minare sayısı")'));
console.log('live disabled', requests.filter(x=>/wikidata|wikipedia|api.openstreetmap/.test(x)),errors);
assert(!requests.some(x=>/wikidata|wikipedia|api.openstreetmap/.test(x)));
await ev('dlg.close();Turkey20.start()');
const idx=require('../public/atlas/tr20/index.json').r;
const national=require('../public/atlas/profiles89.json');
let j=idx.findIndex(r=>national[r[0]]?.f.architect&&national[r[0]].y<40500000);
console.log(j,idx[j]?.slice(0,4),national[idx[j]?.[0]]);
await ev('Turkey20.pick('+j+')');await wait(900);await open();await wait(500);
console.log(await ev('dlg.innerText.slice(0,450)'),errors);
assert((await ev('dlg.innerText')).includes(national[idx[j][0]].f.architect));
await ev('dlg.close();moveTo(0);moveTo(1);moveTo(2);showDetail(1)');await wait(850);
console.log('rapid',await ev('dlg.innerText.slice(0,250)'));
assert(await ev('dlg.innerText.includes("537")&&!dlg.innerText.includes("Sedefkar")'));
const audit=await ev(`(()=>{let fails=[],count=0;for(let p of places.slice(0,4000)){if(!Live67.eligible(p))continue;try{facts(p);count++}catch(e){if(fails.length<3)fails.push([p.n,e.message])}}return {count,fails}})()`);console.log(audit);assert.equal(audit.fails.length,0);assert(audit.count>3000);
const region=await ev(`(()=>{let count=0,secondary=0,failures=[];for(let j=0;j<78354;j+=19){let p=Turkey20.preview(j);if(!Live67.eligible(p))continue;try{facts(p);count++;if(Live67.secondary(p))secondary++}catch(e){if(failures.length<3)failures.push([p.n,e.message])}}return {count,secondary,failures}})()`);console.log(region);assert.equal(region.failures.length,0);assert(region.secondary>10);
assert(await ev(`(()=>{let p=selectedPlace(),s=Selected67.state(p);let backup=s.national;s.national={q:'Q9999999999',f:{architect:'WRONG'}};const ok=Selected67.view(p).wiki.architect!=='WRONG';s.national=backup;return ok&&!valid({aux:false,delta:null})&&valid({aux:false,delta:0})})()`));
for (let [lang,width,height] of [['tr',320,700],['en',1366,850]]){
 await page.setViewportSize({width,height});
 await page.goto('https://qible.app/'+lang+'/',{waitUntil:'domcontentloaded'});await wait(900);await open();await wait(400);
 console.log(lang,await ev('[dlg.innerText.slice(0,120),dlg.scrollWidth,dlg.clientWidth]'));
 assert(await ev('dlg.scrollWidth<=dlg.clientWidth+1&&dlg.innerText.includes("1550")'));
}
console.log({errors,missing:[...missing].slice(0,6)});assert.equal(errors.length,0);
}finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
