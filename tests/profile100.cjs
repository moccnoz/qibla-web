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
await ev('moveTo(6);showDetail(1)');
await page.waitForSelector('.frame100 line',{state:'attached',timeout:12000});
await wait(800);
for(const width of [320,390]){
 await page.setViewportSize({width,height:844});await wait(400);
 assert(await ev("dlg.scrollWidth<=dlg.clientWidth+1&&dlg.querySelector('.readings100').innerText.includes('13,3°')"));
 assert(await ev("dlg.querySelector('.frame100 img').naturalWidth>0&&dlg.querySelectorAll('.frame100 line').length===Selected67.state(selectedPlace()).analysis.rows.length"));
 if(process.env.SHOT100)await page.screenshot({path:process.env.SHOT100+width+'.png'})
}
await page.locator('.buttons100 [data-a="preview67"]').click({timeout:3000});
assert(await ev("labNode.open&&work.p===places[6]&&!!work.pred10"));
assert.deepEqual(errors,[]);console.log('profile100 OK')
}finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
