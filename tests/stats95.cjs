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
page.setDefaultTimeout(4500);
const button=a=>page.locator('[data-a="hub87:'+a+'"]').first(),click=a=>button(a).click();
const shot=async id=>{await wait(250);assert(await ev('dlg.scrollWidth<=dlg.clientWidth+1'));if(process.env.PREVIEW95)await page.screenshot({path:process.env.PREVIEW95+id+'.png'})};
const input=page.locator('.find88 input');
await ev("Tools87.open('countries','TR')");
await shot('overview');await click('pick:-2');
await page.waitForSelector('.globe95 path[data-a]');await shot('map');
await page.locator('.globe95 path[data-a="hub87:set:BR"]').click();
assert((await ev('dlg.innerText')).includes('Brezilya'));
await click('pick:-2');await input.fill('almanya');await input.press('Enter');
assert((await ev('dlg.innerText')).includes('Almanya'));
const csv=async(name,count)=>{
 const promise=page.waitForEvent('download');
 await page.locator('.download95 button').click();
 const file=await promise;
 assert.equal(fs.readFileSync(await file.path(),'utf8').split('\r\n').length,count+1);
 if(process.env.PREVIEW95)await file.saveAs(process.env.PREVIEW95+name+'.csv')
};
await click('fromstats');await click('pick:0');
await page.waitForSelector('.globe95 path[data-a]');
assert.equal(await page.locator('.globe95 [data-a="hub87:set:TR"]').count(),0);
await input.fill('fransa');await input.press('Enter');assert((await ev('dlg.innerText')).includes('Fransa'));
await click('back');await click('rank');await page.mouse.move(1,1);await shot('countries');await csv('countries',195);
const totals=await page.locator('.rankrow95 b').allTextContents();
assert.equal(totals[0],'600.403');assert(totals.includes('90.711'));assert(!totals.includes('87.715'));
await page.locator('.strict95 input').check();assert.equal(await page.locator('.rankrow95').count(),19);
await page.locator('.strict95 input').uncheck();
await input.fill('turkiye');await click('rankrow:TR');await click('back');assert.equal(await input.inputValue(),'turkiye');
await click('cities');await page.waitForSelector('.rankrow95');await shot('cities');await csv('cities',3303);
await input.fill('istanbul');await click('rankrow:745044');
await click('fromstats');await shot('pair');
assert.deepEqual(await page.locator('.row88 strong').allTextContents(),['546','16']);
await click('pick:1');await input.fill('berlin');await input.press('Enter');await click('pick:1');await input.fill('Paris');await input.press('Enter');
assert.equal(await button('pick:1').innerText(),'Paris · FR');
await click('back');await click('provinces');await click('pick:-2');await input.fill('istanbul');await input.press('Enter');
await click('pair95');await page.waitForSelector('.row88');
assert.deepEqual(await page.locator('.row88 strong').allTextContents(),['546','16']);
await ev('Tools87.open()');await click('rank');await click('provinces');
assert.equal(await page.locator('.rankrow95').count(),30);
await csv('provinces',81);await click('more');assert.equal(await page.locator('.rankrow95').count(),60);
await page.setViewportSize({width:1366,height:860});await click('countries');await click('rankrow:TR');await click('pick:-2');
await page.waitForSelector('.globe95 path[data-a]');await page.locator('.zoom95 button').last().click();
assert(await ev("dlg.querySelector('.globe95').scrollWidth>dlg.querySelector('.globe95').clientWidth"));
console.log('stats95',errors,[...missing]);assert.deepEqual(errors,[]);
}finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
