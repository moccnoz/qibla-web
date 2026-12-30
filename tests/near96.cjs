const assert=require('node:assert/strict'),{chromium}=require('playwright'),{setup}=require('./mobile96.cjs');
const R=require('../public/atlas/routes67.js');
const origin={lat:0,lng:0},point=(id,x,tags={})=>({type:'way',id,lat:0,lng:x/10000,tags});
const a=point(1,70),m=(a,b)=>({m:Math.abs(a.lng-b.lng)*10000});
const hits=R.rank(origin,[point(4,160),a,point(3,100),point(5,110),point(2,30),point(1,70,{access:'private'}),point(7,190,{building:'construction'})],200,m);
assert.deepEqual(hits.map(x=>x.p.id),[2,3,5,4]);
(async()=>{
 const browser=await chromium.launch();
 try{
 const p=await setup(browser),ev=s=>p.evaluate(s),errors=[];
 p.on('pageerror',e=>errors.push(e.message));
 await p.context().grantPermissions(['geolocation'],{origin:'https://qible.app'});
 await p.context().setGeolocation({latitude:41.0086,longitude:28.9802,accuracy:12});
 await p.goto('https://qible.app/tr/');await p.waitForTimeout(850);
 await ev('Tools87.open()');
 await p.locator('#dialog [data-a="feature:nearest67"]').click();
 await p.waitForSelector('[data-pin97]',{timeout:10000});
 assert.equal(await p.locator('[data-pin97]').count(),10);
 if(process.env.SHOTS96)await p.screenshot({path:process.env.SHOTS96+'nearby.png'});
 assert.equal(await p.locator('[data-stop]').count(),10);
 const values=await p.locator('[data-stop] b').allInnerTexts();
 const metres=values.map(s=>parseFloat(s.replace(',','.'))*(s.includes('km')?1000:1));
 assert.deepEqual(metres,[...metres].sort((a,b)=>a-b));
 await p.locator('[data-stop="2"]').click();
 assert.equal(await p.locator('.target96').innerText(),'3 · '+await p.locator('[data-stop="2"] span').innerText());
 await p.locator('.origin67 .secondary').click();
 await p.waitForFunction(()=>document.querySelector('.origin67 .secondary[aria-pressed=true]')&&document.querySelector('[data-pin97]'));
 await ev('Location76.clear()');
 await ev("Object.defineProperty(navigator.geolocation,'getCurrentPosition',{value:(yes,no)=>no({code:1})})");
 await p.locator('.origin67 .primary').click();
 await p.waitForFunction(()=>document.querySelector('.choices67')?.textContent.includes('Harita merkezini'));
 assert.equal(await p.locator('[data-stop]').count(),0);
 await p.locator('.origin67 .secondary').click();await p.waitForSelector('[data-stop]');
 await p.locator('.show77').click();await p.waitForFunction(()=>!dlg.open&&cardOpen);
 assert.deepEqual(errors,[]);console.log('near96 OK',values);
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
