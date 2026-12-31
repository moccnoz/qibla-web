const assert=require('node:assert/strict'),{chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs');
const D=require('../public/yon/math.js'),http=require('node:http'),fs=require('node:fs'),path=require('node:path');
assert(Math.abs(D.vector([41.0082,28.9784],[21.4225,39.8262]).bearing-151.62)<.01);
assert.equal(D.vector([0,0],[0,0]).bearing,null);
assert.equal(D.turn(1,359),2);
assert.equal(D.turn(359,1),-2);
const midday=D.sun([41,29],new Date('2026-06-21T10:05:00Z'));
assert(midday.elevation>71&&midday.elevation<74&&Math.abs(D.turn(midday.shadow,0))<4);
assert(D.sun([41,29],new Date('2026-06-21T22:00:00Z')).elevation<0);
let serving=true;
const server=http.createServer((req,res)=>{
 if(!serving)return res.writeHead(503).end();
 let f=path.resolve('public','.'+new URL(req.url,'http://localhost').pathname);
 if(!f.startsWith(path.resolve('public')+'/'))return res.writeHead(404).end();
 if(fs.statSync(f,{throwIfNoEntry:false})?.isDirectory())f+='/index.html';
 if(!fs.existsSync(f))return res.writeHead(404).end();
 res.setHeader('Content-Type',({'.css':'text/css','.js':'text/javascript','.json':'application/json','.html':'text/html'})[path.extname(f)]||'application/octet-stream');
 fs.createReadStream(f).pipe(res)
});
(async()=>{
 await new Promise(ok=>server.listen(0,'127.0.0.1',ok));
 for(const driver of [chromium,webkit]){
 const b=await driver.launch();
 try{
 const page=await b.newPage({viewport:{width:390,height:844},isMobile:true,hasTouch:true});
 const base='http://127.0.0.1:'+server.address().port;
 page.setDefaultTimeout(9500);
 const errors=[];page.on('pageerror',e=>errors.push(e.message));
 await page.route('https://**/*',r=>r.abort());
 await page.goto(base+'/yon/?il=İstanbul');
 await page.waitForFunction(()=>document.querySelector('#city').length===81);
 assert.equal(await page.innerText('#value'),'151,6°');
 await page.waitForFunction(()=>document.querySelector('#offline').textContent.length>0);
 await page.selectOption('#town','Fatih');
 await page.tap('#wall');await page.tap('#sat');assert.equal(await page.getAttribute('#sat','aria-pressed'),'true');await page.tap('#sat');await page.tap('#mark');
 assert.match(await page.innerText('#answer'),/belirsiz/);
 await page.locator('#map').tap({position:{x:275,y:105}});
 assert.match(await page.innerText('#answer'),/Turuncu/);
 await page.tap('#save');await page.tap('#sun');assert(await page.innerText('#answer'));
 await page.tap('#restore');assert.match(await page.innerText('#answer'),/Turuncu/);
 await page.tap('#clear');
 await page.waitForFunction(()=>navigator.serviceWorker.controller!==null);
 serving=false;
 if(driver===chromium)await page.context().setOffline(true);
 await page.reload();await page.waitForFunction(()=>document.querySelector('#city').length===81);
 await page.selectOption('#city','Ankara');assert.match(await page.innerText('#place'),/Ankara/);
 if(process.env.SHOT)await page.screenshot({path:'../guide120.png'});
 serving=true;if(driver===chromium)await page.context().setOffline(false);
 const p=await setup(b);p.on('pageerror',e=>errors.push(e.message));p.setDefaultTimeout(10000);
 await p.goto('https://qible.app/tr/kible-yonu/istanbul/');
 await p.locator('a[href*="ilce=Fatih"]').click();
 await p.waitForFunction(()=>document.querySelector('#town').value==='Fatih');
 await p.goto('https://qible.app/tr/');await p.waitForTimeout(1300);
 await p.evaluate('Turkey20.start()');await p.evaluate('UX120.load()');
 assert(await p.evaluate("Turkey20.search('Cami Sokağı',[]).length>0"));
 await p.evaluate('moveTo(6);Tools87.open()');
 assert.equal(await p.locator('#opt120').isChecked(),false);
 await p.evaluate('dlg.close()');
 await p.locator('#card [data-a="tab:1"]:visible').last().click();await p.locator('[data-a=correct120]').click();
 await p.locator('.edit120 textarea').fill('Örnek');const draft=p.locator('.draft250 button');
 await draft.first().click();await p.locator('.edit120 textarea').fill('');await draft.nth(1).click();
 assert.equal(await p.locator('.edit120 textarea').inputValue(),'Örnek');
 await draft.last().click();assert(await draft.nth(1).isDisabled());
 await p.locator('.edit120 header [type=button]').click();
 await p.evaluate('dlg.close()');await p.waitForTimeout(300);
 await p.evaluate('compass7(false)');assert(await p.locator('.compass7 .manual120').isVisible());await p.evaluate('dlg.close()');
 await p.evaluate('Routes67.open(true)');await p.locator('.origin67 .secondary').click();await p.waitForSelector('.map97');
 await p.selectOption('.filter120','photo');
 await p.waitForSelector('[data-pin97]');
 assert.equal(await p.locator('[data-stop]').count(),await p.locator('[data-pin97]').count());
 if(process.env.SHOT)await p.screenshot({path:'../near120.png'});
 console.log(driver.name(),await p.evaluate(inspect),errors);assert.deepEqual(errors,[])
 }finally{await b.close()}
 }
})().finally(()=>server.close());
