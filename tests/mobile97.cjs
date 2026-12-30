const assert=require('node:assert/strict'),{chromium}=require('playwright'),{setup,inspect}=require('./mobile96.cjs');
(async()=>{
const b=await chromium.launch();
try{
 const p=await setup(b),ev=s=>p.evaluate(s),errors=[];
 p.setDefaultTimeout(5000);
 p.on('pageerror',e=>{errors.push(e.message);console.log(e.message)});
 await p.context().grantPermissions(['geolocation'],{origin:'https://qible.app'});
 await p.context().setGeolocation({latitude:41.0086,longitude:28.9802,accuracy:12});
 await p.goto('https://qible.app/tr/');await p.waitForTimeout(1100);
 const shot=async name=>{await p.waitForTimeout(440);console.log(name,await p.evaluate(inspect));if(process.env.SHOTS97)await p.screenshot({path:process.env.SHOTS97+name+'.png'})};
 await ev('moveTo(6)');await p.waitForTimeout(650);await shot('home');
 await p.locator('.toggle97').click();await shot('expanded');
 await p.locator('.extra97 [data-a="save"]').click();
 await p.locator('.toggle97').click();
 const handle=await p.locator('.grip97').boundingBox();
 await p.mouse.move(handle.x+50,handle.y+9);await p.mouse.down();await p.mouse.move(handle.x+50,handle.y+56);await p.mouse.up();
 assert.equal(await ev('card.dataset.level97'),'0');
 await p.locator('.grip97').click();assert.equal(await ev('card.dataset.level97'),'1');
 await p.locator('.nearBtn97').click();await p.waitForSelector('[data-pin97]');await shot('near');
 await p.locator('[data-pin97="8"]').click();await shot('pin');
 assert.equal(await p.locator('[data-stop="8"]').getAttribute('aria-pressed'),'true');
 await p.locator('[data-stop="7"]').click();assert.equal(await p.locator('[data-pin97="7"]').getAttribute('aria-pressed'),'true');
 await p.setViewportSize({width:320,height:568});await shot('near320');
 await p.locator('.travel97').click();assert.equal(await p.locator('.travelOptions97 .mode67').count(),3);
 await p.locator('.travel97').click();
 await p.locator('.show77').click();await p.waitForTimeout(800);await shot('card320');
 await ev('moveTo(6)');await p.waitForTimeout(800);await shot('small');
 await p.locator('#query').fill('şehzade');
 await p.locator('[data-a="filter97:saved"]').click();
 assert(await ev("results.innerText.includes('Şehzade')"));
 await p.locator('[data-a="filter97:saved"]').click();
 await p.locator('[data-a="filter97:distance"]').click();
 await shot('filter');
 assert.deepEqual(await ev("hits.filter(i=>{const p=i<0?Turkey20.preview(-1-i):places[i];return metric6(p,places[6]).m<80&&Locale52.label(p)==='Şehzade Camii'})"),[6]);
 await ev("hideMenus()");
 await p.locator('[data-a="tools5"]').first().click();await shot('tools');
 assert.deepEqual(errors,[]);
}finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
