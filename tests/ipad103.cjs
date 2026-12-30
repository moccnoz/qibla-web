const assert=require("node:assert/strict");const {webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs');
(async()=>{
const b=await webkit.launch();
try{
const p=await setup(b);p.setDefaultTimeout(8000);
p.on('pageerror',e=>console.log(e.message));
await p.context().grantPermissions(['geolocation'],{origin:'https://qible.app'});
await p.context().setGeolocation({latitude:41.0086,longitude:28.9802,accuracy:12});
if(process.env.MOCK_GEO)await p.addInitScript(()=>{
 Object.defineProperty(navigator,'geolocation',{value:{getCurrentPosition:ok=>ok({coords:{latitude:41.0086,longitude:28.9802,accuracy:12},timestamp:Date.now()})}})
});
await p.goto('https://qible.app/tr/');await p.waitForTimeout(1100);
const shot=async name=>{await p.waitForTimeout(480);console.log(name,await p.evaluate(inspect));if(process.env.V)await p.screenshot({path:'../'+process.env.V+name+'.png'})};
for(const [width,height] of [[820,1180],[1180,820],[390,844],[320,568]]){
 await p.setViewportSize({width,height});await p.evaluate('moveTo(6)');await shot('home'+width);
 await p.locator(".nearBtn97").tap();await p.waitForSelector('[data-pin97]');await shot("near"+width);const m=await p.locator(".map97").boundingBox(),l=await p.locator(".list97").boundingBox();assert(width>720?m.x+m.width<=l.x:m.y+m.height<=l.y);await p.locator("[data-pin97]").nth(4).tap();assert.equal(await p.locator("[data-stop]").nth(4).getAttribute("aria-pressed"),"true");await p.evaluate('dlg.close()')
}
}finally{await b.close()}
})()
