const {chromium,webkit}=require('playwright'),fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
(async()=>{for(const d of [chromium,webkit]){
 const b=await d.launch();try{
 const p=await b.newPage({isMobile:false,hasTouch:false,locale:'tr-TR'});
 await p.route('**/*',route=>{
 const u=new URL(route.request().url()),f=path.resolve('public','.'+decodeURIComponent(u.pathname)+(u.pathname.endsWith('/')?'index.html':''));
 if(u.host==='qible.app'&&fs.existsSync(f)&&fs.statSync(f).isFile())return route.fulfill({path:f});
 return route.abort()
 });
 await p.goto('https://qible.app/tr/');
 await p.waitForSelector('#top .guide52');
 for(const width of [1440,1190,1121,1120,1050,1024,970,921,920,800,761,740,680]){
 await p.setViewportSize({width,height:700});
 await p.waitForTimeout(75);
 const fail=await p.evaluate(()=>[...document.querySelectorAll('#top button')].filter(e=>e.offsetWidth).filter((e,i,a)=>e.getBoundingClientRect().right>innerWidth||i&&e.getBoundingClientRect().left<a[i-1].getBoundingClientRect().right-1||e.closest('.navi')&&!e.querySelector('svg')?.getBoundingClientRect().width&&!e.querySelector('span')?.offsetWidth).map(e=>e.dataset.a));
 assert.deepEqual(fail,[],d.name()+width+' '+fail);
 if(width===970){
 await p.locator('#top .guide52').click();
 await p.waitForSelector('.guideBody52');
 assert(await p.evaluate(()=>dlg.scrollHeight<=dlg.clientHeight));
 await p.keyboard.press('Escape')
 }
 }
 console.log(d.name(),'desktop OK')
 }finally{await b.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
