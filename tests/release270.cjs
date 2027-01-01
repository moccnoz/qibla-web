const {chromium,webkit}=require('playwright'),{setup}=require('./mobile96.cjs'),assert=require('node:assert/strict');
const gallery=Object.values(require('../public/atlas/gallery250.json')).filter(v=>v.gallery266);
const photos=gallery.filter(v=>['ed795f','c91825','6277d8','af118a','b2516a','7a4861','9a36e4'].includes(v.hash.slice(0,6))).map(v=>'/atlas/facades102/'+v.hash+'.webp');
assert.equal(photos.length,7);
(async()=>{for(const driver of [chromium,webkit]){
 const b=await driver.launch();
 try{
 const p=await setup(b),errors=[];p.on('pageerror',e=>errors.push(e.message));
 if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
 await p.addInitScript(()=>localStorage.setItem('qible-live67','false'));
 await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
 assert.deepEqual(await p.evaluate(()=>Scan126.lines267('İnşa ١٩٥٠\n1500 m²\nOnarım 1992')),['İnşa ١٩٥٠','Onarım 1992']);
 const stats=await p.evaluate(async photos=>{
  const host=document.createElement('dialog'),el=document.createElement('div');el.id='lab-status';host.append(el);document.body.append(host);host.showModal();
  const out=[];
  for(const links of [photos.slice(0,5),[...photos.slice(5),'/atlas/photos/floor6-0.webp','/atlas/photos/floor11-3.webp']]){
   await Plus200.batch(links.map(img=>({img})),()=>true);
   const d=el.querySelector('details');d.open=true;
   const figs=[...el.querySelectorAll('.rows268')];
   for(const f of figs){
    await f.querySelector('img').decode();
    const btn=f.querySelector('button'),svg=f.querySelector('svg');
    if(!svg.querySelector('line'))throw Error('Missing line');
    btn.click();if(svg.style.display!=='none')throw Error('Overlay visible');btn.click()
   }
   out.push([el.firstChild.textContent,figs.length])
  }
  host.close();host.remove();return out
 },photos);
 console.log(driver.name(),stats);assert(stats.some(a=>a[1]>0));
 await p.evaluate(async()=>{await Turkey20.start();await Enrich121.start();await UX120.load();Turkey20.pick(Turkey20.number({type:'way',id:305128418}));showDetail(1)});
 await p.waitForFunction(()=>document.querySelectorAll('#outside101 img').length===2);
 await p.locator('.zoom250').click();
 await p.waitForFunction(()=>document.querySelector('.viewer250 img')?.naturalWidth>0);
 const toggle=p.locator('.viewer250 button[aria-pressed]');
 for(const [width,height] of [[320,568],[390,844],[844,390],[820,1180],[1180,820]]){
  await p.setViewportSize({width,height});await toggle.click();
  assert(await p.evaluate(()=>{
   const d=document.querySelector('.viewer250'),s=d.querySelector('.large269');
   return s&&s.scrollWidth>=s.clientWidth*1.9&&d.scrollWidth<=d.clientWidth+1&&s.clientHeight>65
  }),String(width));
  await toggle.click()
 }
 await toggle.click();await p.keyboard.press('ArrowRight');assert.equal(await toggle.getAttribute('aria-pressed'),'false');
 await p.keyboard.press('Escape');assert.deepEqual(errors,[])
 }finally{await b.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
