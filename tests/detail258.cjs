const {chromium,webkit}=require('playwright'),{setup,inspect}=require('./mobile96.cjs'),assert=require('node:assert/strict');
const A='../public/atlas/',t=require(A+'tr20/index.json'),keys=new Map(t.r.map((r,j)=>[r[0],j]));
const patch=require(A+'updates142.json'),photos=require(A+'town125.json'),facts=require(A+'facts120.json');
const names=Object.entries(patch).filter(([,v])=>v.near254).map(([k,v])=>[keys.get(k),keys.get(v.peer),v]);
const covers=Object.entries(photos).filter(([,o])=>o.cover255).map(([k,v])=>[keys.get(k),v.hash]);
const roofs=Object.entries(facts).filter(([,r])=>r[2]['roof:shape']||r[2]['roof:material']).map(([k])=>keys.get(k));
assert(names.length>=3&&covers.length&&roofs.length>=66);
(async()=>{for(const driver of [chromium,webkit]){
 const b=await driver.launch();
 try{
  const p=await setup(b),errors=[];p.on('pageerror',e=>errors.push(e.message));
  if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
  await p.addInitScript(()=>localStorage.setItem('qible-live67','false'));
  await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
  await p.evaluate(async()=>{await Turkey20.start();await Enrich121.start();await UX120.load()});
  const bad=await p.evaluate(async({names,covers,roofs})=>{
   const bad=[];
   for(const [i,j,v] of names){
    const a=Turkey20.preview(i),b=Turkey20.preview(j);
    if(Locale52.name102(a)!=='≈ '+v.hint||!Routes67.same97(a,b,v.d))bad.push(i)
   }
   for(const [i,h] of covers)if((await Enrich121.town125(Turkey20.preview(i)))?.hash!==h)bad.push(i);
   for(const i of roofs){const t=UX120.tags(Turkey20.preview(i));if(!t['roof:shape']&&!t['roof:material'])bad.push(i)}
   return bad
  },{names,covers,roofs});
  assert.deepEqual(bad,[]);
  const pick=i=>p.evaluate(i=>{if(dlg.open)dlg.close();Turkey20.pick(i);showDetail(1)},i);
  await pick(keys.get('w225130422'));await p.getByText('Kiremit',{exact:true}).first().waitFor({timeout:7000});
  for(const [i,h] of covers){
   await pick(i);await p.waitForFunction(hash=>document.querySelector('#outside101 img')?.naturalWidth>0&&document.querySelector('#outside101 img').src.includes(hash),h,{timeout:8000}).catch(e=>{throw Error('Cover '+t.r[i][0]+' '+e.message)})
  }
  const alt=require(A+'gallery250.json').w710990096;
  await pick(keys.get('w710990096'));
  await p.waitForFunction(()=>document.querySelectorAll('#outside101 figure').length===2,null,{timeout:12000});
  const loaded=p.waitForResponse(r=>r.url().includes('/gallery250.json')&&r.ok(),{timeout:15000});
  await p.locator('.zoom250').click({timeout:8000});
  const res=await loaded;assert.equal((await res.json()).w710990096.hash,alt.hash);
  await p.waitForFunction(()=>!document.querySelector('.viewer250 button').disabled,null,{timeout:8000});
  await p.waitForFunction(()=>document.querySelector('.viewer250 [aria-live]')?.textContent.endsWith('/ 3'),null,{timeout:8000});
  await p.keyboard.press('ArrowLeft');
  await p.waitForFunction(hash=>document.querySelector('.viewer250 img')?.src.includes(hash)&&document.querySelector('.viewer250 img').naturalWidth>0,alt.hash,{timeout:8000});
  await p.keyboard.press('Escape');
  await pick(covers[0][0]);await p.waitForFunction(()=>document.querySelector('#outside101 img')?.naturalWidth>0,null,{timeout:10000});
  for(const width of [320,390,768,820,1024]){
   await p.setViewportSize({width,height:width>500?1080:740});await p.waitForTimeout(200);
   assert.deepEqual(await p.evaluate(inspect),[]);
   if(width<500){
    await p.locator('.jump257').click();assert(await p.evaluate(()=>document.activeElement.classList.contains('factsBody121')));
    await p.evaluate(()=>document.querySelector('.rev-main').scrollTop=0)
   }
   if(process.env.SCREEN&&width===390)await p.screenshot({path:'../v254/detail.png'})
  }
  assert.deepEqual(errors,[]);console.log(driver.name(),names.length,covers.length,roofs.length,'OK')
 }finally{await b.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
