const {chromium,webkit}=require('playwright'),{setup}=require('./mobile96.cjs'),assert=require('node:assert/strict');
const A='../public/atlas/',t=require(A+'tr20/index.json'),ids=new Map(t.r.map((r,i)=>[r[0],i]));
const extra=require(A+'gallery250.json'),town=require(A+'town125.json');
const images=[...Object.entries(town),...Object.entries(extra)].filter(([,o])=>o.gallery266);
assert.equal(images.length,32);
(async()=>{for(const driver of [chromium,webkit]){
 const b=await driver.launch();
 try{
  const p=await setup(b);
  if(process.env.LIVE)await p.route('https://qible.app/**',r=>r.continue());
  await p.addInitScript(()=>localStorage.setItem('qible-live67','false'));
  await p.goto('https://qible.app/tr/');await p.waitForFunction(()=>globalReady8);
  await p.evaluate(async()=>{await Turkey20.start();await Enrich121.start();await UX120.load()});
  for(const [k,o] of images){
   await p.evaluate(j=>{if(dlg.open)dlg.close();Turkey20.pick(j);showDetail(1)},ids.get(k));
   if(extra[k]===o){
    await p.locator('.zoom250').click({timeout:8000});
    await p.waitForFunction(()=>!document.querySelector('.viewer250 button').disabled,null,{timeout:10000});
    await p.locator('.viewer250 button').first().click()
   }
   await p.waitForFunction(([s,h])=>{const img=document.querySelector(s);return img?.naturalWidth>0&&img.src.includes(h)},[extra[k]===o?'.viewer250 img':'#outside101 img',o.hash],{timeout:9000}).catch(()=>{throw Error('Image '+k)});
   if(extra[k]===o)await p.locator('.viewer250 button').last().click()
  }
  console.log(driver.name(),images.length,'OK')
 }finally{await b.close()}
}})().catch(e=>{console.error(e);process.exitCode=1})
