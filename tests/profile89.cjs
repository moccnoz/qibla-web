const {chromium}=require('playwright'),fs=require('fs'),path=require('path');
(async()=>{
const b=await chromium.launch({});
try{
const page=await b.newPage({viewport:{width:390,height:844},locale:'tr-TR'});
const errors=[];page.on('pageerror',e=>errors.push(e.message));await page.addInitScript(()=>localStorage.setItem('qible-live67','false'));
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
const open=()=>page.locator('#card .route67[data-a="tab:1"],#card .pair67 [data-a="tab:1"]').first().click({timeout:3000});
await open();await wait(400);
console.log(await ev('dlg.innerText.slice(0,270)'));
assert(await ev('dlg.open&&dlg.querySelector(".facts").innerText.includes("1550")'));
await ev('dlg.close();moveTo(1)');await wait(450);await open();await wait(400);
assert(await ev('dlg.innerText.includes("Sedefkar")&&dlg.innerText.includes("Minare sayısı")'));
console.log('live disabled', requests.filter(x=>/wikidata|wikipedia|api.openstreetmap/.test(x)),errors);
assert(!requests.some(x=>/wikidata|wikipedia|api.openstreetmap/.test(x)));
await ev('dlg.close();Turkey20.start()');
const idx=require('../public/atlas/tr20/index.json').r;
const national=require('../public/atlas/profiles91.json');
let j=idx.findIndex(r=>national[r[0]]?.f.architect&&national[r[0]].y<40500000);
console.log(j,idx[j]?.slice(0,4),national[idx[j]?.[0]]);
await ev('Turkey20.pick('+j+')');await wait(900);await open();await wait(500);
console.log(await ev('dlg.innerText.slice(0,450)'),errors);
assert((await ev('dlg.innerText')).includes(national[idx[j][0]].f.architect));
const ix=idx.findIndex(r=>national[r[0]]?.q==='Q6038539');
assert(ix>=0);
await ev('dlg.close();Turkey20.pick('+ix+')');
await wait(850);await open();await wait(600);
const result=await ev(`[dlg.innerText.slice(0,550),Array.from(dlg.querySelectorAll('.ref90'),a=>a.href)]`);
console.log(result);
assert(result[0].includes('Mehmet Firuz Bey')&&result[0].includes('1408')&&result[0].includes('1409'));
assert(result[1].some(s=>s.startsWith('https://tr.wikipedia.org/w/index.php?oldid=')));
assert(result[1].some(s=>s.startsWith('https://en.wikipedia.org/w/index.php?oldid=')));
if(process.env.PROFILE_PREVIEW)await page.screenshot({path:process.env.PROFILE_PREVIEW});
assert(await ev(`(()=>{const p=selectedPlace(),s=Selected67.state(p),r=s.r;
s.r={mismatch:true};const blocked=!Selected67.infobox(p);
s.r={tags:{access:'private'}};const hidden=!Selected67.infobox(p);
s.r=r;return blocked&&hidden})()`));
assert(await ev("!!dlg.querySelector('.refs91 a[href*=kulturenvanteri]')"));
const place91=idx.findIndex(r=>r[0]==='w338771489');
assert(place91>=0);
await ev('dlg.close();Turkey20.pick('+place91+')');await wait(900);await open();await wait(500);
console.log(await ev('dlg.innerText.slice(0,480)'));
assert(await ev("dlg.querySelector('.facts').innerText.includes('2003')&&!!dlg.querySelector('.refs91 a[href*=diyanet]')"));
if(process.env.LOCAL_PREVIEW)await page.screenshot({path:process.env.LOCAL_PREVIEW});
const locals=Object.assign({},...Array.from({length:16},(_,i)=>require('../public/atlas/local91-'+i+'.json').items));
const audit91=await page.evaluate(async indices=>{
 const tally={locations:0,changed:0,visible:0,dates:0,firstDate:0,official:0,ke:0,tdv:0,hidden:0};
 dlg.close();
 for(const i of indices){
  const p=Turkey20.preview(i);
  if(!Live67.eligible(p))continue;
  Selected67.activate(p);
  const s=Selected67.state(p);
  s.national=await Fast70.national(p);
  s.hint=await Fast70.load(p);
  const before=Selected67.view(p).tags;
  const table=html=>html.match(/<dl class="facts">[\s\S]*?<\/dl>/)?.[0]||'';
  const oldTable=table(facts(p));
  s.local91=await Fast70.local91(p);
  const local=Selected67.local91(p),n=Selected67.national(p);
  if(!local&&!n)continue;
  const after=Selected67.view(p).tags;
  const changed=Object.keys(after).filter(k=>after[k]!==before[k]);
  if(changed.length)tally.changed++;
  if(changed.some(k=>['start_date','building:start_date','construction_date','opening_date'].includes(k)))tally.dates++;
  if(local)tally.locations++;
  const markup=facts(p);
  const newTable=table(markup);
  if(oldTable!==newTable)tally.visible++;
  if(!oldTable.includes('Yapım / kuruluş')&&newTable.includes('Yapım / kuruluş'))tally.firstDate++;
  if(markup.includes('webdosyasp.diyanet.gov.tr'))tally.official++;
  if(markup.includes('kulturenvanteri.com/yer/?p='))tally.ke++;
  if(markup.includes('islamansiklopedisi.org.tr/'))tally.tdv++;
  s.r={tags:{access:'private'}};
  if(Selected67.local91(p)||Selected67.national(p))throw Error('private record');
  tally.hidden++;
 }
 Selected67.stop();return tally
},idx.flatMap((r,i)=>locals[r[0]]||national[r[0]]?[i]:[]));
console.log('audit91',JSON.stringify(audit91));
assert(audit91.visible>2500&&audit91.changed>3000&&audit91.dates>200&&audit91.ke>1500&&audit91.official>200);
// Count only supplemental fields that actually render after applying source precedence.
const batch=await page.evaluate(async indices=>{
 const source=await (await fetch('profiles91.json')).json();
 const tally={checked:0,rejected:0,changed:0,fields:0,history:0};
 dlg.close();
 for(const i of indices){
  const p=Turkey20.preview(i);
  if(!Live67.eligible(p)){tally.rejected++;continue}
  const entry=await Fast70.national(p);
  if(!entry?.box){tally.rejected++;continue}
  Selected67.activate(p);
  const state=Selected67.state(p);
  state.hint=await Fast70.load(p);
  state.national=entry;state.local91=await Fast70.local91(p);
  const doc=document.createElement('div');
  doc.innerHTML=facts(p);
  tally.checked++;
  const links=[...doc.querySelectorAll('.facts .ref90')];
  if(links.length)tally.changed++;
  for(const a of links){
   const url=new URL(a.href),lang=url.hostname.split('.')[0];
   const record=source[p.type[0]+p.id].box[lang];
   if(!record||String(record.id)!==url.searchParams.get('oldid'))throw Error('source mismatch');
   const val=a.parentElement.firstChild.textContent;
   if(!Object.values(record).map(String).includes(val))throw Error('value mismatch');
   tally.fields++
  }
  if(links.some(a=>/^(Mimar|Banisi|Tamamlanma|İnşaat başlangıcı|Açılış)$/.test(a.closest('div').querySelector('dt').textContent)))tally.history++;
 }
 Selected67.stop();return tally
},idx.flatMap((r,i)=>national[r[0]]?.box?[i]:[]));
console.log('coverage',JSON.stringify(batch));assert(batch.changed>200);
await ev('dlg.close();moveTo(0);moveTo(1);moveTo(2);showDetail(1)');await wait(850);
console.log('rapid',await ev('dlg.innerText.slice(0,250)'));
assert(await ev('dlg.innerText.includes("537")&&!dlg.innerText.includes("Sedefkar")'));
const audit=await ev(`(()=>{let fails=[],count=0;for(let p of places.slice(0,4000)){if(!Live67.eligible(p))continue;try{facts(p);count++}catch(e){if(fails.length<3)fails.push([p.n,e.message])}}return {count,fails}})()`);console.log(audit);assert.equal(audit.fails.length,0);assert(audit.count>3000);
const region=await ev(`(()=>{let count=0,secondary=0,failures=[];for(let j=0;j<78354;j+=19){let p=Turkey20.preview(j);if(!Live67.eligible(p))continue;try{facts(p);count++;if(Live67.secondary(p))secondary++}catch(e){if(failures.length<3)failures.push([p.n,e.message])}}return {count,secondary,failures}})()`);console.log(region);assert.equal(region.failures.length,0);assert(region.secondary>10);
assert(await ev(`(()=>{let p=selectedPlace(),s=Selected67.state(p);let backup=s.national;s.national={q:'Q9999999999',f:{architect:'WRONG'}};const ok=Selected67.view(p).wiki.architect!=='WRONG';s.national=backup;return ok&&!valid({aux:false,delta:null})&&valid({aux:false,delta:0})})()`));
for (let [lang,width,height] of [['tr',320,700],['en',1366,850]]){
 await page.setViewportSize({width,height});
 await page.goto('https://qible.app/'+lang+'/',{waitUntil:'domcontentloaded'});await wait(900);await open();await wait(400);
 console.log(lang,await ev('[dlg.innerText.slice(0,120),dlg.scrollWidth,dlg.clientWidth]'));
 assert(await ev('dlg.scrollWidth<=dlg.clientWidth+1&&dlg.innerText.includes("1550")'));
}
console.log({errors,missing:[...missing].slice(0,6)});assert.equal(errors.length,0);
}finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
