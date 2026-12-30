const {chromium}=require('playwright'),fs=require('node:fs'),path=require('node:path');
const files=fs.readdirSync('public',{recursive:true}).filter(x=>x.endsWith('index.html'));
function inspect(){
 const w=document.documentElement.clientWidth,errors=[];
 const root=document.querySelector('dialog[open]')||document.body;
 if(root===document.body&&document.documentElement.scrollWidth>w+1)errors.push('page+'+(document.documentElement.scrollWidth-w));
 for(const e of root.querySelectorAll('h1,h2,h3,h4,button,label,p,a,small,strong,summary,span,td,th,li,b,div,section,header,nav,footer')){
  if(e.matches('section#map,.openLab[data-a="lab"]')||!e.offsetWidth||e.closest('[hidden],svg,script,style,canvas')||!e.textContent.trim())continue;
  const r=e.getBoundingClientRect(),s=getComputedStyle(e);
  if(!r.height||s.visibility==='hidden'||s.opacity==='0'||r.right<=0||r.left>=w)continue;
  const key=e.localName+'.'+(e.className||e.id||e.dataset.a||'')+' '+e.textContent.trim().replace(/\s+/g,' ').slice(0,35);
  const own=[...e.childNodes].filter(n=>n.nodeType===3&&n.textContent.trim());
  if(e.clientWidth&&e.scrollWidth>e.clientWidth+2&&s.overflowX!=='auto'&&s.overflowX!=='scroll'&&(own.length||e.matches('a,button,section,header,nav,footer')))errors.push('wide+'+(e.scrollWidth-e.clientWidth)+' '+key);
  if(e.clientHeight&&e.scrollHeight>e.clientHeight+3&&own.length&&s.overflowY!=='auto'&&s.overflowY!=='scroll')errors.push('high+'+(e.scrollHeight-e.clientHeight)+' '+key);
  if(!own.length||e.closest('pre,code'))continue;
  if((r.left< -2||r.right>w+2)&&!e.closest('.leaflet-container,.stats-bar'))errors.push('edge '+key);
  if(s.whiteSpace==='nowrap'||s.whiteSpace==='pre'||s.display==='none'||s.writingMode!=='horizontal-tb')continue;
  for(const node of own){
   const range=document.createRange();
   for(const m of node.textContent.matchAll(/[\p{L}\p{M}]{4,}/gu)){
    range.setStart(node,m.index);range.setEnd(node,m.index+m[0].length);
    const boxes=[...range.getClientRects()];
    if(!/\p{Script=Han}/u.test(m[0])&&boxes.length>1&&boxes.at(-1).top-boxes[0].top>4){errors.push('split '+m[0]+' '+key);break}
   }
  }
 }
 return [...new Set(errors)]
}
async function setup(browser){
 const page=await browser.newPage({viewport:{width:390,height:844},locale:'tr-TR',isMobile:true,hasTouch:true});
 await page.route('**/*',route=>{
  const u=new URL(route.request().url()),f=path.resolve('public','.'+decodeURIComponent(u.pathname)+(u.pathname.endsWith('/')?'index.html':''));
  if(u.host==='qible.app'&&fs.existsSync(f)&&fs.statSync(f).isFile())return route.fulfill({path:f});
  return route.abort()
 });
 return page
}
async function scan(page,id,delay=0){
 for(const width of [320,360,390,430]){
  await page.setViewportSize({width,height:width===320?568:width===360?740:width===390?844:932});
  if(delay)await page.waitForTimeout(delay);
  const issues=await page.evaluate(inspect);
  console.log(JSON.stringify([id,width,issues]))
 }
}
module.exports={setup,scan,inspect};
if(require.main===module)(async()=>{
 const b=await chromium.launch();
 try{
  await Promise.all(Array.from({length:4},async()=>{
   const p=await setup(b);
   while(files.length){
    const f=files.shift();
    await p.goto('https://qible.app/'+f.slice(0,-10),{waitUntil:'load',timeout:20000});
    await p.evaluate(()=>document.fonts.ready);
    await scan(p,f,['tr/index.html','en/index.html','index.html','atlas/index.html','classic/index.html'].includes(f)?400:0)
   }
  }))
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1});
