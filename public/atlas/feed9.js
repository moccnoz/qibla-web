paths.sync9='M20 11a8 8 0 1 0-2 6M20 4v7h-7';
const feed9=(()=>{
 const endpoint='https://raw.githubusercontent.com/moccnoz/qibla-web/codex/atlas-global-cutaway/public/atlas/evidence9.json';
 let data=null,online=false,busy=false,stored=false;
 const rows=p=>data?.rows.get(dbKey(p))||[...radar12.rows(p),...inspection10.paris(p)];
 function merge(w){
  if(!w)return;
  for(const o of rows(w.p)){
   const old=w.photos.find(a=>a.url===o.url||a.hash&&a.hash===o.hash||a.title===o.title);
   if(!old)w.photos.push(o);
   else if(o.pixels!=null&&old.hash===o.hash&&old.pixels==null)w.photos[w.photos.indexOf(old)]={...old,pixels:o.pixels}
  }
 }
 function apply(j){
  if(j?.schema!=='qible-commons/9'||!Array.isArray(j.items)||j.items.length>96||!Array.isArray(j.status)||j.status.length!==8)return false;
  const stamp=Date.parse(j.updated);
  if(!Number.isFinite(stamp)||stamp>Date.now()+600000)return false;
  if(new Set(j.items.map(o=>o?.hash)).size!==j.items.length)return false;
  const rows=new Map(),stats=new Map();let count=0,missing=0;
  for(const m of Evidence9.sites){
   const key=m[1],s=j.status.find(x=>x.key===key);
   if(!s||!Array.isArray(s.failed)||s.failed.some(x=>!Evidence9.methods.includes(x)))return false;
   const values=Evidence9.select(m,j.items.filter(o=>o.key===key),{keep,dateOf});
   if(values.length!==s.count)return false;
   rows.set(key,values);count+=values.length;missing+=s.failed.length;
   stats.set(key,{missing:s.failed.length,count:values.length})
  }
  if(!count||count!==j.items.length)return false;
  if(!data||stamp>data.stamp)data={rows,stats,count,missing,stamp};
  return true
 }
 function summary(){
  if(!data)return busy?T('Tarama raporu yükleniyor…','Loading scan…'):T('Tarama raporu alınamadı','Scan unavailable');
  const date=new Date(data.stamp).toLocaleString(T('tr-TR','en-GB'),{month:'short',day:'numeric',hour:'2-digit',minute:'2-digit'});
  return date+' · '+(busy?T('Kontrol ediliyor','Checking'):online?T('Güncel kaynak','Online feed'):stored?T('Son kayıt','Last saved'):T('Paket kopyası','Bundled copy'))
 }
 function note(p){
  const s=data?.stats.get(dbKey(p));
  if(!s)return radar12.note(p);
  return `<div class="note9">${ic('scan',16)}<span>${T('Otomatik tarama','Automatic scan')} · ${s.count} ${T('aday','candidates')}${s.missing?T(' · Kısmi',' · Partial'):''}<small>${summary()}</small></span></div>`
 }
 function refresh(){
  if(info7?.mode==='proof'&&$('.batch7')){batchUI7();list7()}
  if(work&&labNode.open){
   merge(work);
   if(work.mode===3&&$('#candidates')){
    $('#candidates').innerHTML=cards4();
    $('#feednote9').innerHTML=note(work.p)
   }else if(work.mode===0&&$('#strip'))$('#strip').innerHTML=sourceList()
  }
 }
 async function readFeed(url){
  const r=await fetch(url,{cache:'no-cache',credentials:'omit',redirect:'error',referrerPolicy:'no-referrer',signal:AbortSignal.timeout(10500)});
  if(!r.ok||Number(r.headers.get('content-length'))>300000)return false;
  const raw=await r.text();if(raw.length>300000)return false;
  const j=JSON.parse(raw);
  if(!apply(j)||Date.parse(j.updated)!==data.stamp)return false;
  if(url===endpoint)write('evidence9',j);else stored=false;
  return true
 }
 let checked=0;
 async function start(force=false){
  if(busy||!force&&Date.now()-checked<3600000)return;
  checked=Date.now();busy=true;refresh();
  if(!data){
   try{stored=apply(read('evidence9',null))}catch{}
   try{await readFeed('evidence9.json')}catch{}
   refresh()
  }
  try{online=await readFeed(endpoint)}catch{online=false}
  finally{busy=false;refresh()}
 }
 return {merge,rows,start,note,summary,get data(){return data},get busy(){return busy},apply}
})();
document.addEventListener('visibilitychange',()=>{if(!document.hidden&&feed9.data)feed9.start()});
