paths.radarArrow='M9 5l7 7-7 7';
const radar12=(()=>{
 const D=Discovery12,legacy=new Set(Evidence9.sites.map(m=>m[1]));
 const endpoint='evidence12.json';
 let data,online=false,loading,last=0,city='',filter='',limit=12;
 const local=new Map(),busy=new Map();
 const eligible=p=>p&&!legacy.has(dbKey(p))&&D.site(p);
 const record=p=>local.get(dbKey(p))||data?.records.get(dbKey(p))||Checks21.record(dbKey(p));
 const rows=p=>record(p)?.rows||[];
 function apply(j){
  const stamp=Date.parse(j?.updated),valid=t=>typeof t==='string'&&Date.parse(t)<=stamp;
  if(j?.schema!=='qible-commons/12'||!Number.isFinite(stamp)||stamp>Date.now()+600000||!Number.isInteger(j.total)||j.total<1||j.total>50000||!Array.isArray(j.sites)||j.sites.length>j.total||data&&stamp<data.stamp)return false;
  const records=new Map(),hashes=new Set();
  for(const s of j.sites){
   if(!s||!(/^(way|relation|node):[1-9]\d*$/.test(s.key))||legacy.has(s.key)||records.has(s.key)||!valid(s.attempted)||s.checked!==null&&!valid(s.checked)||![s.success,s.failed,s.missed].every(n=>Number.isInteger(n)&&n>=0&&n<20)||!Array.isArray(s.rows)||s.rows.length>6)return false;
   const rows=[];
   for(const o of s.rows){
    if(!D.safe(o)||o.key!==s.key||hashes.has(o.hash))return false;
    if(j.held38?.includes(o.hash))return false;
    let visible=o;
    try{if(o.v38)visible=Probe38.view(o);if(o.v39)visible=Probe39.view(visible)}catch{return false}
    hashes.add(o.hash);
    const {key,title,by,hash,url,img,date,license,link,method,review,f,floor,front,pixels,detector,niche15,probe16}=visible;
    rows.push({key,title,by,hash,url,img,date,license,link,method,review,f,floor,front,pixels,detector,niche15,probe16})
   }
   records.set(s.key,{...s,rows})
  }
  data={stamp,records,total:j.total-(j.siteHolds37?.length||0),held:new Set(j.siteHolds37||[]),blocked:new Set([...(j.held38||[]),...(j.held37||[]),...(j.held36||[])])};
  for(const [key,s] of local)if(Date.parse(records.get(key)?.attempted)>Date.parse(s.attempted))local.delete(key);
  return true
 }
 async function get(url,max,signal){
  const r=await fetch(url,{cache:'no-cache',credentials:'same-origin',referrerPolicy:'no-referrer',redirect:'error',signal:signal?AbortSignal.any([signal,AbortSignal.timeout(12000)]):AbortSignal.timeout(10000)});
  if(r.status===429)throw Error('rate');
  if(!r.ok||Number(r.headers.get('content-length'))>max)throw Error('size');
  const text=await r.text();if(text.length>max)throw Error('size');
  return JSON.parse(text)
 }
 function load(){
  if(loading)return loading;
  if(data&&Date.now()-last<3600000)return Promise.resolve();
  last=Date.now();online=false;
  loading=(async()=>{
   if(!data){
    try{apply(read('global12',null))}catch{}
    refresh()
   }
   try{
    const j=await get(endpoint,5200000);
    if(apply(j)){online=true;write('global12',j)}
   }catch{}
  })().finally(()=>{loading=null;refresh()});
  return loading
 }
 const cue=n=>[T('Çizgi saptanmadı','No lines detected'),T('Saf izi','Row cue'),T('Mihrap izi','Mihrab cue'),T('Saf ve mihrap izi','Row and mihrab cues')][n];
 const identity35=k=>['way:302997393','way:302997380'].includes(k)?T(' · Kaynak adını kontrol et',' · Check source name'):'';
 function note(p){
  if(!eligible(p))return '';
  const s=record(p),hits=s?.rows.filter(o=>o.pixels&1).length;
  const label=busy.has(dbKey(p))?T('İç mekan aranıyor…','Looking for interiors…'):s?`${s.rows.length} ${T('aday','candidates')}${hits?' · '+hits+' '+T('saf izi','row cues'):''}${s.failed?T(' · Eksik yanıt',' · Incomplete'):''}`:'';
  return label?`<div class="note9">${ic('scan',16)}<span>${T('Küresel tarama','Global scan')} · ${label}${identity35(s?.key)}<small>${T('Adaylar yön ölçümünü değiştirmez.','Candidates do not change the bearing.')}</small></span></div>`:''
 }
 function refresh(){
  if(dlg.open&&modal==='radar12')draw();
  const w=work;
  if(!w||!labNode.open||!eligible(w.p))return;
  feed9.merge(w);
  if(w.mode===3&&$('#candidates')){
   $('#candidates').innerHTML=cards4();$('#feednote9').innerHTML=note(w.p)
  }else if(w.mode===0){
   if(w.index<0&&!w.dirty&&w.photos.length)pickPhoto(0);
   else if($('#strip'))$('#strip').innerHTML=sourceList()
  }
 }
 function stop(){for(const c of busy.values())c.abort();busy.clear()}
 labNode.addEventListener('close',stop);
 async function attach(w){
  const m=eligible(w.p);if(!m)return;
  await load();
  if(w!==work||!labNode.open)return;
  refresh();
  const s=record(w.p);
  if(data?.held.has(m.key)||!read('auto5',true)||busy.has(m.key)||s&&Date.now()-Date.parse(s.attempted)<(s.failed?3600000:86400000))return;
  stop();const c=new AbortController();busy.set(m.key,c);refresh();
  try{
   const r=await D.search(m,url=>get(url,12000000,c.signal),dateOf);
   if(c.signal.aborted||work!==w)return;
   const used=new Set([...data?.records.values()||[],...local.values()].filter(x=>x.key!==m.key).flatMap(x=>x.rows.map(o=>o.hash)));
   local.set(m.key,{...r,attempted:new Date().toISOString(),rows:D.select([...(s?.rows||[]),...r.rows.filter(o=>!used.has(o.hash)&&!data?.blocked.has(o.hash))])})
  }catch{
   if(!c.signal.aborted)local.set(m.key,{attempted:new Date().toISOString(),rows:s?.rows||[],failed:1})
  }finally{
   if(busy.get(m.key)===c)busy.delete(m.key);
   if(local.size>50)local.delete(local.keys().next().value);
   if(work===w)refresh()
  }
 }
 function show(){
  hideMenus();modal='radar12';filter='';city='';limit=12;
  dlg.classList.remove('review');dlg.classList.add('bench10');
  if(!dlg.open)dlg.showModal();
  load();draw();dlg.scrollTop=0
 }
 function city37(c){
  const v=c.trim();
  return ({istanbul:'İstanbul',bakı:'Baku',baku:'Baku','bandar seri begawan':'Bandar Seri Begawan',jeddah:'Jeddah',fes:'Fès',marrakesh:'Marrakech',prishtinë:'Pristina',shkoder:'Shkodër',tirana:'Tiranë','دبي':'Dubai','بيروت':'Beirut','الرباط':'Rabat','المدينة المنورة':'Medina','مكة':'Mecca','الرياض':'Riyadh','تونس':'Tunis'})[v.toLowerCase()]||(/^[A-Z]{2}$/.test(v)?loc5({foreign:true,d:'',cc:v})+' · '+T('Bölge','Region'):v)
 }
 function draw(){
  const header=`<div class="row"><h2>${T('Küresel tarama','Global scan')}</h2>${ib('close','x',T('Kapat','Close'))}</div>`;
  if(!data||!globalReady8){dlg.innerHTML=`<div class="view10">${header}<p>${loading||!globalReady8?T('Tarama raporu alınıyor…','Loading scan…'):T('Rapor yüklenemedi.','Report unavailable.')}</p></div>`;return}
  const entries=[],listed=new Set();
  for(const [key,i] of idx5){
   const p=places[i];if((!data.records.has(key)&&(p.foreign&&!bundled8.has(key)||p.aux))||data.held.has(key)||legacy.has(key))continue;
   listed.add(key);
   const s=data.records.get(key),rows=s?.rows||[],hits=rows.filter(o=>o.pixels&1).length;
   entries.push({p,i,city:p.atlasCity||'İstanbul',s,rows,hits,niches:rows.filter(o=>o.pixels&2).length})
  }
  for(const [key,s] of data.records){
   if(!s.place37||listed.has(key))continue;
   const [n,c,cell]=s.place37;
   if(typeof n!=='string'||typeof c!=='string'||!/^w[0-9q_-]+$/.test(cell)||!Object.hasOwn(Packs30.cells,cell))continue;
   const rows=s.rows;
   entries.push({p:{n},i:'remote'+key.replace(':','_'),city:c,s,rows,hits:rows.filter(o=>o.pixels&1).length,niches:rows.filter(o=>o.pixels&2).length})
  }
  for(const entry of entries)entry.city=city37(entry.s?.place37?.[1]||entry.city);
  const cities=[...new Set(entries.map(a=>a.city))].sort((a,b)=>a.localeCompare(b,T('tr','en')));
  const list=entries.filter(a=>!city||a.city===city),checked=list.filter(a=>a.s),photos=city?checked.flatMap(a=>a.rows):[...data.records.values()].flatMap(s=>s.rows),hits=photos.filter(o=>o.pixels&1).length,scanned=photos.filter(o=>o.pixels!=null).length;
  const total=city?list.length:data.total,count=city?checked.length:data.records.size;
  const flags=[['',T('Tümü','All')],['rows',T('Saf izi','Row cues')],['niche',T('Mihrap izi','Mihrab cues')],['both',T('Aynı karede','Both in frame')],['photo',T('Fotoğraflı','With photos')],['error',T('Eksik yanıt','Incomplete')],['pending',T('Sırada','Queued')]];
  const visible=list.filter(a=>!filter||({rows:a.hits,niche:a.niches,both:a.rows.some(o=>o.pixels===3),photo:a.rows.length,error:a.s?.failed||a.s?.missed,pending:!a.s})[filter]).sort((a,b)=>b.hits-a.hits||b.rows.length-a.rows.length||(b.s?.attempted||'').localeCompare(a.s?.attempted||''));
  const date=new Date(data.stamp).toLocaleString(T('tr-TR','en-GB'),{day:'numeric',month:'short',hour:'2-digit',minute:'2-digit'});
  dlg.innerHTML=`<div class="view10 radar12">${header}
   <div class="top12"><small>Wikimedia Commons · ${date} · ${loading?T('Kontrol ediliyor','Checking'):online?T('Demo kopyası','Demo snapshot'):T('Kayıtlı rapor','Saved feed')}</small>
   <select id="city12" aria-label="${T('Şehir','City')}"><option value="">${T('Tüm şehirler','All cities')} (${cities.length})</option>${cities.map(c=>`<option ${city===c?'selected':''}>${esc(c)}</option>`).join('')}</select></div>
   <div class="stats12">${[[`${count}<small> / ${total}</small>`,T('Tarama denemesi','Sites attempted')],[photos.length,T('Aday fotoğraf','Candidates')],[scanned,T('Görüntü analizi','Images analyzed')],[hits,T('Saf izi','Row cues')]].map(([value,label])=>`<div><strong>${value}</strong>${label}</div>`).join('')}</div>
   <p>${T('Aynı karede filtresi hem saf hem mihrap izi bulunan fotoğrafları olan camileri gösterir. Yön için cami kimliği ve çekim açısı ayrıca doğrulanır.','Both in frame selects mosques with row and mihrab cues in the same image. Bearings require separate identity and camera checks.')}</p>
   <div class="tabs10">${flags.map(([id,name])=>el('radarFilter:'+id,name,filter===id?'sel':'')).join('')}</div>
   <div class="list12">${visible.slice(0,limit).map(({p,i,s,rows,hits,niches,city})=>{
    const state=!s?T('Sırada','Queued'):rows.length?rows.length+' '+T('aday','candidates'):s.failed?T('Eksik yanıt','Incomplete'):T('Aday bulunamadı','No match');
    return el('radarOpen:'+i,`<span><b>${esc(p.n)}</b><small>${esc(city)}${identity35(s?.key)}${s?.checked?' · '+esc(s.checked.slice(0,10)):''}${rows.length&&(s?.failed||s?.missed)?T(' · Kısmi',' · Partial'):''}</small></span><span>${state}${hits||niches?`<small>${[hits&&hits+' '+T('saf izi','row cues'),niches&&niches+' '+T('mihrap izi','mihrab cues')].filter(Boolean).join(' · ')}</small>`:''}</span>${ic('radarArrow',16)}`)
   }).join('')||`<p>${T('Bu filtrede kayıt yok.','No matching records.')}</p>`}</div>
   ${visible.length>limit?el('radarMore',T('Daha fazla göster','Show more'),'more12'):''}
   <small>${T('Bu rapor toplu taramayı gösterir. İstanbul’daki 8 cami ayrı bir haftalık listede izleniyor.','Batch report only. Eight Istanbul mosques are tracked separately each week.')}</small></div>`;
  $('#city12').onchange=e=>{city=e.target.value;limit=12;draw()}
 }
 dlg.addEventListener('click',e=>{
  if(modal!=='radar12')return;
  const [a,id]=e.target.closest('[data-a]')?.dataset.a.split(':')||[];
  if(a==='radarFilter'){filter=id;limit=12;draw()}
  if(a==='radarMore'){limit+=20;draw()}
  if(a==='radarOpen'&&id.startsWith('remote')){
   const key=id.slice(6).replace('_',':'),cell=data.records.get(key)?.place37?.[2];
   const control=e.target.closest('button');control.disabled=true;
   Geo30.locate37(cell,key).then(i=>{
    if(!control.isConnected||!dlg.open||modal!=='radar12')return;
    dlg.close();moveTo(i);if(places[i].aux){if(rows(places[i]).length)orbitUI.preview37()}else startLab(places[i],3)
   }).catch(()=>{control.disabled=false;toast(T('Bölge yüklenemedi.','Could not load area.'))});
   return
  }
  if(a==='radarOpen'&&places[+id]){
   dlg.close();moveTo(+id);const p=places[+id];if(p.aux){if(rows(p).length)orbitUI.preview37()}else startLab(p,3)
  }
 });
 dlg.addEventListener('close',()=>{if(!dlg.open&&/-tarama$/.test(location.hash))history.replaceState({},'',location.pathname+location.search+hash5(selectedPlace()))});
 return {show,rows,eligible,attach,apply,refresh,cue,note,stop,load}
})();
