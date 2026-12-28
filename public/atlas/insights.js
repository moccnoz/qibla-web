const cutoffs7=[1453,1601,1801,1923,1951,2001,Infinity];
const era7=y=>cutoffs7.findIndex(end=>y<end);
const eraLabel7=()=>[T('1453 öncesi','Before 1453'),'1453–1600','1601–1800','1801–1922','1923–1950','1951–2000','2001+',T('Birden çok tarih','Multiple dates'),T('Tarih yok','Undated')];
function year7(value){
 const raw=String(value??'').trim();
 const y=raw.match(/^(?:ca\.?\s*|~)?(\d{3,4})(?:-\d{2}(?:-\d{2})?)?$/i)||raw.match(/^\d{1,2}\.\d{1,2}\.(\d{3,4})$/);
 if(!y||+y[1]<1||+y[1]>new Date().getFullYear())return null;
 return +y[1]
}
function time7(p){
 const ts=p.tags,docs=dates7[ts.wikidata]||[],source=docs.filter(a=>a[0]==='P571');
 const yearSet=new Set(source.filter(a=>a[2]>=9).map(a=>a[1]));
 if(!source.length&&year7(p.wiki?.year))yearSet.add(year7(p.wiki.year));
 const osm=[ts.start_date,ts['building:start_date']].filter(Boolean);
 for(const value of osm)if(year7(value))yearSet.add(year7(value));
 const years=[...yearSet].sort((a,b)=>a-b);
 const vague=source.some(a=>a[2]<9)||osm.some(x=>!year7(x)||/^(ca|~)/i.test(x));
 const year=years.length===1&&!vague?years[0]:null;
 const open=docs.filter(a=>a[0]==='P1619'&&a[2]>=9).map(a=>a[1]);
 const parts=[...new Set([...years,...osm.filter(x=>!year7(x)||/^(ca|~)/i.test(x)),...(source.some(a=>a[2]<9)?[T('Yüzyıl hassasiyeti','Century precision')]:[])])];
 return {year,group:year?era7(year):parts.length?7:8,label:parts.join(' / '),open:open.join(' / '),ref:[source.length||p.wiki?.year?'Wikidata':'',osm.length?'OSM':''].filter(Boolean).join(' · ')}
}
const sectors7=[[0,5],[5,10],[10,15],[15,30],[30,45],[45,90]];
function sample7(scope){
 const frame=scope==='frame'?new Set(inFrame()):null;
 const rows=[];
 places.forEach((p,i)=>{
  if(p.city||p.tags['tower:type']==='minaret'||(frame&&!frame.has(p))||scope==='istanbul'&&p.foreign)return;
  const deg=p.aux||!Number.isFinite(p.baseAxis)?null:Math.abs(Optics.ax(p.baseAxis-p.q));
  rows.push({p,i,deg,date:time7(p),sector:deg===null?6:sectors7.findIndex(([,max])=>deg<=max),proof:resultFor(p).kind})
 });
 return rows
}
let info7=null;
function openInfo7(mode){
 hideMenus();modal='insights';dlg.classList.remove('review');dlg.classList.add('insights7');
 info7={mode,scope:'all',group:-1,limit:12,query:'',t:tol};
 drawInfo7();
 if(!dlg.open)dlg.showModal();dlg.scrollTop=0
}
function updateInfo7(){
 if(!info7||!$('.insights7 .zone7'))return;
 const v=info7,rows=sample7(v.scope),history=v.mode==='history',queue=v.mode==='proof';
 const groups=history?eraLabel7():queue?[T('Kanıt bekliyor','Awaiting evidence'),T('İnceleme gerekli','Needs review'),T('Ölçüm var','Measured')]:[...sectors7.map(([a,b])=>a+'–'+b+'°'),T('Ekseni yok','No axis')];
 if(history)groups[7]=T('Belirsiz / çoklu','Uncertain / multiple');
 const index=r=>history?r.date.group:queue?r.proof==='empty'?0:['unknown','conflict','boundary'].includes(r.proof)?1:2:r.sector;
 const buckets=groups.map((label,i)=>({label,list:rows.filter(r=>index(r)===i)}));
 const a=v.group<0?rows:buckets[v.group].list,stats=stats6(a,v.t);
 const stat=(name,n)=>`<div><small>${name}</small><strong>${n}</strong></div>`;
 const pct=stats.rate===null?'—':T('%','')+stats.rate.toFixed(1).replace('.',T(',','.'))+T('','%');
 const peak=Math.max(1,...buckets.map(b=>b.list.length));
 const graph=buckets.map(({label,list},i)=>{
  const s=stats6(list,v.t),max=history?Math.max(list.length,1):peak;
  return `<button data-a="ins:group:${i}" aria-pressed="${v.group===i}" ${list.length?'':'disabled'}><span>${label}</span>
  <i><u style="width:${100*s.inside/max}%"></u><u style="width:${100*(s.n-s.inside)/max}%"></u><u style="width:${100*s.unknown/max}%"></u></i><b>${list.length}</b></button>`
 }).join('');
 const note=history?T('Kuruluş ve yapı tarihleri farklı evreleri anlatabilir. Bugünkü bina ekseni, geçmişteki saf yönünü göstermez.','Building dates can refer to different phases. Current geometry cannot establish historic prayer direction.'):queue?T('Burada yalnızca cihazda kaydedilmiş saf ölçümleri sayılır. Bulunan görseller inceleme bekler.','Only saved row readings are counted. Images require review.'):T('Örneklem yüklü OSM kayıtlarıyla sınırlı. Oranlar ölçülebilen dış eksenlere aittir.','Loaded OSM sample only. Percentages use measurable exterior axes.');
 const count=history?a.filter(r=>r.date.year).length:queue?a.filter(r=>r.proof!=='empty').length:stats.n;
 const label=history?T('Tek yıl bilgisi','Single year'):queue?T('Kayıtlı saf','Row records'):T('Ölçülen yapı','Measured');
 v.items=[...a].sort((x,y)=>history?(x.date.year||Infinity)-(y.date.year||Infinity):queue?x.i-y.i:(y.deg??-1)-(x.deg??-1));
 $('.zone7').innerHTML=`<div class="figures7">${stat(T('Seçili kayıt','Selected'),a.length)}${stat(label,(history||queue)?count+'<em> / '+a.length+'</em>':count)}${stat(T('Medyan sapma','Median offset'),stats.n?format(stats.median):'—')}${stat(inTol(),pct)}</div>
 <div class="body7"><section class="bars7"><header class="title7">${history?T('Dönem içi oranlar','Share per period'):queue?T('Saf kayıtları','Prayer row records'):T('Bina sapması','Exterior offset')}${el('ins:group:-1',T('Tümü','All')+' · '+rows.length)}</header>${graph}
 <div class="keys6"><span>${inTol()}</span><span>${outTol()}</span><span>${T('Ekseni yok','No axis')}</span></div>
 <p>${note}</p>${queue?'<div class="batch7"></div>':''}${history?'<small>OpenStreetMap · Wikidata P571</small>':''}</section>
 <section class="list7"><header class="title7">${v.group===-1?T('Kayıtlar','Records'):groups[v.group]}${el('ins:export',ic('share',15)+' CSV')}</header>
 <label class="find6">${ic('search',18)}<input aria-label="${T('Kayıtlarda ara','Search records')}" value="${esc(v.query)}" placeholder="${T('Cami veya şehir ara','Search mosques or cities')}"></label><div class="items7"></div></section></div>`;
 const search=$('.list7 input');search.oninput=()=>{v.query=search.value;v.limit=12;list7();$('.items7').scrollTop=0};
 list7();if(queue){batchUI7();feed9.start()}
}
function list7(){
 const v=info7,k=normalize6(v.query);
 v.shown=v.items.filter(r=>!k||normalize6(r.p.n+' '+loc5(r.p)+' '+r.date.label).includes(k));
 $('.items7').innerHTML=v.shown.slice(0,v.limit).map(({p,i,deg,date,proof})=>{
  const text=v.mode==='history'?[date.label,date.ref].filter(Boolean).join(' · '):v.mode==='proof'?(feed9.rows(p).length?feed9.rows(p).length+T(' aday · ',' candidates · '):'')+stateLabel(proof):loc5(p);
  return el('ins:item:'+i,`<span>${esc(p.n)}<small>${esc(text||loc5(p))}</small></span><b class="${deg===null?'':deg<=v.t?'fit7':'off7'}">${deg===null?'—':format(deg)}</b>${ic('next',14)}`,'item7')
 }).join('')+(!v.shown.length?`<p>${T('Bu seçimde kayıt bulunamadı.','No records here.')}</p>`:v.shown.length>v.limit?el('ins:more',T('Daha fazla','Show more')+' · '+(v.shown.length-v.limit),'more6'):'')
}
function drawInfo7(){
 const v=info7;
 dlg.innerHTML=`<div class="shell6"><div class="heading6"><h2>${T('Atlas analizi','Atlas insights')}</h2>${ib('close','x',T('Kapat','Close'))}</div>
 <div class="tools7"><div class="switch6">${[['lab',T('Dağılım','Distribution')],['history',T('Tarih','History')],['proof',T('İç kanıt','Evidence')]].map(([key,t])=>`<button data-a="ins:mode:${key}" aria-pressed="${v.mode===key}">${t}</button>`).join('')}</div>
 <select aria-label="${T('Veri kapsamı','Scope')}">${[['all',T('Tüm atlas','Atlas')],['istanbul','İstanbul'],['frame',T('Harita alanı','Map view')]].map(([k,t])=>`<option value="${k}" ${v.scope===k?'selected':''}>${t}</option>`).join('')}</select>
 <label>±<output>${v.t}°</output><input type="range" aria-label="${T('Tolerans','Tolerance')}" min="1" max="45" value="${v.t}"></label></div><div class="zone7"></div></div>`;
 $('.tools7 select').onchange=e=>{v.scope=e.target.value;v.group=-1;v.query='';v.limit=12;updateInfo7()};
 $('.tools7 input').oninput=e=>{v.t=+e.target.value;$('.tools7 output').textContent=v.t+'°';updateInfo7()};updateInfo7()
}
function export7(){
 const v=info7;
 const quote=t=>'"'+String(t??'').replace(/^(?=\s*[=+\-@])/,"'").replaceAll('"','""')+'"';
 const rows=[['osm','name','location','start_dates','date_sources','qibla_deg','exterior_offset_deg','tolerance_deg','row_evidence','license'],...v.shown.map(({p,date,deg,proof})=>[dbKey(p),p.n,loc5(p),date.label,date.ref,p.q.toFixed(3),deg?.toFixed(3),v.t,proof,'OpenStreetMap contributors ODbL / Wikidata CC0'])];
 const a=document.createElement('a');a.download='qible-'+v.mode+'.csv';a.href=URL.createObjectURL(new Blob(['\ufeff'+rows.map(row=>row.map(quote).join(',')).join('\r\n')],{type:'text/csv'}));a.click();setTimeout(()=>URL.revokeObjectURL(a.href),2000)
}
document.addEventListener('click',e=>{
 const [a,k,n]=e.target.closest('[data-a]')?.dataset.a.split(':')||[],v=info7;if(a!=='ins'||!v)return;
 if(k==='scan')return batch7();
 if(k==='sync')return feed9.start(true);
 if(k==='mode'){v.job?.abort();v.mode=n;v.group=-1;v.query='';v.limit=12;drawInfo7()}
 if(k==='group'){v.group=v.group===+n?-1:+n;v.limit=12;v.query='';updateInfo7()}
 if(k==='more'){v.limit+=24;list7()}
 if(k==='export')export7();
 if(k==='item'){
  const mode=v.mode;if(orbitUI.active)orbitUI.flip(false);
  moveTo(+n);
  if(mode==='proof'&&!places[+n].aux)startLab(places[+n],3)
 }
});
dlg.addEventListener('close',()=>{
 if(dlg.open)return;
 info7?.job?.abort();info7=null;dlg.classList.remove('insights7');
 if(/-(tarih|analiz|kanit|pusula)$/.test(location.hash))history.replaceState({},'',location.pathname+location.search+location.hash.replace(/-(tarih|analiz|kanit|pusula)$/,''))
});
const pilots7=Evidence9.sites.map(m=>m[0]-1);
function batchUI7(){
 const pane=$('.batch7'),v=info7;if(!pane||!v)return;
 const memo=read('commons5',{});
 const data=feed9.data;
 pane.innerHTML=`<div class="title7">${T('Otomatik tarama','Automatic scan')}${ib('ins:sync','sync9',T('Raporu yenile','Refresh feed'))}</div>
 <div class="summary9"><strong>${data?.count??'–'}</strong><span>${T('görsel adayı · 8 cami','image candidates · 8 mosques')}<small>${feed9.summary()}</small></span></div>
 <div class="eight9">${pilots7.map(i=>{
  const p=places[i],cache=memo[dbKey(p)],fresh=cache&&Date.now()-cache.at<86400000;
  const stats=data?.stats.get(dbKey(p)),imgs=feed9.rows(p);
  const count=new Set([...imgs,...(fresh?cache.rows:[])].map(o=>o.hash||o.url)).size;
  const status=v.progress?.[i]||(stats||fresh?(stats?.missing?T('Kısmi · ','Partial · '):!stats&&cache?.failed&&fresh?T('Yerel · ','Local · '):'')+count:'—');
  return el('ins:item:'+i,`<span>${esc(p.n)}</span><b>${esc(status)}</b>${ic('next',14)}`,'item7')
 }).join('')}</div>${el('ins:scan',ic(v.job?'x':'scan',17)+(v.job?T('Taramayı durdur','Stop scan'):T('Şimdi tara','Scan now')),'run7')}
 <p role="status">${v.message||T('Wikimedia Commons · Adayları incelemek için camiyi seç. Kısmi taramada bazı sorgular yanıtsız kaldı.','Wikimedia Commons · Select a site to review candidates. Partial scans have unanswered requests.')}</p>`
}
async function batch7(){
 const v=info7;
 if(v.job){v.job.abort();return}
 const job=v.job=new AbortController();v.progress={};let added=0,errors=0;
 try{
  for(const i of pilots7){
   if(job.signal.aborted||!dlg.open)break;
   const p=places[i],memo=read('commons5',{})[dbKey(p)];
   if(memo&&Date.now()-memo.at<(memo.failed?900000:86400000)){
    v.progress[i]=(memo.failed?T('Kısmi','Partial'):T('Kayıtlı','Cached'))+' · '+memo.rows.length;if(memo.failed)errors++;continue
   }
   v.message=p.n;v.progress[i]=T('Taranıyor','Scanning');batchUI7();
   const prior=[...(sourcesByIndex[i]||[]),...p.interior,...feed9.rows(p),...(memo?.rows||[])];
   const {add,failed,total}=await photos7(p,i,prior,job.signal);
   if(failed)errors++;
   added+=add.length;
   v.progress[i]=failed===total?T('Erişilemedi','Unavailable'):(failed?T('Kısmi','Partial'):T('Yeni','New'))+' · '+add.length;
   batchUI7();
   if(i!==pilots7.at(-1))await new Promise(resolve=>setTimeout(resolve,1200))
  }
 }catch{if(!job.signal.aborted)errors++}
 finally{
  v.job=null;
  if(job.signal.aborted)v.progress={};
  v.message=(job.signal.aborted?T('Durduruldu · ','Stopped · '):'')+added+T(' yeni aday',' new candidates')+(errors?' · '+errors+T(' eksik tarama',' incomplete scans'):'');
  if(v===info7&&dlg.open)batchUI7()
 }
}
