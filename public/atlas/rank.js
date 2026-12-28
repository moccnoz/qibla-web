const core8=[745044,323786,311046,750269,747712,306571,304797,2643743,2988507,5128581,2950159,360630,3191281,1850147];
const percent8=n=>Number.isFinite(n)?T('%','')+n.toFixed(1).replace('.',T(',','.'))+T('','%'):'—';
const deg8=n=>Number.isFinite(n)?format(n):'—';
const cityCountry8=p=>(english?en5:tr5).of(p.cc);
const unit8=(title,values,current)=>`<select aria-label="${title}">${values.map(([value,label])=>`<option value="${esc(value)}" ${current===value?'selected':''}>${esc(label)}</option>`).join('')}</select>`;
const summary8=(rows,t)=>{
 const s=stats6(rows,t);
 const packaged=rows.reduce((sum,r)=>sum+Number(r.p?bundled8.has(dbKey(r.p)):r.dataset==='atlas'),0);
 return {...s,packaged,extra:rows.length-packaged,total:rows.length,outside:s.n-s.inside,avg:s.n?rows.reduce((sum,r)=>sum+(r.deg??0),0)/s.n:null}
};
function rankings8(cities,r,t,min,sort){
 const ranked=[],small=[];
 const collator=new Intl.Collator(english?'en':'tr');
 for(const city of cities){
  const rows=area6(city,r),entry={city,rows,...summary8(rows,t)};
  (entry.n>=min?ranked:small).push(entry)
 }
 const score=e=>({median:-e.median,n:e.n,avg:-e.avg,rate:e.rate})[sort];
 const tie=(x,y)=>y.n-x.n||collator.compare(name6(x.city),name6(y.city))||x.city.id-y.city.id;
 ranked.sort((x,y)=>score(y)-score(x)||tie(x,y));
 ranked.forEach((entry,i)=>entry.rank=i&&score(ranked[i-1])===score(entry)?ranked[i-1].rank:i+1);
 return {ranked,small:small.sort(tie)}
}
let board8=null,globalReady8=false,globalError8=false;
const coverage8=s=>T(s.packaged+' paket kaydı · '+s.extra+' ek kayıt',s.packaged+' bundled · '+s.extra+' additional');
const texts8=()=>[T('Şehir sıralaması','City rankings'),T('Rapor ve paylaşım','Reports & sharing'),T('Yüklü örnekler, şehirlerin tüm camilerini temsil etmez. Bina ekseni içerideki saf yönünü doğrulamaz.','Samples do not represent entire cities. The exterior axis cannot establish indoor prayer direction.')];
function newBoard8(){
 const list=read('cities8',[]);
 const more=Array.isArray(list)?list.filter(Number.isSafeInteger).slice(-40):[];
 return {r:5000,t:tol,min:10,sort:'rate',extra:more,cc:'',chosen:null,notes:{},scan:null,query:''}
}
function boardCities8(v){
 return [...new Set([...core8,...v.extra,...snapshot6().map(o=>o.id)])].map(id=>ids6.get(id)).filter(Boolean)
}
function showBoard8(state){
 Turkey20.start();
 hideMenus();modal='leader';dlg.classList.remove('review','report8');dlg.classList.add('board8');
 board8=state||newBoard8();
 if(!dlg.open)dlg.showModal();
 drawBoard8();dlg.scrollTop=0
}
function ready8(){
 if(!dlg.open)return;
 if(board8)drawBoard8();
 if(report8)drawReport8()
}
function drawBoard8(){
 const v=board8;
 if(!v)return;
 const cities=boardCities8(v),cc=[...new Set(cities.map(c=>c.cc))].sort();
 const loading=!cities5.length||!globalReady8||Turkey20.pending();
 dlg.innerHTML=`<div class="shell6">
 <div class="heading6"><h2>${texts8()[0]}</h2>${ib('close','x',T('Kapat','Close'))}</div>
 ${loading?`<div class="waiting8">${noCities6?T('Şehir dizini açılamadı.','City index unavailable.')+el('rank:reload',T('Tekrar dene','Retry')):T('Veriler yükleniyor…','Loading data…')}</div>`:`
 <div class="filters8">
 <div class="lookup8"><label class="find6">${ic('search',18)}<input aria-label="${T('Şehir ekle','Add city')}" placeholder="${T('Şehir ara veya ekle','Find or add a city')}" autocomplete="off"></label><div class="hits8" hidden></div></div>
 ${unit8(T('Ülke','Country'),[['',T('Tüm ülkeler','All countries')],...cc.map(c=>[c,cityCountry8({cc:c})])],v.cc)}
 ${unit8(T('Sıralama ölçütü','Sort by'),[['rate',T('Tolerans içi oran','Within tolerance')],['median',T('Medyan sapma','Median offset')],['avg',T('Ortalama sapma','Mean offset')],['n',T('Ölçüm sayısı','Measured count')]],v.sort)}</div>
 <div class="settings8"><div class="switch6">${[1000,3000,5000].map(r=>`<button data-a="rank:rad:${r}" aria-pressed="${v.r===r}">${r/1000} km</button>`).join('')}</div>
 ${unit8(T('En az ölçüm','Minimum sample'),[5,10,20,50].map(n=>[n,T('En az '+n+' ölçüm','At least '+n)]),v.min)}
 <label><output>±${v.t}°</output><input type="range" min="1" max="45" value="${v.t}" aria-label="${T('Tolerans','Tolerance')}"></label></div>
 <div class="rankSummary8"></div><div class="rankRows8"></div>
 <div class="rankFoot8"><span>${texts8()[2]} ${T('Her merkez için aynı yarıçap kullanılır.','All centers share the same radius.')}</span>${el('rank:csv',ic('save8',16)+' CSV')}</div>`}</div>`;
 if(loading)return;
 const [country,sort,min]=$$('.board8 select');
 country.onchange=()=>{v.cc=country.value;v.chosen=null;table8()};
 sort.onchange=()=>{v.sort=sort.value;table8()};
 min.onchange=()=>{v.min=+min.value;table8()};
 const slider=$('.settings8 input');slider.oninput=()=>{v.t=+slider.value;$('.settings8 output').textContent='±'+v.t+'°';table8()};
 const input=$('.lookup8 input'),suggestions=$('.hits8');
 input.onfocus=input.oninput=()=>{
  const q=input.value.trim(),matches=q?match6(q).slice(0,8):cities;
  suggestions.innerHTML=matches.map(c=>el('rank:add:'+c.id,`<span>${esc(name6(c))}<small>${esc(cityCountry8(c))}</small></span>${ic(cities.includes(c)?'next':'plus',17)}`,'item7')).join('')||`<p>${T('Eşleşme yok','No matches')}</p>`;
  suggestions.hidden=false
 };
 input.onkeydown=e=>{
  if(e.key==='ArrowDown'&&!suggestions.hidden){e.preventDefault();suggestions.querySelector('button')?.focus()}
  if(e.key==='Escape'&&!suggestions.hidden){e.preventDefault();suggestions.hidden=true}
  if(e.key==='Enter'&&!e.isComposing&&!suggestions.hidden)suggestions.querySelector('button')?.click()
 };
 $('.lookup8').onfocusout=e=>{if(e.relatedTarget&&!e.currentTarget.contains(e.relatedTarget))suggestions.hidden=true};
 dlg.onpointerdown=e=>{if(!e.target.closest('.lookup8'))suggestions.hidden=true};
 table8()
}
function table8(){
 const v=board8,cache=snapshot6();
 const {ranked,small}=rankings8(boardCities8(v).filter(c=>!v.cc||v.cc===c.cc),v.r,v.t,v.min,v.sort);
 v.entries=[...ranked,...small];
 const avg=v.sort==='avg',sortLabel=avg?T('Ortalama','Mean'):T('Medyan','Median');
 $('.rankSummary8').innerHTML=`<span>${globalError8?T('Ek veriler alınamadı · ','Extra data unavailable · '):''}${ranked.length} ${T('şehir sıralandı','cities ranked')} · ${small.length} ${T('eşik altında','below threshold')}</span><span>${T('Ölçülen','Measured')}</span><span>${sortLabel}</span><span>${inTol()}</span>`;
 const row=x=>{
  const p=x.city,id=p.id,open=v.chosen===id;
  const badges=v.notes[id]||cacheNote6(p,v.r,cache);
  return `<div class="rankOne8 ${open?'expanded8':''}" id="place8-${id}">
  <button class="rankBtn8" data-a="rank:show:${id}" aria-expanded="${open}"><span class="cityName8"><em>${x.rank||'–'}</em><span>${esc(name6(p))}<small>${esc(cityCountry8(p))}</small></span></span>
  <span><small>${T('Ölçülen','Measured')}</small>${x.n}</span><span><small>${sortLabel}</small>${deg8(avg?x.avg:x.median)}</span>
  <span class="rate8"><i><u style="width:${x.rate??0}%"></u></i><b>${percent8(x.rate)}</b>${ic('down',16)}</span></button>
  ${open?`<div class="rankInfo8">
   <div>${x.n?`${x.inside} ${inTol().toLowerCase()} · ${x.outside} ${outTol().toLowerCase()} · ${x.unknown} ${T('eksensiz','no axis')}`:T('Ölçülebilir bina yok. Çevrimiçi taramayı deneyebilirsin.','No measured buildings. Try scanning online.')}
    <small>${coverage8(x)}</small>
    ${badges?`<small role="status">${esc(badges)}</small>`:''}</div>
   <div>${el('rank:scan:'+id,v.scan?.id===id?T('Durdur','Stop'):ic('world',15)+T('Tara','Scan'))}${el('rank:compare:'+id,ic('compare',15)+T('Karşılaştır','Compare'))}${x.total?el('rank:report:'+id,ic('report8',15)+T('Rapor','Report')):''}${el('rank:map:'+id,ic('map',16),'',T('Haritada aç','Map'))}</div>
   </div>`:''}</div>`
 };
 $('.rankRows8').innerHTML=ranked.map(row).join('')+(small.length?`<div class="low8">${T('Sıralama dışında','Unranked')} · ${v.min} ${T('ölçümden az','or more required')}</div>`+small.map(row).join(''):'')
}
function focus8(id){
 const row=$('#place8-'+id);
 row?.scrollIntoView({block:'nearest'});row?.querySelector('button')?.focus({preventScroll:true})
}
function stopRank8(){
 const v=board8;if(!v?.scan)return;
 v.scan.ctrl.abort();delete v.notes[v.scan.id];v.scan=null
}
function exitBoard8(){
 stopRank8();board8=null;dlg.onpointerdown=null;dlg.classList.remove('board8')
}
async function scanRank8(id){
 const v=board8,stop=v.scan?.id===id;
 stopRank8();if(stop){table8();return}
 const ctrl=new AbortController();
 v.scan={id,ctrl};v.notes[id]=T('Taranıyor…','Scanning…');table8();
 let label;
 try{label=await loadArea6(ids6.get(id),v.r,ctrl.signal)}
 catch{label=T('Servise ulaşılamadı. Kayıtlı örnekler korunuyor.','Service unavailable. Local sample retained.')}
 if(v!==board8||ctrl.signal.aborted)return;
 v.scan=null;v.notes[id]=label;table8();if(v.chosen===id)focus8(id)
}
document.addEventListener('click',e=>{
 const [a,k,n]=e.target.closest('[data-a]')?.dataset.a.split(':')||[],v=board8,id=+n;
 if(a!=='rank'||!v)return;
 if(k==='reload')return location.reload();
 if(k==='show'){v.chosen=v.chosen===id?null:id;table8();focus8(id)}
 if(k==='add'){
  if(!core8.includes(id)){v.extra=[...v.extra.filter(x=>x!==id),id].slice(-40);write('cities8',v.extra)}
  v.cc='';v.chosen=id;drawBoard8();focus8(id)
 }
 if(k==='rad'){stopRank8();v.r=id;v.notes={};drawBoard8();if(v.chosen)focus8(v.chosen)}
 if(k==='compare'){
  const other=v.entries.find(x=>x.city.id!==id)?.city.id||(id===745044?323786:745044);
  exitBoard8();modal='compare';compare6();view6.centers=[id,other];view6.t=v.t;view6.r=v.r;draw6()
 }
 if(k==='map'){if(orbitUI.active)orbitUI.flip(false);moveTo(add5(ids6.get(id)))}
 if(k==='scan')scanRank8(id);
 if(k==='report'){exitBoard8();showReport8('city',v)}
 if(k==='csv'){
  const data=v.entries.map(x=>[x.rank??'',x.city.id,name6(x.city),x.city.cc,v.r,v.t,v.min,v.sort,x.n,x.inside,x.outside,x.unknown,x.packaged,x.extra,x.rate?.toFixed(3),x.median?.toFixed(3),x.avg?.toFixed(3),'OpenStreetMap contributors ODbL / GeoNames CC BY']);
  csv8('qible-cities',[['rank','geonames_id','city','country','radius_m','tolerance_deg','minimum_n','sort','measured','inside','outside','unknown','bundled','additional','percent','median_deg','mean_deg','source'],...data])
 }
});
dlg.addEventListener('close',()=>{
 if(dlg.open)return;
 if(board8)exitBoard8();
 if(report8)exitReport8();
 if(/-(siralama|rapor)$/.test(location.hash))history.replaceState({},'',location.pathname+location.search+location.hash.replace(/-(siralama|rapor)$/,''))
})
