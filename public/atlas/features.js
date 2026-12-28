
paths.tools='M4 4h6v6H4zM14 4h6v6h-6zM4 14h6v6H4zM14 17h6m-3-3v6';
const featureState={heat:false,satellite:false};
function inFrame(all=true){
 const base=[];
 pins28.each(places,cx,cy,W/(2*S),H/(2*S),p=>{if(!p.city&&!p.duplicate20&&Math.abs(p.x-cx)*S<W/2&&Math.abs(p.y-cy)*S<H/2)base.push(p)});
 return all?Turkey20.frame(base):base
}
function tools5(){
 hideMenus();modal='tools5';dlg.classList.remove('review');
 const entries=[
  ['center33','layers','Tarama merkezi','Scan center'],['trust33','analysis','Kanıt düzeyi','Evidence level'],
  ['nearest67','route67',Routes67.nearest(),Routes67.nearest()],['geo','center','Konumum','My location'],['satellite','layers','Uydu görünümü','Satellite view'],['heat','angle','Sapma yoğunluğu','Deviation map'],['compass','compass','Canlı pusula','Live compass'],
  ['malls30','building','AVM mescitleri','Mall prayer rooms'],['turkey20','map','Türkiye envanteri','Türkiye inventory'],['totals','world','Cami sayıları','Mosque counts'],['compare','compare','Çevre karşılaştır','Compare areas'],['history','building','Tarihsel analiz','History'],['leader','analysis','Şehir sıralaması','City rankings'],['lab','scan','İstatistikler','Insights'],
  ['photos28','photo','İç ve dış görseller','Interior & exterior'],['radar','scan','Küresel tarama','Global scan'],['vision10','photo','Görüntü analizi','Image analysis'],['classic','map','Tüm araçlar','All tools'],['export','share','Rapor ve paylaşım','Reports & sharing']
 ];
 dlg.innerHTML=`<div class="dialogbody"><div class="row"><h2>${T('Araçlar','Tools')}</h2>${ib('close','x',T('Kapat','Close'))}</div><div class="toolset5">${entries.map(([key,img,t,e])=>el('feature:'+key,ic(img,20)+T(t,e)+(featureState[key]?' ✓':''),'')).join('')}</div><div class="toolfoot5">${T('Görünür alandaki kayıtlar','In view')} · ${inFrame().length}</div><div class="toolset5">${['CSV','GeoJSON'].map(ext=>el('feature:'+ext,ic('share',17)+ext,'')).join('')}</div></div>`;
 dlg.showModal()
}
async function areaExport(ext){
 if(!await Turkey20.start()){toast(T('Dizin yüklenemedi','Index unavailable'));return}
 const list=inFrame();if(!list.length){toast(T('Görünür kayıt yok.','No visible records.'));return}
 const rows=list.map(p=>({id:dbKey(p),name:p.n,location:loc5(p),lat:p.lat,lon:p.lng,qibla:p.q,axis:p.aux?null:Optics.wrap(p.q+sign(p)),deviation:p.aux?null:p.delta,tolerance:tol,rows:p.unknown?'unknown':resultFor(p).kind,source:Turkey20.provenance(p)}));
 const csv=s=>{let v=String(s??'');if(typeof s==='string'&&/^\s*[=+\-@\t\r]/.test(v))v="'"+v;return '"'+v.replaceAll('"','""')+'"'};
 const body=ext==='CSV'?'\uFEFF'+[Object.keys(rows[0]),...rows.map(Object.values)].map(r=>r.map(csv).join(',')).join('\r\n'):JSON.stringify({type:'FeatureCollection',features:rows.map((properties,i)=>({type:'Feature',properties,geometry:list[i].poly?.length>=4?{type:'Polygon',coordinates:[list[i].poly.map(([y,x])=>[x,y])]}:{type:'Point',coordinates:[properties.lon,properties.lat]}}))});
 const a=document.createElement('a');a.download='qible.'+ext.toLowerCase();a.href=URL.createObjectURL(new Blob([body],{type:ext==='CSV'?'text/csv':'application/geo+json'}));a.click();setTimeout(()=>URL.revokeObjectURL(a.href),3000)
}
function heat5(){
 let pane=$('#heat5');
 if(!pane){pane=document.createElement('canvas');pane.id='heat5';grid.after(pane)}
 pane.hidden=!featureState.heat;
 if(pane.hidden)return;
 if(pane.width!==W||pane.height!==H){pane.width=W;pane.height=H}
 const ctx=pane.getContext('2d');ctx.clearRect(0,0,W,H);
 for(const p of inFrame(false).filter(p=>!p.aux&&p.delta>tol)){
  const [x,y]=position(p.x,p.y),r=Math.max(24,Math.min(86,S*.17));
  const g=ctx.createRadialGradient(x,y,0,x,y,r);g.addColorStop(0,`rgba(253,75,36,${Math.min(.65,.25+p.delta/100)})`);g.addColorStop(1,'rgba(248,93,29,0)');ctx.fillStyle=g;ctx.fillRect(x-r,y-r,2*r,2*r)
 }
}
document.addEventListener('click',e=>{
 const [a,k]=e.target.closest('[data-a]')?.dataset.a.split(':')||[];
 if(a==='tools5')return tools5();
 if(a==='cut5'){dlg.close();orbitUI.flip(true,true);return}
 if(a!=='feature')return;
 if(k==='nearest67')return Routes67.open(true);
 if(k==='center33')return Center33.scans();
 if(k==='add33')return Center33.form('new');
 if(k==='reports33')return Center33.reports();
 if(k==='trust33')return Center33.trust();
 if(k==='malls30')return Malls30.show();
 if(k==='turkey20')return Turkey20.open();
 if(k==='photos28')return gallery28();
 if(k==='radar')return radar12.show();
 if(k==='vision10')return inspection10.show('ist');
 if(k==='leader')return showBoard8();
 if(k==='export')return showReport8();
 if(k==='compass')return compass7();
 if(['history','lab','proof'].includes(k))return openInfo7(k);
 if(k==='totals')return openModal('compare');
 if(k==='compare')return compare6();
 if(k==='CSV'||k==='GeoJSON')return areaExport(k);
 dlg.close();
 if(k in featureState){
  featureState[k]=!featureState[k];map.classList.toggle('sat5',featureState.satellite);
  if(orbitUI.active)orbitUI.flip(false);
  if(k==='heat'&&featureState.heat)toast(T('Turuncu alanlar toleransı aşan bina eksenlerini gösterir.','Orange marks building axes beyond tolerance.'));
  paint();return
 }
 if(k==='geo'){
  const error=()=>toast(T('Konum alınamadı. İzni kontrol et.','Location unavailable. Check permission.'));
  if(!navigator.geolocation)return error();
  navigator.geolocation.getCurrentPosition(({coords:c})=>{
   const i=add5({type:'point',id:0,n:T('Konumum','My location'),lat:c.latitude,lng:c.longitude});if(i>=0){Object.assign(places[i],{lat:c.latitude,lng:c.longitude});[places[i].x,places[i].y]=xy5(c.latitude,c.longitude);calc(places[i]);moveTo(i)}else error()
  },error,{timeout:9000,maximumAge:30000});return
 }
 const p=selectedPlace();
 const params=new URLSearchParams({tool:k,lat:p.lat.toFixed(6),lon:p.lng.toFixed(6),lang:T('tr','en'),tol});
 location.assign('tools/?'+params)
});
async function gallery28(){
 hideMenus();modal='photos28';dlg.classList.remove('review');
 dlg.innerHTML=`<div class="dialogbody gallery28"><div class="row"><h2>${T('İç ve dış görseller','Interior & exterior')}</h2>${ib('close','x',T('Kapat','Close'))}</div><div id="shelf28" aria-live="polite">${T('Görseller alınıyor…','Loading images…')}</div></div>`;
 if(!dlg.open)dlg.showModal();
 dlg.scrollTop=0;
 const host=$('#shelf28');
 try{
  const offline=true,db=await (await fetch('photos29.json')).json();
  const data=db.data.map(m=>{
   const valid=k=>m[k].filter(o=>o.key===m.key&&o.kind===k&&Discovery12.safe(o));
   return {...m,interior:valid('interior'),exterior:valid('exterior')}
  });
  if(typeof Photos54!=='undefined'){
   try{
    const seed=await Photos54.snapshot();
    const joined=Photos54.combine({data},seed);Photos54.remember(joined);
    data.splice(0,data.length,...joined)
   }catch{}
  }
  const partial=!!db.partial;
  const stats=k=>data.filter(m=>m[k].length).length;
  const pairs=data.filter(m=>m.interior.length&&m.exterior.length);
  const label=k=>k==='interior'?T('İç mekan','Interior'):T('Dış cephe','Exterior');
  const card=(m,k)=>{
   const images=m[k];
   if(!images.length)return `<div><b>${label(k)}</b><span>${m.failed?T('Tarama eksik','Incomplete scan'):T('Aday bulunamadı','No candidate')}</span></div>`;
   return `<div><b>${label(k)} · ${images.length}</b>`+images.map((o,i)=>`<a href="${esc(o.url)}" target="_blank" rel="noopener noreferrer" title="${esc(o.title)}">${i===0?`<img src="${esc(o.img)}" loading="lazy" decoding="async" referrerpolicy="no-referrer" alt="${esc(o.title)}">`:''}${esc(o.by)} · ${esc(o.license)} ↗</a>`).join('')+'</div>'
  };
  host.innerHTML=`<p>Wikimedia Commons · ${data.length} ${T('cami','mosques')} · ${esc(db.date)} · ${offline?T('Kayıtlı kopya','Snapshot'):T('Tarama günlüğü','Scan log')}</p>
  <div class="counts28">${[[stats('interior'),label('interior')],[stats('exterior'),label('exterior')],[pairs.length,T('Her ikisi','Both')]].map(([v,k])=>`<div><strong>${v}</strong>${k}</div>`).join('')}</div>
  <p>${T('Görseller inceleme bekliyor. Kıble ve saf ölçümleri bu adaylardan etkilenmez.','Pending review. These candidates do not affect bearings.')}</p>
  ${typeof Photos54==='undefined'?'':'<button class="act33" data-a="v33:photos54">'+Photos54.title()+' ↗</button>'}
  <input id="lookup29" type="search" aria-label="${T('Görsellerde ara','Find photos')}" placeholder="${T('Cami veya şehir ara','Mosque or city')}">
  ${partial?'<p>'+T('Son taramada bazı kaynaklara ulaşılamadı.','Some sources were unavailable during the last scan.')+'</p>':''}
  <div class="filters32" role="group" aria-label="${T('Görsel kapsamı','Image coverage')}">${[T('Tümü','All'),T('İkisi de','Both'),T('Tek tür','One type'),T('Eksik tarama','Partial scan')].map((title,i)=>`<button type="button" aria-pressed="${i===0}">${title}</button>`).join('')}</div>
  <div id="list29"></div><button class="more32" hidden>${T('Devamını göster','Show more')}</button>`;
  const list=host.querySelector('#list29'),input=host.querySelector('input');
  const both=new Set(pairs),ordered=[...pairs,...data.filter(m=>!both.has(m))];
  const filters=[...host.querySelectorAll('.filters32 button')],more=host.querySelector('.more32');
  let mode=0,limit=20;
  const render=()=>{
   const q=normalize6(input.value),subset=ordered.filter(m=>(!mode||(mode===1?both.has(m):mode===2?!!m.interior.length!==!!m.exterior.length:!!m.failed))&&(!q||normalize6(m.city+' '+m.name).includes(q)));
   more.hidden=subset.length<=limit;
   list.innerHTML=subset.length?`${subset.slice(0,limit).map((m,i)=>`<details ${i?'':'open'}><summary>${esc(m.name)}<small>${esc(m.city)}${m.failed?T(' · Kısmi tarama',' · Partial scan'):''}</small></summary><div class="pair28">${card(m,'interior')+card(m,'exterior')}</div></details>`).join('')}`:T('Eşleşme yok','No matches')
  };
  filters.forEach((button,i)=>button.onclick=()=>{
   mode=i;filters.forEach((b,j)=>b.setAttribute('aria-pressed',String(i===j)));limit=20;render()
  });
  input.oninput=()=>{limit=20;render()};
  more.onclick=()=>{
   const open=[...list.querySelectorAll('details')].map(d=>d.open),first=limit;
   limit+=20;render();
   const rows=list.querySelectorAll('details');
   open.forEach((v,i)=>{rows[i].open=v});
   rows[first]?.querySelector('summary').focus({preventScroll:true})
  };
  render()
 }catch{host.textContent=T('Tarama verileri yüklenemedi.','Scan data unavailable.')}
}
async function readPhotos54(){return {...await (await fetch('photos29.json')).json(),offline:true}}