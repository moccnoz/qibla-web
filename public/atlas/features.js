
paths.tools='M4 4h6v6H4zM14 4h6v6h-6zM4 14h6v6H4zM14 17h6m-3-3v6';
const featureState={heat:false,satellite:false};
function inFrame(){
 return places.filter(p=>!p.city&&Math.abs(p.x-cx)*S<W/2&&Math.abs(p.y-cy)*S<H/2)
}
function tools5(){
 hideMenus();modal='tools5';dlg.classList.remove('review');
 const entries=[
  ['geo','center','Konumum','My location'],['satellite','layers','Uydu görünümü','Satellite view'],['heat','angle','Sapma yoğunluğu','Deviation map'],['compass','compass','Canlı pusula','Live compass'],
  ['compare','compare','Şehir karşılaştır','Compare cities'],['history','building','Tarihsel analiz','History'],['leader','analysis','Şehir sıralaması','City rankings'],['lab','scan','İstatistikler','Insights'],
  ['radar','scan','Küresel tarama','Global scan'],['vision10','photo','Görüntü analizi','Image analysis'],['classic','map','Tüm araçlar','All tools'],['export','share','Rapor ve paylaşım','Reports & sharing']
 ];
 dlg.innerHTML=`<div class="dialogbody"><div class="row"><h2>${T('Araçlar','Tools')}</h2>${ib('close','x',T('Kapat','Close'))}</div><div class="toolset5">${entries.map(([key,img,t,e])=>el('feature:'+key,ic(img,20)+T(t,e)+(featureState[key]?' ✓':''),'')).join('')}</div><div class="toolfoot5">${T('Görünür alandaki kayıtlar','In view')} · ${inFrame().length}</div><div class="toolset5">${['CSV','GeoJSON'].map(ext=>el('feature:'+ext,ic('share',17)+ext,'')).join('')}</div></div>`;
 dlg.showModal()
}
function areaExport(ext){
 const list=inFrame();if(!list.length){toast(T('Görünür kayıt yok.','No visible records.'));return}
 const rows=list.map(p=>({id:dbKey(p),name:p.n,location:loc5(p),lat:p.lat,lon:p.lng,qibla:p.q,axis:p.aux?null:Optics.wrap(p.q+sign(p)),deviation:p.aux?null:p.delta,tolerance:tol,rows:resultFor(p).kind,source:'© OpenStreetMap contributors ODbL'}));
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
 for(const p of inFrame().filter(p=>!p.aux&&p.delta>tol)){
  const [x,y]=position(p.x,p.y),r=Math.max(24,Math.min(86,S*.17));
  const g=ctx.createRadialGradient(x,y,0,x,y,r);g.addColorStop(0,`rgba(253,75,36,${Math.min(.65,.25+p.delta/100)})`);g.addColorStop(1,'rgba(248,93,29,0)');ctx.fillStyle=g;ctx.fillRect(x-r,y-r,2*r,2*r)
 }
}
document.addEventListener('click',e=>{
 const [a,k]=e.target.closest('[data-a]')?.dataset.a.split(':')||[];
 if(a==='tools5')return tools5();
 if(a==='cut5'){dlg.close();orbitUI.flip(true,true);return}
 if(a!=='feature')return;
 if(k==='radar')return radar12.show();
 if(k==='vision10')return inspection10.show('ist');
 if(k==='leader')return showBoard8();
 if(k==='export')return showReport8();
 if(k==='compass')return compass7();
 if(['history','lab','proof'].includes(k))return openInfo7(k);
 if(k==='compare')return openModal('compare');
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
