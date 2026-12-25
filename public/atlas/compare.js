// Both samples use a common radius, the raw footprint axis and the same cutoff.
let view6=null,noCities6=false;
function compare6(city=true){
 const p=selectedPlace(),id=p.type==='city'?p.id:745044;
 const a=p.aux?0:selected;
 view6={city,r:3000,t:tol,centers:[id,id===323786?745044:323786],pair:[a,a===1?0:1],tasks:[],notes:[],picker:null};
 dlg.classList.add('compare6');
 draw6();
 if(!dlg.open)dlg.showModal();
 dlg.scrollTop=0
}
function cancel6(){
 for(const task of view6.tasks)task?.abort();
 view6.tasks=[];view6.notes=[]
}
dlg.addEventListener('close',()=>{
 if(dlg.open||!view6)return;
 cancel6();view6=null;dlg.classList.remove('compare6');
 if(/-(sehir|kiyas)$/.test(location.hash))history.replaceState({},'',location.hash.replace(/-(sehir|kiyas)$/,''))
});
function refresh6(error=false){
 if(error)noCities6=true;
 if(view6&&view6.picker==null&&dlg.open)draw6()
}
const control6=(key,title,active)=>`<button data-a="six:${key}" aria-pressed="${!!active}">${title}</button>`;
function draw6(){
 const v=view6,labels=[T('Şehir','City'),T('Cami','Mosque')];
 dlg.innerHTML=`<div class="shell6">
 <div class="heading6"><h2>${T('Karşılaştır','Compare')}</h2><div class="switch6">${labels.map((s,i)=>control6('mode:'+i,s,v.city===!i)).join('')}</div>${ib('close','x',T('Kapat','Close'))}</div>
 <div class="choices6">${v.city?`<div class="switch6">${[1,3,5].map(k=>control6('km:'+k,k+' km',v.r===k*1000)).join('')}</div>`:''}
 <label>${T('Tolerans','Tolerance')}<input aria-label="${T('Karşılaştırma toleransı','Compare tolerance')}" type="range" min="1" max="45" value="${v.t}"><output>±${v.t}°</output></label></div>
 <div class="grid6"></div><div class="info6"></div></div>`;
 const slide=$('.choices6 input');
 slide.oninput=()=>{v.t=+slide.value;$('.choices6 output').textContent='±'+v.t+'°';samples6()};
 samples6()
}
function samples6(){
 const v=view6,panes=$('.grid6');
 if(v.city&&(!cities5.length||!v.centers.every(id=>ids6.has(id)))){
  panes.innerHTML=`<div class="empty6">${noCities6?T('Şehir dizini yüklenemedi.','City index unavailable.')+el('six:retry',T('Yeniden dene','Retry')):T('Şehirler yükleniyor…','Loading cities…')}</div>`;return
 }
 panes.innerHTML=[0,1].map(i=>{
  const p=v.city?ids6.get(v.centers[i]):places[v.pair[i]];
  const note=v.notes[i]||(v.city?cacheNote6(p,v.r):'');
  const n=v.city?name6(p):p.n,where=v.city?loc5({...p,foreign:true}):loc5(p);
  return `<section><button class="choose6" data-a="six:pick:${i}"><span>${esc(n)}<small>${esc(where)}</small></span>${ic('down',18)}</button>
  ${v.city?panel6(p,i):mosque6(p)}
  <div class="foot6">${el('six:go:'+i,ic('map',16)+T('Haritada aç','View on map'))}
  ${v.city?el('six:scan:'+i,v.tasks[i]?T('İptal','Cancel'):ic('world',16)+T('Çevrimiçi tara','Scan online')):orbitUI.supported(v.pair[i])?el('six:roof:'+i,ic('layers',16)+T('Çatıyı aç','Open roof')):''}</div>
  ${note?`<small role="status">${esc(note)}</small>`:''}</section>`
 }).join('');
 $('.info6').innerHTML=(v.city?`<div class="keys6"><span>${inTol()}</span><span>${outTol()}</span><span>${T('Ekseni yok','No axis')}</span></div>`:'')+
 (v.city?T('GeoNames merkezinden eşit yarıçapta, yüklü OpenStreetMap kayıtları. Oranlar yalnızca ekseni hesaplanan örneklere ait. Çevrimiçi tarama en fazla 65 kayıt ekler.','Loaded OpenStreetMap records in equal radii from GeoNames centers. Percentages use only measurable samples. Online scans add up to 65 records. '):T('Mavi çizgi kıbleyi, kesikli çizgi dış ekseni, mor çizgi kayıtlı saf yönünü veya tarihli tahmini gösterir.','Blue indicates qibla, dashes show the exterior axis, purple shows recorded row direction or a dated estimate.'))+' '+T('Bina ekseni, içerideki saf yönünü doğrulamaz.','A footprint cannot verify prayer rows.')
}
const line6=(label,value)=>`<div class="datum6"><span>${label}</span><b>${value}</b></div>`;
function dial6(body){
 return `<svg class="dial6" viewBox="-92 -92 184 184" aria-hidden="true"><g stroke="var(--soft)" fill="none"><circle r="75" opacity=".24"/><circle r="50" opacity=".2"/><circle r="25" opacity=".18"/><path d="M0 -76V76M-76 0H76" stroke-dasharray="2 3" opacity=".4"/><circle r="80" stroke-dasharray="1 4.02655" stroke-width="3" opacity=".46"/></g><path d="M-3 -85L0 -91L3 -85Z" fill="currentColor"/>${body}</svg>`
}
function panel6(p,i){
 const v=view6,rows=area6(p,v.r),{n,inside,unknown,median,rate}=stats6(rows,v.t);
 const dots=rows.map(({m,bearing,deg,p})=>{
  const d=m*75/v.r,x=Math.sin(bearing)*d,y=-Math.cos(bearing)*d;
  return `<circle cx="${x.toFixed(2)}" cy="${y.toFixed(2)}" r="${rows.length>110?2.1:3.3}" fill="var(--${deg==null?'soft':deg<=v.t?'good':'bad'})" stroke="var(--paper)" stroke-width=".6"><title>${esc(p.n)} · ${deg==null?'—':format(deg)}</title></circle>`
 }).join('');
 const pct=rate==null?'—':rate.toFixed(1).replace('.',T(',','.'));
 return `<div class="plot6">${dial6(dots)}<div><strong>${rate==null?pct:T('%'+pct,pct+'%')}</strong><small>${n?inTol():T('Ölçüm yok','No measurements')}</small></div></div>
 <div class="meter6" style="background:var(--${n?'bad':'line'})"><div style="width:${rate||0}%"></div></div>
 ${line6(T('Medyan sapma','Median offset'),n?format(median):'—')}
 ${line6(T('Ölçülen','Measured'),n)}
 ${line6(inTol(),inside)}
 ${line6(T('Ekseni yok','No axis'),unknown)}
 ${rows.length?el('six:rows:'+i,T('Kayıtları gör','View records')+' · '+rows.length+ic('next',15),'more6'):`<small>${T('Bu alanda kayıt yok.','No records in this area.')}</small>`}`
}
function mosque6(p){
 const q=p.q,axis=baseBearing(p),d=Math.abs(axis-q),v=view6,e=Optics.evaluate(archiveFor(p),q,v.t);
 const historic=historic6(p),rowAxis=historic?.axis??(e.kind==='conflict'||e.kind==='unknown'?null:e.axis);
 const has=Number.isFinite(rowAxis);
 const description=historic?T('2008 tahmini','2008 estimate')+' ±'+format(historic.uncertainty):stateLabel(e.kind);
 const line=(a,c,l,dash='')=>`<g transform="rotate(${a})" stroke="${c}" fill="${c}"><path d="M0 0V-${l}" stroke-width="2.8" stroke-dasharray="${dash||'none'}"/><circle cy="-${l}" r="3"/></g>`;
 const chart=line(q,'#247cf6',75)+line(axis,d<=v.t?'var(--good)':'var(--bad)',62,'5 3')+(has?line(rowAxis,'#a753ec',48):'')+'<circle r="4" fill="currentColor"/>';
 return `<div class="plot6">${dial6(chart)}<div><strong style="color:var(--${d<=v.t?'good':'bad'})">${format(d)}</strong><small>${T('Bina sapması','Exterior offset')}<br>${d<=v.t?inTol():outTol()}</small></div></div>
 ${line6(qLabel(),format(q))}${line6(T('Dış eksen','Exterior'),format(Optics.wrap(axis)))}
 ${line6(T('Saf yönü','Rows'),has?format(rowAxis):'—')}${line6(T('Saf analizi','Evidence'),description)}
 ${line6(T('Kabe’ye','To Kaaba'),p.km.toLocaleString(T('tr','en'))+' km')}`
}
function picker6(i,records){
 const v=view6;v.picker=i;
 const target=v.city?ids6.get(v.centers[i]):places[v.pair[i]];
 const heading=records?name6(target):v.city?T('Şehir seç','Select city'):T('Cami seç','Select mosque');
 dlg.innerHTML=`<div class="shell6"><div class="heading6">${ib('six:back','back',T('Geri','Back'))}<h2>${esc(heading)}</h2>${ib('close','x',T('Kapat','Close'))}</div>
 <label class="find6">${ic('search',19)}<input autocomplete="off" aria-label="${esc(heading)}" placeholder="${T('Ad veya konum ara','Find by name or location')}"></label><div class="options6"></div></div>`;
 const input=$('.find6 input'),out=$('.options6');
 const rows=records?area6(target,v.r):[];
 const render=()=>{
  const q=input.value.trim();
  if(records)out.innerHTML=rows.filter(({p})=>normalize6(p.n+' '+loc5(p)).includes(normalize6(q))).map(nearRow6).join('');
  else{
   const list=q?match6(q,v.city):v.city?[745044,323786,750269,360630,2643743,3191281,306571,311046,747712,304797,5128581,1850147,2950159,2988507].map(id=>ids6.get(id)).filter(Boolean):places;
   const items=list.filter(p=>v.city?p.id!==v.centers[1-i]:!p.aux&&p!==places[v.pair[1-i]]);
   out.innerHTML=(list.fuzzy&&items.length?`<div class="sectiontitle">${T('Yakın eşleşme','Similar')}</div>`:'')+items.slice(0,100).map(p=>el('six:set:'+(v.city?p.id:idx5.get(dbKey(p))),`<i>${ic(v.city?'world':'mosque',19)}</i><span>${esc(v.city?name6(p):p.n)}<small>${esc(loc5(v.city?{...p,foreign:true}:p))}</small></span>`,'searchrow')).join('')+(items.length>100?`<div class="sectiontitle">${T('Daha fazla sonuç için aramayı daralt.','Refine your search for more results.')}</div>`:'')
  }
  if(!out.innerHTML)out.innerHTML=`<div class="sectiontitle">${T('Eşleşen kayıt yok','No matches')}</div>`;
  out.scrollTop=0
 };
 input.oninput=render;input.onkeydown=e=>{if(e.key==='Enter'&&!e.isComposing)out.querySelector('button')?.click()};
 render();dlg.scrollTop=0;input.focus()
}
document.addEventListener('click',async e=>{
 const [a,k,n]=e.target.closest('[data-a]')?.dataset.a.split(':')||[];
 if(a!=='six'||!view6)return;
 const v=view6,i=+n;
 if(k==='retry'){location.reload();return}
 if(k==='go'||k==='roof'){
  if(orbitUI.active)orbitUI.flip(false);
  const index=v.city?add5(ids6.get(v.centers[i])):v.pair[i];
  if(index>=0){moveTo(index);if(k==='roof')orbitUI.flip(true,true)}return
 }
 if(k==='mode'||k==='km'){
  cancel6();
  if(k==='mode')v.city=i===0;else v.r=i*1000
 }
 if(k==='pick'||k==='rows'){cancel6();return picker6(i,k==='rows')}
 if(k==='set'){(v.city?v.centers:v.pair)[v.picker]=i}
 if(k==='set'||k==='back')v.picker=null;
 if(k==='scan'){
  if(v.tasks[i]){v.tasks[i].abort();v.tasks[i]=null;v.notes[i]='';samples6();return}
  const task=v.tasks[i]=new AbortController();
  v.notes[i]=T('Taranıyor…','Scanning…');samples6();
  let status;
  try{status=await loadArea6(ids6.get(v.centers[i]),v.r,task.signal)}
  catch{status=T('Servis yanıt vermedi. Kayıtlı örnekler korunuyor.','Service unavailable. Local samples retained.')}
  if(task.signal.aborted||v!==view6||!dlg.open)return;
  v.tasks[i]=null;v.notes[i]=status;samples6();return
 }
 draw6();dlg.scrollTop=0
});
