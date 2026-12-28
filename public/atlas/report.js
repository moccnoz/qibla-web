paths.save8='M12 3v12M7 10l5 5 5-5M4 16v4h16v-4';
paths.report8='M5 3h10l4 4v14H5ZM14 3v5h5M9 17v-4M12 17v-7M15 17v-2';
let report8=null;
function download8(name,content,type){
 const link=document.createElement('a');
 link.href=URL.createObjectURL(content instanceof Blob?content:new Blob([content],{type}));link.download=name;link.click();
 setTimeout(()=>URL.revokeObjectURL(link.href),3000)
}
const csvCell8=t=>'"'+(typeof t==='string'?t.replace(/^(?=\s*[=+\-@\t\r])/,"'"):String(t??'')).replaceAll('"','""')+'"';
const csv8=(name,rows)=>download8(name+'.csv','\ufeff'+rows.map(r=>r.map(csvCell8).join(',')).join('\r\n'),'text/csv;charset=utf-8');
function reportRow8(p,t){
 const deg=p.aux||!Number.isFinite(p.baseAxis)?null:Math.abs(Optics.ax(p.baseAxis-p.q));
 return {id:dbKey(p),dataset:bundled8.has(dbKey(p))?'atlas':'additional',name:p.n,location:loc5(p),latitude:p.lat,longitude:p.lng,qibla:p.q,axis:deg===null?null:Optics.wrap(baseBearing(p)),deg,within:deg===null?null:deg<=t,tolerance:t,source:Turkey20.provenance(p)}
}
function buildReport8(v){
 const p=selectedPlace(),city=v.center;
 let places8,title,subtitle;
 const one=v.scope==='one';
 if(one){places8=[p];title=p.n;subtitle=loc5(p)}
 else if(v.scope==='city'){
  places8=city?area6(city,v.r).map(x=>x.p):[];
  title=city?name6(city):T('Şehir','City');subtitle=(city?cityCountry8(city)+' · ':'')+v.r/1000+' km'
 }else{
  places8=(v.scope==='all'?places:inFrame()).filter(x=>!x.duplicate20&&!x.city&&x.tags?.['tower:type']!=='minaret');
  title=v.scope==='all'?T('Tüm atlas','Atlas'):T('Harita alanı','Map view');subtitle=T('Yüklü örnekler','Loaded samples')
 }
 const rows=places8.map(x=>reportRow8(x,v.t));
 const summary=summary8(rows,v.t);
 const data={title,subtitle,scope:v.scope,tolerance:v.t,...(v.scope==='city'&&city?{geonames:city.id,radius_m:v.r}:{}),generated:v.when,summary,rows,
 source:'© OpenStreetMap contributors · ODbL'+(places8.some(x=>Turkey20.number(x)!=null)?' · TR / Qible Atlas (see CSV)':'')+(v.scope==='city'?' · GeoNames CC BY 4.0':''),method:T('Gerçek kuzeyden kıbleye başlangıç açısı ve haritadaki dış eksenin en küçük açısal farkı. İç mekan ölçümleri dahil edilmedi.','Initial bearing to the Kaaba from true north and the smallest angular difference to the exterior axis. Indoor readings excluded.')};
 return data
}
function poster8(c,data){
 const {title,subtitle,rows,summary:s,tolerance:t,scope}=data,one=scope==='one',a=rows[0];
 c.width=1080;c.height=1080;const g=c.getContext('2d');
 const white='#fafafa',mist='#b4b8c1',coral='#ff6b58',green='#53dab1',blue='#64aaff',ink='#181a20';
 function line(x,y,X,Y,color,w=2){
  g.beginPath();g.moveTo(x,y);g.lineTo(X,Y);g.lineWidth=w;g.strokeStyle=color;g.stroke()
 }
 function dot(x,y,r,color){g.fillStyle=color;g.beginPath();g.arc(x,y,r,0,2*Math.PI);g.fill()}
 function textAt(s,x,y,size,color=white,weight=500,max=950,align='left'){
  g.textAlign=align;g.fillStyle=color;s=String(s);
  do{g.font=weight+' '+size+'px Inter,Arial,sans-serif';size--}while(g.measureText(s).width>max&&size>22);
  if(g.measureText(s).width>max){while(s&&g.measureText(s+'…').width>max)s=s.slice(0,-1);s+='…'}
  g.fillText(s,x,y)
 }
 g.fillStyle=ink;g.fillRect(0,0,1080,1080);
 g.save();g.translate(66,58);g.scale(1.47,1.47);dot(20,19,17.5,white);dot(20,19,12,ink);
 g.fillStyle=ink;g.fill(new Path2D('M12 12L33 18L40 40L18 31Z'));g.fillStyle=coral;g.fill(new Path2D('M13 12L31 20L37 38L21 30Z'));g.restore();
 textAt('Qible',136,105,50,white,650);
 textAt(new Date(data.generated).toLocaleDateString(T('tr-TR','en-GB'),{year:'numeric',month:'long',day:'numeric'}),1010,99,28,mist,440,500,'right');
 line(68,158,1012,158,'#373a42');textAt(title,66,255,70,white,600,940);
 textAt([subtitle,'±'+t+'° '+T('tolerans','tolerance')].filter(Boolean).join('   /   '),68,310,32,mist,430);
 const main=one?deg8(a?.deg):percent8(s.rate);
 textAt(one?T('Bina sapması','Exterior offset'):inTol(),68,486,35,mist);
 textAt(main,60,615,127,white,550,480);
 textAt(one?(a?.within==null?T('Eksen yok','No axis'):a.within?inTol():outTol()):s.inside+' / '+s.n+' '+T('ölçüm','measured'),70,679,34,one&&a?.within!=null?(a.within?green:coral):mist,530,445);
 g.save();g.translate(773,548);
 const pt=(angle,dist)=>[Math.sin(angle*rad)*dist,-Math.cos(angle*rad)*dist];
 function ring(r,color,w=2,start=0,end=360){if(end<=start)return;g.beginPath();g.arc(0,0,r,(start-90)*rad,(end-90)*rad);g.strokeStyle=color;g.lineWidth=w;g.stroke()}
 for(let i=0;i<120;i++)line(...pt(i*3,210),...pt(i*3,i%5?201:192),i%5?'#50535a':'#9ca0a8',i%5?2:3);
 if(one&&a){
  ring(167,'#41444b');ring(106,'#33353e');textAt(T('K','N'),0,-148,25,white,550,120,'center');
  if(a.axis!=null){
   const delta=Optics.diff(a.axis,a.qibla),color=a.within?green:coral;
   const start=Math.min(a.qibla,a.qibla+delta),end=Math.max(a.qibla,a.qibla+delta);
   g.beginPath();g.moveTo(0,0);g.arc(0,0,145,(start-90)*rad,(end-90)*rad);g.closePath();g.fillStyle=color+'4d';g.fill();
   g.setLineDash([11,7]);line(0,0,...pt(a.axis,147),color,6);g.setLineDash([]);dot(...pt(a.axis,147),9,color)
  }
  line(0,0,...pt(a.qibla,184),blue,6);dot(...pt(a.qibla,184),9,blue);dot(0,0,10,white)
 }else{
  ring(155,s.n?coral:'#474952',32);if(s.n)ring(155,green,32,0,360*s.inside/s.n);
  textAt(String(s.n),0,14,75,white,520,237,'center');textAt(T('ölçüm','measured'),0,62,27,mist,450,230,'center')
 }
 g.restore();
 line(68,790,1012,790,'#373a42');
 const values=one?[[T('Kıble','Qibla'),deg8(a?.qibla),blue],[T('Dış eksen','Exterior axis'),deg8(a?.axis),a?.within==null?mist:a.within?green:coral],[T('Tolerans','Tolerance'),'±'+t+'°',mist]]:[[T('Medyan sapma','Median'),deg8(s.median),mist],[outTol(),s.outside,coral],[T('Ekseni yok','No axis'),s.unknown,mist]];
 values.forEach(([label,value,color],i)=>{const x=70+326*i;dot(x+7,847,7,color);textAt(label,x+29,856,29,mist,450,277);textAt(value,x,924,51,white,550,299)});
 textAt(one?T('Dış eksen, içerideki saf yönünü doğrulamaz.','The exterior axis cannot verify indoor prayer direction.'):coverage8(s)+T(' · Eksensiz kayıtlar orana katılmaz.',' · Unknown axes excluded.'),68,997,25,mist,400);
 textAt(data.source,68,1037,23,mist,400)
}
function htmlReport8(d,poster){
 const s=d.summary;
 const headers=[T('Cami','Mosque'),T('Konum','Location'),T('Kıble','Qibla'),T('Dış eksen','Exterior'),T('Sapma','Offset'),T('Durum','Status')];
 const arr=[...d.rows].sort((a,b)=>(b.deg??-1)-(a.deg??-1));
 const table=arr.map(x=>`<tr>${[x.name,x.location,deg8(x.qibla),deg8(x.axis),deg8(x.deg),x.within===null?'—':x.within?inTol():outTol()].map((v,i)=>`<td ${i===5&&x.within!==null?'class="'+(x.within?'in':'out')+'"':''}>${esc(v)}</td>`).join('')}</tr>`).join('');
 return `<!doctype html><html lang="${T('tr','en')}"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; img-src data:"><title>Qible · ${esc(d.title)}</title>
 <style>*{box-sizing:border-box}body{margin:auto;max-width:1100px;padding:4%;font:15px/1.5 system-ui,sans-serif;color:#181a20}h1{font-size:clamp(28px,4vw,44px);line-height:1.12;letter-spacing:-.045em;margin:16px 0}b{font-weight:620}p{color:#555964}section{display:flex;align-items:center;gap:5%;margin:20px 0 32px}img{width:36%;border-radius:22px}div{overflow:auto}table{border-collapse:collapse;width:100%;text-align:left;font-size:14px}tr{break-inside:avoid}td,th{padding:10px 7px;border-bottom:1px solid #ddd}td:nth-child(n+3){white-space:nowrap}.in{color:#006d51}.out{color:#b22e20}footer{margin-top:26px;font-size:12px;color:#555}@media(max-width:680px){section{display:block}img{width:100%;max-width:350px}}@media print{body{padding:0}section{display:flex;break-inside:avoid}img{width:32%}div{overflow:visible}table{font-size:9pt}th,td{padding:5px}td:nth-child(n+3){white-space:normal}}</style>
 <body><section><img alt="Qible" src="${poster}"><article><b>Qible · ${T('Kıble raporu','Qibla report')}</b><h1>${esc(d.title)}</h1><p>${esc(d.subtitle)} · ${esc(new Date(d.generated).toLocaleString(T('tr','en-GB')))} · ±${d.tolerance}°</p>
 <b>${s.n} ${T('ölçüm','measured')} · ${s.unknown} ${T('eksensiz','unknown')} · ${percent8(s.rate)} ${inTol().toLowerCase()}</b><p>${coverage8(s)}</p>
 <p>${T('Ortalama sapma','Mean offset')} ${deg8(s.avg)} · ${T('Medyan','Median')} ${deg8(s.median)}</p>
 <p>${esc(d.method)} ${texts8()[2]}</p></article></section>
 <div><table><thead><tr>${headers.map(v=>`<th>${v}</th>`).join('')}</tr></thead><tbody>${table}</tbody></table></div>
 <footer>${esc(d.source)} · <a href="https://www.openstreetmap.org/copyright">OpenStreetMap</a> · <a href="https://www.geonames.org/">GeoNames</a></footer></body></html>`
}
function showReport8(scope='one',back=null){
 Turkey20.start();
 hideMenus();modal='report';dlg.classList.remove('review');dlg.classList.add('report8');
 const p=selectedPlace(),center=back?ids6.get(back.chosen):p.type==='city'?p:null;
 if(scope==='one'&&(p.city||p.tags?.['tower:type']==='minaret'))scope=center?'city':'frame';
 report8={scope,back,center,t:back?.t??tol,r:back?.r??3000,when:new Date().toISOString()};
 if(!dlg.open)dlg.showModal();
 drawReport8();dlg.scrollTop=0
}
function exitReport8(){report8=null;dlg.classList.remove('report8')}
function drawReport8(){
 const v=report8,p=selectedPlace();if(!v)return;
 const d=v.data=buildReport8(v),s=d.summary;
 const choices=[...(p.tags?.['tower:type']!=='minaret'&&!p.city&&!v.back?[['one',T('Seçili cami','Mosque')]]:[]),...(v.center?[['city',name6(v.center)]]:[]),['frame',T('Harita alanı','Map view')],['all',T('Tüm atlas','Atlas')]];
 const single=d.scope==='one',city=d.scope==='city',focus=single?p:city?v.center:null;
 const canLink=focus&&focus.type!=='point';
 const link=canLink?location.origin+location.pathname+(city?hash5({...focus,foreign:true}).replace(/^(#geo\/[^/]+\/[^/]+\/[^/]+\/[^/]+\/)\d+\//,(_,prefix)=>prefix+v.t+'/'):hash5(p)+(orbitUI.interior?'-ic':orbitUI.active?'-3d':'')):'';
 const action=(key,i,label,cls='')=>el('report:'+key,ic(i,17)+label,cls);
 dlg.innerHTML=`<div class="shell6"><div class="heading6">${v.back?ib('report:back','back',T('Geri','Back')):''}<h2>${texts8()[1]}</h2>${ib('close','x',T('Kapat','Close'))}</div>
 <div class="scope8 switch6">${choices.map(([id,n])=>`<button data-a="report:scope:${id}" aria-pressed="${id===d.scope}">${esc(n)}</button>`).join('')}</div>
 <div class="spread8"><div class="preview8"><canvas role="img" aria-label="${esc(d.title)}"></canvas></div>
 <div class="actions8"><h3>${esc(d.title)}</h3><small>${esc(d.subtitle)} · ±${v.t}°</small>${single?'':'<small>'+coverage8(s)+'</small>'}
 <div class="numbers8">${single?line6(T('Kıble','Qibla'),deg8(p.q))+line6(T('Dış eksen','Exterior'),deg8(d.rows[0]?.axis))+line6(T('Bina sapması','Offset'),deg8(d.rows[0]?.deg)):
 line6(T('Ölçülen / Toplam','Measured / Total'),s.n+' / '+s.total)+line6(inTol(),percent8(s.rate))+line6(T('Medyan sapma','Median offset'),deg8(s.median))}</div>
 ${!single&&(!globalReady8||Turkey20.pending())?T('Veriler yükleniyor…','Loading data…'):d.rows.length?`<div class="exports8">${action('png','save8',T('Kartı indir','Save card'),'strong8')}${action('html','report8',T('Tam rapor','Full report'))}${action('csv','save8','CSV')}${action('json','save8','JSON')}</div>`:`<p>${T('Bu alanda kayıt yok. Tüm atlası deneyebilirsin.','No records here. Try the entire atlas.')}</p>`}
 ${canLink?`<div class="share8"><input readonly value="${esc(link)}" aria-label="${T('Harita bağlantısı','Map link')}">${ib('report:copy','copy',T('Bağlantıyı kopyala','Copy link'))}</div>`:''}
 ${typeof navigator.share==='function'&&d.rows.length&&(single||globalReady8&&!Turkey20.pending())?action('share','share',T('Kartı paylaş','Share card'),'strong8 system8'):''}
 <div role="status" class="feedback8"></div></div></div>
 <p class="fine8">${globalError8&&!single?T('Ek veriler alınamadı. ','Extra data unavailable. '):''}${single?T('Bina ekseni iç mekan yönünü doğrulamaz.','The exterior cannot verify indoor prayer direction.'):texts8()[2]} ${canLink?T('Bağlantı haritadaki noktayı açar.','The link opens the map location.'):''} ${T('Tam raporu çevrimdışı açıp PDF olarak yazdırabilirsin.','Open the full report offline and print it to PDF.')}</p></div>`;
 const c=$('.preview8 canvas');poster8(c,d);
 v.png=null;c.toBlob(b=>{if(v===report8&&d===v.data)v.png=b},'image/png')
}
document.addEventListener('click',async e=>{
 const [a,k,n]=e.target.closest('[data-a]')?.dataset.a.split(':')||[],v=report8;if(a!=='report'||!v)return;
 const d=v.data,c=$('.preview8 canvas'),msg=$('.feedback8'),file='qible-'+v.scope+'-'+d.generated.slice(0,10);
 if(k==='scope'){v.scope=n;drawReport8();return}
 if(k==='back'){exitReport8();showBoard8(v.back);focus8(v.back.chosen);return}
 if(k==='copy'){
  const input=$('.share8 input');input.select();
  try{await navigator.clipboard.writeText(input.value);msg.textContent=T('Bağlantı kopyalandı.','Link copied.')}
  catch{msg.textContent=T('Seçili bağlantıyı kopyalayabilirsin.','Copy the selected link.')}return
 }
 try{
  if(k==='png'||k==='share'){
   const blob=v.png||await new Promise(resolve=>c.toBlob(resolve,'image/png'));if(!blob)throw Error();
   const item=new File([blob],file+'.png',{type:'image/png'});
   if(k==='share'&&navigator.canShare?.({files:[item]})){await navigator.share({files:[item],title:'Qible · '+d.title});return}
   download8(item.name,item)
  }
  if(k==='html')download8(file+'.html',htmlReport8(d,c.toDataURL('image/png')),'text/html;charset=utf-8');
  if(k==='json')download8(file+'.json',JSON.stringify(d,null,2),'application/json');
  if(k==='csv'){const fields=Object.keys(d.rows[0]);csv8(file,[fields,...d.rows.map(o=>fields.map(f=>o[f]))])}
  msg.textContent=T('Dosya hazır.','File ready.')
 }catch(error){if(error.name!=='AbortError')msg.textContent=T('Dosya oluşturulamadı.','File could not be created.')}
})
