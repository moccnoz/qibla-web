const $=s=>document.querySelector(s),$$=s=>Array.from(document.querySelectorAll(s));
const paths={
route67:'M12 2 22 12 12 22 2 12Z M9 15v-4h6m-2-2 2 2-2 2',
retry67:'M20 11a8 8 0 1 0-2 6M20 5v6h-6',
walking:'M14 4a1.5 1.5 0 1 1-3 0 1.5 1.5 0 1 1 3 0 M6 12l2-4 4-1 4 5h3 M12 7l-2 7 5 3 1 5 M10 14l-2 5-3 2',
driving:'M3 17V10L6 4h12l3 6v7H3Zm0-7h18M5 17v3m14-3v3M6 14h2m8 0h2',
transit:'M7 3h10q3 0 3 3v10q0 3-3 3H7q-3 0-3-3V6q0-3 3-3ZM4 12h16M8 19l-2 3m10-3 2 3M8 15h.5m7 0h.5M12 3v9',
photo:'M3 5h18v14H3z M3 16l5-5 4 4 3-3 6 6 M17 9a1.6 1.6 0 1 1-3.2 0 1.6 1.6 0 0 1 3.2 0',
map:'M3 5l6-3 6 3 6-3v17l-6 3-6-3-6 3z M9 2v17M15 5v17',
compare:'M4 18V9M10 18V4M16 18v-6M22 18V7',
bookmark:'M5 5a2 2 0 0 1 2-2h10a2 2 0 0 1 2 2v16l-7-4.7L5 21z',
moon:'M20.6 14.2A9 9 0 0 1 9.8 3.4 9 9 0 1 0 20.6 14.2Z',
sun:'M12 2v2M12 20v2M2 12h2M20 12h2M5 5l1.5 1.5M17.5 17.5L19 19M19 5l-1.5 1.5M5 19l1.5-1.5M17 12a5 5 0 1 1-10 0 5 5 0 1 1 10 0',
help:'M22 12a10 10 0 1 1-20 0 10 10 0 1 1 20 0 M9 9a3 3 0 1 1 4.6 2.55Q12 12.5 12 14M12 17h.01',
world:'M22 12a10 10 0 1 1-20 0 10 10 0 1 1 20 0 M2 12h20M12 2q-9 10 0 20 9-10 0-20z',
down:'M6 9l6 6 6-6', search:'M18 10.5A7.5 7.5 0 1 1 3 10.5a7.5 7.5 0 1 1 15 0ZM16 16l5 5',
location:'M20 10c0 5-8 12-8 12S4 15 4 10a8 8 0 1 1 16 0ZM15 10a3 3 0 1 1-6 0 3 3 0 0 1 6 0Z',
x:'M6 6l12 12M6 18L18 6',plus:'M5 12h14M12 5v14',minus:'M5 12h14',
layers:'M2 7l10-5 10 5-10 5Z M2 12l10 5 10-5M2 17l10 5 10-5',
center:'M12 2v3m0 14v3M2 12h3m14 0h3M20 12a8 8 0 1 1-16 0 8 8 0 1 1 16 0ZM14.5 12a2.5 2.5 0 1 1-5 0 2.5 2.5 0 1 1 5 0Z',
share:'M8.5 13.5l7 4m-7-7 7-4M9 12a3 3 0 1 1-6 0 3 3 0 1 1 6 0M21 5a3 3 0 1 1-6 0 3 3 0 1 1 6 0M21 19a3 3 0 1 1-6 0 3 3 0 1 1 6 0',
sliders:'M3 7h3m5 0h10M3 17h10m5 0h3M11 7a2.5 2.5 0 1 1-5 0 2.5 2.5 0 1 1 5 0M18 17a2.5 2.5 0 1 1-5 0 2.5 2.5 0 1 1 5 0',
check:'M4.5 12l5 5 10-10',ok:'M22 12a10 10 0 1 1-20 0 10 10 0 1 1 20 0M7.5 12l3 3 6-6',
compass:'M22 12a10 10 0 1 1-20 0 10 10 0 1 1 20 0M16.5 7.5L14 14l-6.5 2.5L10 10Z',
building:'M3 21h18M5 20V4q0-1 1-1h8q1 0 1 1v16M15 9h4q1 0 1 1v10M8.5 7h.1M11.5 7h.1M8.5 11h.1M11.5 11h.1M8.5 15h.1M11.5 15h.1',
angle:'M21 19H3L15 3M14 19a11 11 0 0 0-4.4-8.8',
analysis:'M3 20V4M3 20h18M7 15l4-5 4 2 6-8',
copy:'M9 9h12v12H9ZM15 5V3H3v12h2',
kaaba:'M2.5 6l9.5-3 9.5 3v12l-9.5 3-9.5-3zM2.5 6l9.5 3 9.5-3M12 9v12M2.5 9.5l9.5 3 9.5-3',
};
const mosque='<path fill="currentColor" fill-rule="evenodd" d="M2 9h3v11H2zM1.5 8C1.5 6.4 3 5.2 3.5 3.7 4 5.2 5.5 6.4 5.5 8ZM19 9h3v11h-3zM18.5 8c0-1.6 1.5-2.8 2-4.3.5 1.5 2 2.7 2 4.3zM6 13C6 8.4 10.5 8 12 4.8 13.5 8 18 8.4 18 13ZM6 14h12v6h-4v-2.5a2 2 0 0 0-4 0V20H6Z"/>';
const ic=(name,size=20,fill=false)=>`<svg width="${size}" height="${size}" viewBox="0 0 24 24" aria-hidden="true" fill="none" stroke-width="1.75" stroke-linecap="round" stroke-linejoin="round">${name==='mosque'?mosque:`<path stroke="currentColor" fill="${fill?'currentColor':'none'}" d="${paths[name]}"/>`}</svg>`;
const el=(id,body,cls='',title='')=>`<button data-a="${id}" class="${cls}" ${title?`aria-label="${title}" title="${title}"`:''}>${body}</button>`;
const ib=(a,i,t,cls='icon',sz=20,fill=false)=>el(a,ic(i,sz,fill),cls,t);
const read=(k,d)=>{try{return JSON.parse(localStorage.getItem('qible-'+k))??d}catch{return d}},write=(k,v)=>{try{localStorage.setItem('qible-'+k,JSON.stringify(v))}catch{}};
let english=Locale52.select(preferredLanguage()||read('locale52',null),read('en',null),navigator.languages||[navigator.language])!=='tr',dark=read('dark',false),saved=read('saved',[]),tol=read('tol',15),places=[],selected=0,cardOpen=true,menu='',layers={auto28:read("auto28",true),ferry:read('ferry14',false),labels:true,pins:true,ray:true,mono:false,all:false},compare=1,manualZoom=1;
const T=Locale52.t,format=n=>n.toFixed(1).replace('.',T(',','.'))+'°',small=()=>innerWidth<=760;
let W,H,S,cx,cy,fx,fy,screenX,screenY,frame,locked=true;
const map=$('#map'),card=$('#card'),grid=$('#grid'),points=$('#points'),focusEl=$('#focus'),names=$('#names'),box=$('#popover'),dlg=$('#dialog'),results=$('#results');
// The sheet varies with translations, badges, photo availability and text size.
if(typeof ResizeObserver==='function'){
 const observeCard96=new ResizeObserver(()=>{
  card.parentElement.style.setProperty('--sheet96',Math.ceil(card.offsetHeight)+'px')
 });
 observeCard96.observe(card)
}
const rad=Math.PI/180, position=(x,y)=>[screenX+(x-cx)*S,screenY+(y-cy)*S];
function calc(p){
 const a=p.lat*rad,b=21.4225*rad,l=(39.8262-p.lng)*rad;
 p.q=(Math.atan2(Math.sin(l)*Math.cos(b),Math.cos(a)*Math.sin(b)-Math.sin(a)*Math.cos(b)*Math.cos(l))/rad+360)%360;
 p.delta=Number.isFinite(p.axis)?Math.abs(Optics.ax(p.axis-p.q)):null;
 p.km=Math.round(6371*Math.acos(Math.sin(a)*Math.sin(b)+Math.cos(a)*Math.cos(b)*Math.cos(l)));
}
const valid=p=>!p.aux&&Number.isFinite(p.delta)&&p.delta<=tol, title=p=>Locale52.label(p), selectedPlace=()=>places[selected],inTol=()=>T('Tolerans içinde','In tolerance'),outTol=()=>T('Tolerans dışında','Out of tolerance');
function topUI(){
 document.documentElement.lang=Locale52.current;document.title=T('Qible · Kıble yönü, cami haritası ve canlı pusula','Qible · Qibla direction, mosque map and live compass');
 const guide79=$('.journal79 a');
 if(guide79){guide79.textContent=T('Cami rehberi','Mosque guide');guide79.href=Locale52.guidePath()}
 document.body.classList.toggle('dark',dark);
 $('#top').innerHTML=el('home','<img alt="" src="qible.svg?v=71">Qible','brand')+'<nav class="navi">'+[['feature:compass','compass',T('Canlı kıble','Live Qibla')],['compare','compare',T('Karşılaştır','Compare')],['bookmarks','bookmark',T('Kaydedilenler','Saved')],['tools5','tools',T('Araçlar','Tools')]].map(([a,i,t],n)=>el(a,ic(i,18)+'<span>'+t+'</span>',n?'':'live52',t)).join('')+'</nav><div class="actions">'+ib('theme',dark?'sun':'moon',T('Temayı değiştir','Switch theme'))+ib('v33:guide','help',T('Nasıl kullanılır?','How to use Qible'),'icon guide52')+'<div class="bar"></div>'+el('lang',ic('world',18)+Locale52.tag()+ic('down',15),'lang',T('Dil','Language'))+'</div>';
 $('#searchbox').innerHTML=ic('search',21)+`<input autocomplete="off" aria-label="${T('Şehir, cami veya koordinat ara','Search cities, mosques or coordinates')}" id="query" enterkeyhint="search" aria-controls="results" placeholder="${T('Şehir, cami veya koordinat ara','Search cities, mosques or coordinates')}"><button id="clear280" type="button" aria-label="${T('Aramayı temizle','Clear search')}">${ic('x',18)}</button><kbd>/</kbd>`;
 const nav=$('#top .navi');
 nav.insertAdjacentHTML('afterbegin',el('feature:nearest67',ic('route67',19)+'<span>'+T('Yakınımda','Nearby')+'</span>','nearBtn97',Routes67.nearest()));
 let end=$('#end98');
 if(!end){end=document.createElement('button');end.id='end98';end.onclick=hideMenus;results.after(end)}
 end.textContent=T('Kapat','Close');
 const q=$('#query');q.onfocus=q.oninput=showResults;q.onkeydown=searchKeys;
 const clear=$('#clear280');
 clear.onpointerdown=e=>e.preventDefault();
 clear.onclick=e=>{e.stopPropagation();q.value='';q.focus({preventScroll:true});showResults();results.scrollTop=0};
 $('#tools').innerHTML=el('layers',ic('layers',19)+'<span>'+T('Katmanlar','Layers')+'</span>','floater layer',T('Katmanlar','Layers'))+'<div class="floater zoom">'+ib('plus','plus',T('Yakınlaştır','Zoom in'),'')+'<hr>'+ib('minus','minus',T('Uzaklaştır','Zoom out'),'')+'</div>'+ib('locate87','center',T('Konumumu kullan','My location'),'floater loc locate87',22);
 legendUI()
}
function legendUI(){
 $('#legend').innerHTML='<div class="key"><i class="dot"></i>'+inTol()+'</div><div class="key"><i class="dot warn"></i>'+outTol()+'</div><div class="bar"></div>'+el('tol',ic('sliders',17)+'±'+tol+'°','',T('Tolerans ayarları','Tolerance settings'))
}
const labels=[
 [4.95,2.62,'BEYOĞLU','major'],[4.63,3.09,'Galata'],[4.79,3.38,'Karaköy'],[4.67,3.83,'Eminönü'],[5.21,3.91,'Sarayburnu'],[4.998,4.054,'Gülhane Parkı','park'],[4.95,4.54,'Sultanahmet'],[4.19,4.25,'Beyazıt'],[3.68,4.04,'Aksaray'],[3.42,3.77,'FATİH','major'],[3.57,3.04,'Fener'],[3.31,2.87,'Balat'],[3.81,4.57,'Yenikapı'],[4.09,4.64,'Kumkapı'],[4.38,2.67,'Kasımpaşa'],[5.16,2.79,'Cihangir'],[5.43,2.6,'Kabataş'],[3.95,2.45,'Hasköy'],[4.68,2.46,'Tarlabaşı'],[3.06,4.04,'Haseki'],[3.46,4.46,'Cerrahpaşa'],[2.9,4.72,'Samatya'],[3.03,3.54,'Edirnekapı'],[3.8,3.55,'Zeyrek'],[4.1,3.19,'Haliç','water',50],[5.373,3.61,'İstanbul Boğazı','water',-63],[4.11,5.13,'Marmara Denizi','water',-5],[6.59,3.37,'ÜSKÜDAR','major'],[6.27,3.8,'Salacak'],[6.32,4.57,'Haydarpaşa'],[6.65,5.35,'KADIKÖY','major'],[6.26,2.15,'BEŞİKTAŞ','major'],[5.47,1.7,'Nişantaşı'],[4.12,2.06,'Okmeydanı'],[2.37,2.67,'Bayrampaşa'],[2.57,4.08,'Topkapı'],[1.66,5.15,'Zeytinburnu'],[3.03,1.71,'EYÜPSULTAN','major'],[2.67,3.29,'Karagümrük'],[6.27,4.16,'Harem'],[3.8,2.79,'Rahmi M. Koç Müzesi','park'],[4.81,4.02,'Sirkeci'],[5.13,3.22,'Tophane']
];
const cache=new Map(), landscape=()=>innerHeight<=530&&innerWidth>innerHeight;
const mapScale22=()=>Math.max((small()?305:Math.min(512,Math.max(320,W*.267)))*manualZoom,W/16384,H/16384);
function size(){
 W=map.clientWidth;H=map.clientHeight;screenX=W*.5;screenY=H*.5;
 S=mapScale22();
 fx=small()?W*.5:(W+card.offsetWidth+parseFloat(getComputedStyle(card).left)-80)/2;
 if(landscape())fx=(W+160)/2;
 if(!cardOpen)fx=W/2;
 fy=landscape()?H*.414:small()?(cardOpen?Math.max(144,(H-150)*.40):H*.45):H*.425;
 if(locked)centerOn(selectedPlace());
}
function centerOn(p){cx=p.x-(fx-screenX)/S;cy=p.y-(fy-screenY)/S}
function clampCenter(){cx=Math.max(-9506+screenX/S,Math.min(6878-screenX/S,cx));cy=Math.max(-6138+screenY/S,Math.min(10246-screenY/S,cy))}
// Opt-in timings only. Never send profile or location information.
let profile49=null;
function paint(){
 const measure=profile49,start=measure?performance.now():0;
 orbitUI.sync();clampCenter();Location76.draw();areaButton6();tiles5();map14.routes();heat5();
 const layerEnd=measure?performance.now():0;
 const p=selectedPlace(),[a,b]=position(p.x,p.y),mobile=small(),wide=landscape(),r=wide?Math.min(74,H*.205,W*.11):mobile?Math.min(88,W*.214,H*.131):Math.min(H*.157,W*.105,141);
 const beam=wide?Math.min(H*.442,157):mobile?Math.max(r+48,Math.min(H*.30,193,W*.409,H*.61-205)):Math.min(H*.402,348),qx=Math.sin(p.q*rad),qy=-Math.cos(p.q*rad);
 const spots=Location76.overlay()||[],texts=[];
 if(cardOpen&&layers.ray&&!p.aux){let [bx,by]=linePoint(p.q+sign(p),r*1.18);spots.push([a+bx,b+by,mobile?52:75])}
 if(cardOpen)spots.push([a,b,layers.ray?r+21:Footprint66.model(p)?r*.8+12:40]);
 function conflicts(x,y){
  for(let i=0;i<spots.length;i++){
   const p=spots[i],dx=p[0]-x,dy=p[1]-y;
   if(dx*dx+dy*dy<p[2]*p[2])return true
  }
  return false
 }
 function blocked30(x,y,width){
  for(let i=cardOpen?(layers.ray?2:1):0;i<spots.length;i++){
   if(Math.abs(x-spots[i][0])<width+13&&Math.abs(y-spots[i][1])<24)return true
  }
  return false
 }

 const pending29=Turkey20.region29(),pending30=Geo30.follow();
 Geo30.anticipate(pending29||pending30);
 const visible97=cardOpen?[p]:[];
 let visible28=0;
 const drawOne20=(item,i)=>{
  if(item.duplicate20)return;
  if(item.city||cardOpen&&selected===i||Math.abs(item.x-cx)*S>W*2||Math.abs(item.y-cy)*S>H*2)return;
  if(Math.abs(item.x-cx)*S<W/2&&Math.abs(item.y-cy)*S<H/2)visible28++;
  if(!item.featured&&!layers.all&&manualZoom<1.28&&!(selected===i&&!cardOpen))return;
  let [x,y]=position(item.x,item.y);if(mobile&&cardOpen&&!wide&&y>H-186||wide&&cardOpen&&y>H-163&&x<264)return;if(x<18||x>W-18||y<19||y>H-20||conflicts(x,y))return;
  if(x>W-174&&y<99||x>W-94&&y>H-245&&!mobile||!mobile&&cardOpen&&x<fx*2-W+102&&y<630||mobile&&y<80)return;
  if(cardOpen&&layers.ray&&(Math.abs((x-a)*qy-(y-b)*qx)<24&&y>b||Math.abs(x-a-qx*beam)<94&&Math.abs(y-b-qy*beam)<41))return;
  spots.push([x,y,item.featured&&!layers.all&&manualZoom<1.28?Math.max(48,Math.min(S*.26,115)):manualZoom>1.7?(mobile?41:39):74]);
  const source97=i<0?Turkey20.preview(-1-i):item;
  if(visible97.some(v=>Math.abs(v.lat-source97.lat)<.0011&&Routes67.same97(v,source97,metric6(v,source97).m))){spots.pop();return}
  visible97.push(source97);
  overlays9.pin(i,item,x,y)
 };
 if(layers.pins){pins28.each(places,cx,cy,W/(2*S),H/(2*S),drawOne20);Turkey20.visible(drawOne20)}
 const pinsEnd=measure?performance.now():0;
 if(layers.labels)(S>120?labels:[]).concat(map14.names()).forEach(([lng,lat,name,kind='',angle=0])=>{
  const [x,y]=position(lng,lat);if(x<12||x>W-12||y<13||y>H-17||x>W-178&&y<91||!mobile&&cardOpen&&x<fx*2-W+109&&y<590)return;
  const width=name.length*(kind?5:3.9);
  if(cardOpen&&Math.hypot(x-a,y-b)<r+width*.65&&layers.ray||blocked30(x,y,width)||texts.some(([u,v,w])=>Math.abs(x-u)<w+width+13&&Math.abs(y-v)<35))return;
  if(cardOpen&&layers.ray&&(Math.abs((x-a)*qy-(y-b)*qx)<width+15&&y>b||Math.abs(x-a-qx*beam)<width+80&&Math.abs(y-b-qy*beam)<35))return;
  if(cardOpen&&(layers.ray||Footprint66.model(p))&&Math.hypot(x-a,y-b)<r+width+16)return;
  if(!mobile&&cardOpen&&x<fx*2-W+width+98&&y<595||!mobile&&y>H-85&&Math.abs(x-W*.5-90)<210+width||x>W-width-80&&y>H-220)return;
  if(x<width||x>W-width||mobile&&y<78&&x<W-55||mobile&&cardOpen&&!wide&&y>H-180||wide&&cardOpen&&y>H-163&&x<258+width)return;
  texts.push([x,y,width]);overlays9.label(name,x,y,kind,angle)
 });
 overlays9.sweep();
 const busy30=pending29||pending30;
 areaStatus30(busy30,visible28);browse28(busy30?4:visible28);
 focusEl.hidden=!cardOpen;
 if(cardOpen){
  focusEl.style.transform=`translate(${a}px,${b}px)`;
  const stamp=[selected,Footprint66.context(p)?.path,archiveFor(p).length,p.axis,p.unknown,p.aux,p.q,p.delta,tol,r,beam,layers.ray,Locale52.current,dark,W,H].join('_');
  if(stamp!==focusEl.dataset.stamp||focusEl.path66!==p.outline){focusEl.path66=p.outline;focusEl.dataset.stamp=stamp;focusEl.innerHTML=heading(p,r,beam,qx,qy)}
  // The card repeats the bearing. Suppress the floating label at map edges.
  const tag=focusEl.querySelector('.beamtag');
  if(tag){
   const x=a+qx*beam,y=b+qy*beam;
   tag.style.visibility=x<78||x>W-78||y<24||y>H-24?'hidden':''
  }
 }
 $('[data-a=plus]').disabled=manualZoom>=9;$('[data-a=minus]').disabled=manualZoom<=.00055;
 if(measure){
  const end=performance.now();
  measure.paints++;
  measure.maxPaint=Math.max(measure.maxPaint,end-start);
  measure.tiles=Math.max(measure.tiles,layerEnd-start);
  measure.pins=Math.max(measure.pins,pinsEnd-layerEnd);
  measure.labels=Math.max(measure.labels,end-pinsEnd)
 }
}
function heading(p,r,beam,qx,qy){
 if(p.lat===21.4225&&p.lng===39.8262)return '<svg class="dial" width="28" height="28" viewBox="0 0 28 28"><circle cx="14" cy="14" r="10" fill="#214ccb" stroke="white" stroke-width="3"/></svg>';
 const provisional=Footprint66.context(p),shape=Footprint66.model(p)||provisional,building=Footprint66.svg(shape,r);
 const label=provisional?esc(Locale52.label(p)+' · '+T('Bina izi adayı','Possible building footprint')+' · '+qLabel()+' '+format(p.q)):shape?esc([Locale52.label(p),({de:'Gebäudeumriss',fr:'Emprise du bâtiment','zh-Hans':'建筑轮廓','zh-Hant':'建築輪廓'}[Locale52.current]||T('Bina izi','Building footprint')),qLabel()+' '+format(p.q),bLabel()+' '+format(p.axis),diffLabel()+' '+format(p.delta),statusName(p)].join(' · ')):'';
 const dial=shape?'class="dial dial66" role="img" aria-label="'+label+'"':'class="dial"';
 const line=2*Math.hypot(W,H),cap=r<76?10:small()?11:13;
 let d='';
 if(layers.ray){
  let ticks='';
  for(let i=0;i<360;i+=r<70?6:3){let big=i%30===0,medium=i%15===0;
   ticks+=`<path transform="rotate(${i})" d="M0 ${-r+4} v${big?12:medium?8:4}" stroke="currentColor" opacity="${big?.82:medium?.56:.36}" stroke-width="${big?1.8:1}"/>`
  }
  let coords=[T('K','N'),T('D','E'),T('G','S'),T('B','W')].map((n,i)=>`<text x="${Math.sin(i*Math.PI/2)*(r-(r<85?17:28))}" y="${-Math.cos(i*Math.PI/2)*(r-(r<85?17:28))+4.6}" fill="currentColor" font-size="${cap}" font-weight="680" text-anchor="middle">${n}</text>`).join('');
  d=`<svg ${dial} width="${2*r}" height="${2*r}" viewBox="${-r} ${-r} ${2*r} ${2*r}">
  <circle r="${r}" fill="${dark?'#34363e':'#ffffff'}" fill-opacity="${shape ? .72 : .39}" stroke="currentColor" stroke-width="1.2" stroke-opacity=".65"/>
  <circle r="${r-1}" fill="none" stroke="#ffffff" stroke-opacity=".72" stroke-width="1.3"/>
  ${shape?`<path d="M${-r*.91} 0H${r*.91}M0 ${-r*.91}V${r*.91}" stroke="currentColor" stroke-opacity=".12" stroke-width="1"/>`:''}
  ${ticks}${r<80?'':coords}${building}${sector(p,r)}
  <path d="M-5 ${-r+3}L0 ${-r-9}L5 ${-r+3}Z" fill="currentColor"/>
  <g transform="rotate(${p.q-180})">
  <path d="M0 0V${line}" stroke="white" stroke-width="5" opacity=".58"/><path d="M0 0V${line}" stroke="currentColor" stroke-width="2.6"/>
  <path d="M-8 ${r-11}l8 22 8-22-8 4z" fill="currentColor" stroke="white" stroke-width="1.4"/></g>
  ${interiorMark(p,r)}<circle r="${shape?r<85?3.8:5.2:7}" stroke="white" stroke-width="2" fill="currentColor"/></svg>
  ${labelAngle(p,r)}<div class="beamtag" style="left:${qx*beam}px;top:${qy*beam}px">${ic('kaaba',18)}${T('Kıble','Qibla')}<span>${format(p.q)}</span></div>`
 }
 if(shape){
  if(!layers.ray)d=`<svg class="dial dial66" role="img" aria-label="${esc(Locale52.label(p))}" width="${2*r}" height="${2*r}" viewBox="${-r} ${-r} ${2*r} ${2*r}"><circle r="${r*.8}" fill="var(--paper)" fill-opacity=".75"/>${building}</svg>`;
  return '<div class="origin">'+d+'</div>'
 }
 return '<div class="origin">'+d+`<div class="headpin" style="--scale:${Math.min(1,r/(small()?77:91))}">`+'<svg viewBox="0 0 60 60"><path fill="'+statusColor(p)+'" stroke="white" stroke-width="3.3" d="M30 57C25 51 6 42 6 25a24 23 0 1 1 48 0C54 42 35 51 30 57Z"/></svg>'+ic('mosque',32)+'</div></div>'
}
const qLabel=()=>T('Kıble yönü','Qibla bearing'),bLabel=()=>T('Bina ekseni','Building axis'),diffLabel=()=>T('Sapma','Deviation');
function diagram(p){
 return '<div class="missing66" aria-hidden="true">'+ic('photo',24)+'<span>'+Selected67.placeholder(p)+'</span></div>'
}
let sheetPlace97,level97=1;
const recent97=[];
function sheet97(p){
 if(!matchMedia('(max-width:760px) and (orientation:portrait)').matches)return;
 if(sheetPlace97!==p){sheetPlace97=p;level97=1}
 const actions=card.querySelector('.cardactions'),loc=card.querySelector('.location');
 if(!actions||!loc)return;
 const distance=Location76.get();
 if(distance&&p){const node=loc.querySelector('.place96');if(node)node.append(' · '+range6(metric6(distance,p).m))}

 const extra=document.createElement('div');extra.className='extra97';
 for(const b of [...actions.querySelectorAll('.secondary')]){
  const text=document.createElement('span');
  text.textContent=b.matches('.openLab,.rowIcon69')?T('Saf analizi','Row analysis'):b.getAttribute('aria-label')||b.title;
  b.append(text);extra.append(b)
 }
 const profile=loc.querySelector('[data-a="tab:1"]'),route=loc.querySelector('[data-a="route67"]');
 if(profile)actions.prepend(profile);
 if(route)actions.append(route);
 const grip=document.createElement('button');
 grip.className='grip97';grip.innerHTML='<i></i>';
 const more=ib('sheet97','down',T('Kart boyutunu değiştir','Resize card'),'toggle97',17);
 actions.insertAdjacentHTML('beforeend',more);
 const resize=document.createElement('button');resize.type='button';resize.className='map275';
 const strip=document.createElement('div');strip.className='strip275';strip.append(grip,resize);
 card.prepend(strip);card.append(extra);
 resize.onclick=()=>set(level97?0:1);
 grip.onkeydown=e=>{
  if(!['ArrowUp','ArrowDown','Home','End'].includes(e.key))return;
  e.preventDefault();set(e.key==='Home'?0:e.key==='End'?2:Math.max(0,Math.min(2,level97+(e.key==='ArrowUp'?1:-1))))
 };
 function set(v){
  level97=v;card.dataset.level97=v;card.scrollTop=0;
  resize.textContent=v?T('Haritayı genişlet','Expand map'):T('Kartı aç','Show card');
  resize.setAttribute('aria-expanded',String(v!==0));
  grip.setAttribute('aria-label',v===2?T('Kartı küçült','Collapse card'):T('Kartı genişlet','Expand card'));
  actions.querySelector('.toggle97').setAttribute('aria-expanded',v===2)
 }
 set(level97);
 let y=null,moved=false;
 grip.onpointerdown=e=>{y=e.clientY;moved=false;grip.setPointerCapture(e.pointerId)};
 grip.onpointercancel=()=>{y=null};
 grip.onpointerup=e=>{
  if(y!=null&&Math.abs(y-e.clientY)>18){moved=true;set(Math.max(0,Math.min(2,level97+(y>e.clientY?1:-1))))}
  y=null
 };
 grip.onclick=e=>{if(!moved||!e.detail)set(level97===2?1:level97+1);moved=false};
 actions.querySelector('.toggle97').onclick=()=>set(level97===2?1:2)
}
function cardUI(){
 delete card.dataset.level97;card.classList.remove('indoor121');
 document.body.classList.toggle('noCard',!cardOpen);card.hidden=!cardOpen;
 Selected67.activate(cardOpen?selectedPlace():null);
 if(!cardOpen)return;
 Geometry131.selectedCard(selectedPlace());
 card.classList.toggle('unknown5',!!selectedPlace().unknown);if(selectedPlace().unknown){card.innerHTML=profile5(selectedPlace());Covers19.update();return}
 const p=selectedPlace(),ok=valid(p),s=saved.includes(selected);
 const save=cls=>ib('save','bookmark',s?T('Kaydı kaldır','Remove from saved'):T('Kaydet','Save'),cls+(s?' saved':''),21,s);
 const cover=Selected67.display(p)[0];card.classList.toggle('indoor121',!!cover?.inside121);const source72=!cover&&Selected67.photoSource(p);
 const actions=`<div class="flex cardactions">${el('detail',ic('analysis',18)+T('Detaylı analiz','Analysis'),'primary')}${Process68.action(p)}${save('secondary mobile')}${ib('share','share',T('Paylaş','Share'),'secondary',19)}</div>`;
 card.innerHTML=`<div class="cover">${source72||`<button class="openPhoto" data-a="detail" aria-label="${T('Detaylı analizi aç','Open analysis')}">${imageFor(p)}</button>`}${cover?.facade65?link(cover.url,esc(cover.by)+' · '+esc(cover.provider69||cover.license)+' ↗','credit65'):''}${ib('closecard','x',T('Kapat','Close'),'icon',18)}</div>
 <div class="panel"><div class="row cardtitle"><div><h1>${el('detail',esc(Locale52.label(p)),'name101')}</h1><div class="location"><span class="place96">${ic('location',16)}${esc(loc5(p))}</span>${el('tab:1',ic('building',15)+Selected67.profileLabel(),'route67')}${Routes67.available(p)?Routes67.routeButton():''}</div></div>${save('icon')}${ib('closecard','x',T('Kapat','Close'),'icon mobile dismiss',19)}</div>
 ${typeof Names50==='undefined'?'':Names50.badge(p)}<div class="rule"></div>${p.aux||!Number.isFinite(p.axis)?'<div class="muted">'+(Number.isFinite(p.q)?'<strong class="bearing263">'+qLabel()+' '+format(p.q)+'</strong> · ':'')+(p.aux?auxMessage():T('Bina ekseni bilinmiyor','Building axis unavailable'))+'</div>':`<div class="stats">
 <div class="metric"><div class="statname">${ic('compass',19)}${qLabel()}</div><strong>${format(p.q)}</strong></div>
 <div class="metric"><div class="statname">${ic('building',19)}${p.liveLabel?T('Son eksen','Combined axis'):bLabel()}</div><strong>${format(p.axis)}<span class="opposite22"> ↔ ${format(Optics.wrap(p.axis+180))}</span></strong></div>
 <div class="metric"><div class="statname">${ic('angle',19)}${T('Bina ekseni farkı','Building offset')}</div><div class="tags"><span class="inside ${ok?'':'out'}">${ok?ic('ok',14):''}${ok?inTol():outTol()}</span><strong class="delta ${ok?'':'out'}">${format(p.delta)}</strong></div></div></div>
 <div class="mobile smallstats"><span>${qLabel()} <b>${format(p.q)}</b></span><strong class="${ok?'':'out'}">${T('Bina farkı','Building gap')} ${format(p.delta)}</strong></div>`}${p.source131?'<div class="source131">'+link('https://www.openstreetmap.org/'+(p.type==='relation'?'relation':'way')+'/'+p.source131,'© OpenStreetMap ↗')+' · '+T('Bina izinden hesaplandı. Saf yönü ölçülmedi.','Based on footprint. Prayer rows not measured.')+'</div>':''}${summaryLine(p)}${typeof Trust33==='undefined'?'':Trust33.badge(p)}${small()?'':actions}</div>${small()?actions:''}`;
 sheet97(p);Covers19.update();
}
let flyFrame=0;
function stopFly(){cancelAnimationFrame(flyFrame);flyFrame=0}
// Keep a deliberate pan/zoom level for every subsequent building selection.
let zoomChosen69=false;
function moveTo(i,zoom=true){
 cancelTap78();
 if(i<0)return Turkey20.pick(-1-i);
 stopFly();const fromX=cx,fromY=cy,fromScale=S,was=selected;

 if(places[i]&&!places[i].city&&Routes67.available(places[i])){
  const old=recent97.indexOf(i);if(old>=0)recent97.splice(old,1);recent97.unshift(i);recent97.length=Math.min(8,recent97.length)
 }
 selected=i;if(Turkey20.number(places[i])!=null)Turkey20.start();Turkey20.attach(i);cardOpen=true;locked=true;hideMenus();if(dlg.open)dlg.close();
 if(zoom&&selectedPlace().city){manualZoom=selectedPlace().zoom130??.48;zoomChosen69=false}
 else if(zoom&&!zoomChosen69)manualZoom=1;
 cardUI();size();clampCenter();
 const x=cx,y=cy,scale=S,dist=Math.hypot(fromX-x,fromY-y)*S;
 if(!orbitUI.active&&was!==i&&dist>10&&dist<Math.hypot(W,H)*1.6&&!matchMedia('(prefers-reduced-motion: reduce)').matches){
  const start=performance.now(),duration=Math.min(475,235+dist*.23);
  const step=now=>{
   const t=Math.min(1,Math.max(0,(now-start)/duration)),k=(1-t)**3;
   cx=x+(fromX-x)*k;cy=y+(fromY-y)*k;S=scale+(fromScale-scale)*k;paint();
   flyFrame=t<1?requestAnimationFrame(step):0
  };step(start);
 }else paint();
 remember5();history.replaceState({},'',location.pathname+location.search+(selectedPlace().type==='point'&&selectedPlace().id===0?'#location':hash5(selectedPlace()))+(orbitUI.interior?'-ic':orbitUI.active?'-3d':''))
}
function zoomBy(z,x=screenX,y=screenY,dx=0,dy=0){
 cancelTap78();stopFly();zoomChosen69=true;let origX=cx+(x-screenX)/S,origY=cy+(y-screenY)/S;
 manualZoom=Math.max(.00055,Math.min(9,manualZoom*z));locked=false;S=mapScale22();cx=origX-(x+dx-screenX)/S;cy=origY-(y+dy-screenY)/S;queuePaint()
}
let drag=new Map(),gestureBounds22;
// A short, stationary primary press on the background releases the selection.
// Keep a small double-click window so zoom gestures never close the card.
let tap78=null,release78;
function cancelTap78(){
 tap78=null;clearTimeout(release78);release78=undefined
}
function hasSelection78(){return cardOpen||Location76.paired()}
function dismiss78(){
 cancelTap78();
 if(!hasSelection78())return;
 Location76.endPair();
 stopFly();cardOpen=false;locked=false;
 cardUI();size();paint()
}
function within78(e){
 return tap78&&e.pointerId===tap78.id&&Math.hypot(e.clientX-tap78.x,e.clientY-tap78.y)<=tap78.slop
}
// Coalesce all normal paints. A regional batch may arrive while animation
// callbacks are throttled. Only a stationary, visible map can use the timer.
let regionalDeadline42;
function flush42(){
 frame=0;clearTimeout(regionalDeadline42);regionalDeadline42=0;paint();
 if(!drag.size&&typeof releasePan65==='function')releasePan65()
}
function queuePaint(regional){
 if(!frame)frame=requestAnimationFrame(flush42);
 // A throttled frame scheduler should not hold back a pan or fresh markers.
 const compact64=typeof W==='number'&&W>0&&W<=600;
 if((regional===true||compact64)&&!regionalDeadline42&&!document.hidden&&(compact64||!drag.size)){
  regionalDeadline42=setTimeout(()=>{
   regionalDeadline42=0;
   if(!frame||(!compact64&&drag.size)||document.hidden)return;
   cancelAnimationFrame(frame);flush42()
  },compact64?48:90)
 }
}
map.onpointerdown=e=>{
 cancelTap78();
 const bare=box.hidden&&results.hidden;
 hideMenus();if(e.target.closest('button,a,input,[role="button"]')||e.button!==0)return;
 if(bare&&hasSelection78()&&!orbitUI.active&&e.isPrimary!==false&&!drag.size)
  tap78={id:e.pointerId,x:e.clientX,y:e.clientY,slop:e.pointerType==='touch'?9:5,time:e.timeStamp,index:selected};
 stopFly();gestureBounds22=map.getBoundingClientRect();map.setPointerCapture(e.pointerId);roam28.cancel();drag.set(e.pointerId,[e.clientX,e.clientY]);map.classList.add('dragging');
};
map.onpointermove=e=>{
 if(!drag.has(e.pointerId))return;
 if(within78(e))return;
 tap78=null;
 let [x,y]=drag.get(e.pointerId);locked=false;
 if(drag.size===1){cx-=(e.clientX-x)/S;cy-=(e.clientY-y)/S;queuePaint()}
 else if(drag.size===2){let [a,b]=Array.from(drag).find(k=>k[0]!==e.pointerId)[1];const bounds=gestureBounds22,len=Math.hypot(a-x,b-y);if(len>8)zoomBy(Math.hypot(a-e.clientX,b-e.clientY)/len,(a+x)/2-bounds.left,(b+y)/2-bounds.top,(e.clientX-x)/2,(e.clientY-y)/2)}
 drag.set(e.pointerId,[e.clientX,e.clientY]);
};
map.onpointercancel=map.onlostpointercapture=map.onpointerup=e=>{
 if(!drag.delete(e.pointerId))return;
 const hit=e.type==='pointerup'&&!drag.size&&within78(e)&&e.timeStamp-tap78.time<480&&tap78;
 tap78=null;
 if(!drag.size){map.classList.remove('dragging');queuePaint()}
 if(hit)release78=setTimeout(()=>{
  release78=undefined;
  if(selected===hit.index&&hasSelection78()&&!drag.size&&!dlg.open&&!labNode.open&&!orbitUI.active&&box.hidden&&results.hidden)dismiss78()
 },220)
};
window.addEventListener('blur',cancelTap78);
map.addEventListener('wheel',e=>{e.preventDefault();zoomBy(Math.exp(-Math.min(110,Math.max(-110,e.deltaY))*.0024),e.clientX-map.getBoundingClientRect().left,e.clientY-map.getBoundingClientRect().top)},{passive:false});
map.ondblclick=e=>{if(!e.target.closest('button'))zoomBy(1.35,e.clientX-map.getBoundingClientRect().left,e.clientY-map.getBoundingClientRect().top)};
const norm=s=>s.toLocaleLowerCase('tr').replaceAll('ı','i').normalize('NFD').replace(/[\u0300-\u036f]/g,'');
const entry=i=>{let p=i<0?Turkey20.preview(-1-i):places[i];const fix=Location76.get();return el('pick:'+i,'<i>'+ic('mosque',21)+'</i><span>'+esc(Locale52.label(p))+'<small>'+esc([loc5(p),UX120.address(p),fix?range6(metric6(fix,p).m):''].filter(Boolean).join(' · '))+Interest131.mark(p)+'</small></span>','searchrow')};
let cursor=-1,hits=[];
function fit98(){
 if(results.hidden)return;
 const v=window.visualViewport;
 const bottom=v?v.offsetTop+v.height:innerHeight;
 const available=Math.min(innerHeight,bottom)-results.getBoundingClientRect().top-14;
 results.style.setProperty('--room98',Math.max(64,Math.floor(available))+'px')
}
window.visualViewport?.addEventListener('resize',fit98);
window.visualViewport?.addEventListener('scroll',fit98);
new MutationObserver(fit98).observe(results,{attributes:true,attributeFilter:['hidden']});
function showResults(){
 near6=null;roam28.cancel();
 $('#area6').hidden=true;box.hidden=true;menu='';cursor=-1;let q=norm($('#query').value.trim());
 stop5();if(q){if(!Turkey20.failed())Turkey20.start();results.hidden=false;results.innerHTML=local5(q);results.scrollTop=0;return}
 if(typeof Atlas45!=='undefined')Atlas45.clear();
 hits=places.slice(0,7).map((_,i)=>i).sort((a,b)=>Interest131.score(places[b].type[0]+places[b].id)-Interest131.score(places[a].type[0]+places[a].id));
 results.hidden=false;results.innerHTML='<div class="sectiontitle">'+(q?(hits.length+' '+T('sonuç','results')):T('İstanbul · Öne çıkan camiler','Istanbul · Featured mosques'))+'</div>'+hits.slice(0,q?hits.length:7).map(entry).join('')+(!hits.length?'<p class="muted" style="padding:8px">'+T('İstanbul pilotundaki 504 kayıtta eşleşme bulunamadı.','No matches in this 504-record Istanbul pilot.')+'</p>':'');
}
function searchKeys(e){
 if(e.isComposing)return;
 const rows=$$('#results button:not([data-a^="filter97:"])');if(!rows.length)return;
 if(e.key==='ArrowDown'||e.key==='ArrowUp'){e.preventDefault();cursor=(cursor<0&&e.key==='ArrowUp')?rows.length-1:(cursor+(e.key==='ArrowDown'?1:-1)+rows.length)%rows.length;rows.forEach((r,i)=>r.classList.toggle('focused',cursor===i));rows[cursor].scrollIntoView({block:'nearest'})}
 if(e.key==='Enter'&&!e.isComposing){e.preventDefault();if(cursor<0&&rows.length===1&&rows[0].dataset.a==='world:lookup'&&results.querySelector('[role=status]'))return;rows[Math.max(0,cursor)].click()}
}
function hideMenus(){if(typeof Atlas45!=='undefined')Atlas45.clear();near6=null;stop5();menu='';box.hidden=true;results.hidden=true;const q=$('#query');if(q){q.value='';q.blur()}areaButton6();queuePaint()}
function showMenu(id){
 const last=menu;hideMenus();if(id===last)return;menu=id;
 box.className='surface '+({tol:'tol',lang:'langpick'}[id]||'');box.hidden=false;
 const sub=t=>'<div class="row"><h3>'+t+'</h3>'+ib('hide','x',T('Kapat','Close'),'icon',18)+'</div>';
 if(id==='layers')box.innerHTML=sub(T('Harita katmanları','Map layers'))+el('tol',ic('sliders',17)+T('Tolerans','Tolerance')+' ±'+tol+'°','choice')+[['pins',T('Camiler','Mosques')],['auto28',T('Yaklaşık bölgeyi OSM ile sorgula','Query OSM for approximate area')],['all',T('Arşiv kayıtları','Archive records')],['ray',T('Kıble çizgisi','Qibla line')],['labels',T('Yer adları','Place names')],['ferry',T('Deniz ulaşım hatları','Ferry routes')],['mono',T('Siyah beyaz','Monochrome')]].map(([k,t])=>`<button class="choice" data-a="layer:${k}" aria-pressed="${layers[k]}">${t}<em></em></button>`).join('')+el('about',ic('help',18)+T('Harita hakkında','About this map'),'choice');
 if(id==='lang')box.innerHTML=Locale52.menu();
 if(id==='tol'){
 box.innerHTML=sub(T('Sapma toleransı','Angle tolerance'))+`<div class="row" style="margin-top:12px"><span class="muted">${T('Eşik','Threshold')}</span><strong id="tv">±${tol}°</strong></div><input type="range" min="1" max="45" value="${tol}" aria-label="${T('Tolerans','Tolerance')}"><div class="split muted"><span>1°</span><span>45°</span></div><div class="muted" id="tolinfo"></div>`;
 const output=()=>{$('#tolinfo').innerHTML='<p style="margin-top:10px"><i class="dot"></i> '+inTol()+' · '+places.filter(p=>!p.aux&&valid(p)).length+'</p><p><i class="dot warn"></i> '+outTol()+' · '+places.filter(p=>!p.aux&&!valid(p)).length+'</p>'};output();
 $('#popover input').oninput=e=>{tol=+e.target.value;write('tol',tol);$('#tv').textContent='±'+tol+'°';legendUI();cardUI();paint();output();remember5();history.replaceState({},'',location.pathname+location.search+(selectedPlace().type==='point'&&selectedPlace().id===0?'#location':hash5(selectedPlace()))+(orbitUI.interior?'-ic':orbitUI.active?'-3d':''))}
 }
}
const method=()=>T('Kıble yönü, gerçek kuzeyden saat yönünde Kabe’ye uzanan büyük dairenin başlangıç açısıdır. Bina ekseni için haritadaki yapı izini çevreleyen en küçük alanlı dikdörtgenin kıbleye yakın ekseni kullanılır.','The qibla bearing is the initial great-circle bearing toward the Kaaba, clockwise from true north. The building axis is the nearer axis of the minimum-area rectangle around the mapped footprint.');
const caveat=()=>T('Geometrik tahmin, mihrap ve iç mekan yönünden farklı olabilir. Tolerans yalnızca bu haritanın görsel sınıflandırmasını belirler.','This geometric estimate may differ from the mihrab or interior orientation. Tolerance controls the map classification only.');
let modal='';
function openModal(id){
 hideMenus();modal=id;if(id==='detail'){showDetail();return}dlg.classList.remove('review');
 let p=selectedPlace(),h='',s='';
 if(id==='bookmarks'){h=T('Kaydedilenler','Saved');s=saved.length?saved.map(entry).join(''):'<p>'+T('Cami kartındaki yer imi simgesine dokunarak favorilerini bu cihazda saklayabilirsin.','Use the bookmark on a mosque card to save it to this device.')+'</p>'}
 if(id==='bookmarks'&&recent97.some(i=>!saved.includes(i)))s+='<h3 class="recent97">'+T('Bu oturumda açılanlar','Recently viewed this session')+'</h3>'+recent97.filter(i=>!saved.includes(i)).map(entry).join('');
 if(id==='compare')return Tools87.open('compare');
 if(id==='about'){
 const intro=Locale52.intro;
 h=intro[3];s='<p class="intro84">'+intro[1]+'</p><p class="intro84">'+intro[2]+'</p>'+Fast70.credit()+'<details class="method84"><summary>'+intro[4]+'</summary><p>'+method()+'</p><p>'+caveat()+'</p><p class="muted">'+T('Harita ve yapı verisi','Map and building data')+' · <a href="https://openfreemap.org/" target="_blank">OpenFreeMap</a> · <a href="https://openmaptiles.org/" target="_blank">OpenMapTiles</a> · <a href="https://www.openstreetmap.org/copyright" target="_blank">© OpenStreetMap contributors, ODbL</a> · '+T('16 Kasım ve 19–24 Aralık 2026 veri paketleri · Geofabrik. İstanbul, Paris, Kahire, Londra ve Berlin çevresi için BBBike kesitleri kullanıldı. Kayıt sayısı aynı yerin birden çok harita nesnesini içerebilir. Tüm kayıtları Katmanlar menüsünden açabilirsin. Fotoğraf kaynakları cami künyesinde yer alır.','November 16 and December 19–24, 2026 datasets · Geofabrik. BBBike extracts cover five metropolitan areas. Multiple records may refer to one site. Use Layers to show additional records. See each mosque profile for photo credits.')+'</p><p class="muted"><a href="https://www.geonames.org/" target="_blank">GeoNames CC BY 4.0</a> · Natural Earth · <a href="https://github.com/microsoft/GlobalMLBuildingFootprints" target="_blank" rel="noopener">Microsoft Global ML Building Footprints</a> · <a href="https://cdla.dev/permissive-2-0/" target="_blank" rel="noopener">CDLA Permissive 2.0</a></p></details>'
 }
 if(id==='about')s+='<p><a href="'+(english?'/en/qibla-direction/':'/tr/kible-yonu/')+'">'+T('Şehir rehberleri','City guides')+'</a> · <a href="'+(english?'/en/mosques-near-me/':'/tr/yakinimdaki-camiler/')+'">'+T('Yakındaki camiler','Nearby mosques')+'</a> · <a href="'+(english?'/en/data-sources/':'/tr/veri-kaynaklari/')+'">'+T('Veri kaynakları','Data sources')+'</a> · <a href="/classic/">'+T('Klasik harita','Classic map')+'</a></p>';
 if(id==='share')return showReport8();
 dlg.innerHTML='<div class="dialogbody"><div class="row"><h2>'+h+'</h2>'+ib('close','x',T('Kapat','Close'))+'</div>'+s+'</div>';
 if(!dlg.open)dlg.showModal();dlg.scrollTop=0
}
let toastTimer;
function toast(t,duration=2000){clearTimeout(toastTimer);$('#toast').textContent=t;$('#toast').style.display='block';toastTimer=setTimeout(()=>$('#toast').style.display='none',duration)}
document.addEventListener('pointerdown',e=>{
 if(!map.contains(e.target))cancelTap78();
 if(!e.target.closest('#searchbar')&&!results.hidden)hideMenus();
 if(!e.target.closest('#popover,.layer,.lang,#legend')&&!box.hidden)hideMenus();
});
// Only predefined event names and modes. Never send map hashes, IDs, coordinates or searches.
function metric80(event,fields={}){
 if(!['qible.app','www.qible.app'].includes(location.hostname)||typeof window.gtag!=='function')return;
 try{window.gtag('event',event,{...fields,release_version:document.querySelector('meta[name="qible-release"]')?.content,page_location:location.origin+location.pathname})}catch{}
}
document.addEventListener('click',async e=>{
 const referral=e.target.closest('a[data-editorial79]');
 if(referral&&referral.hostname==='guzingoksu.com'){
  metric80('editorial_outbound_click',{surface:referral.dataset.editorial79,link_domain:referral.hostname})
 }
 if(e.target===dlg){dlg.close();return}
 const btn=e.target.closest('button[data-a]');if(!btn)return;
 const [a,b]=btn.dataset.a.split(':');
 if(a==='scan128')return UX120.contribute(selectedPlace(),true);
 if(a==='correct120')return UX120.contribute(selectedPlace());
 if(a==='filter97'){
  if(b==='unnamed')unknown102=!unknown102;else if(b==='distance')order97=!order97;else onlySaved97=!onlySaved97;
  showResults();results.querySelector('[data-a="filter97:'+b+'"]')?.focus({preventScroll:true});return
 }
 if(a==='pick'){Interest131.select(+b,!!btn.closest('#results')&&!!$('#query').value.trim());metric80('mosque_select');if(orbitUI.active)orbitUI.flip(false);moveTo(+b)}
 if(a==='feature'&&b==='compass')metric80('live_compass_open');
 if(a==='tab'&&b==='1')metric80('mosque_profile_open');
 if(a==='start68')metric80('row_analysis_request');
 if(a==='route67')return Routes67.open();
 if(a==='retry67'){Selected67.activate(selectedPlace(),true);const s=Selected67.state(selectedPlace());if(s)Selected67.redraw(s);return}
 if(a==='start68')return Process68.start(selectedPlace());
 if(a==='preview67')return Selected67.preview(b);
 if(a==='home'){if(orbitUI.active)orbitUI.flip(false);moveTo(0)}
 if(a==='zoom101'){
  const b=e.target.closest('button');
  b.setAttribute('aria-expanded',String(b.getAttribute('aria-expanded')!=='true'));return
 }
 if(a==='retryGPS101'){dlg.close();return Location76.mapRequest()}
 if(a==='locate87')return Location76.mapRequest();
 if(a==='center')moveTo(selected);
 if(a==='closecard')return dismiss78()
 if(a==='plus'||a==='minus'){const stay=locked;zoomBy(a==='plus'?1.28:1/1.28,...(locked&&cardOpen?[fx,fy]:[screenX,screenY]));locked=stay}
 if(a==='save'){
 const was=saved.includes(selected);saved=was?saved.filter(v=>v!==selected):[selected,...saved];write('saved',saved.filter(i=>i<atlasN));write('savedWorld5',saved.filter(i=>i>=atlasN).map(i=>dbKey(places[i])));remember5();cardUI();toast(was?T('Kaydedilenlerden kaldırıldı','Removed from saved'):T('Cami kaydedildi','Mosque saved'))
 }
 if(['theme','lang'].includes(a)&&dlg.open&&modal==='tools87')dlg.close();
 if(a==='theme'){dark=!dark;write('dark',dark);topUI();paint()}
 if(['tol','lang','layers'].includes(a)){
  if(b!==undefined){english=Locale52.select(b,null,navigator.languages||[navigator.language])!=='tr';write('locale52',b);hideMenus();topUI();cardUI();paint()}
  else showMenu(a)
 }
 if(a==='layer'){layers[b]=!layers[b];if(b==='auto28')write('auto28',layers.auto28);if(b==='ferry')write('ferry14',layers.ferry);if(b==='all'&&layers.all){layers.pins=true;$('#popover [data-a="layer:pins"]').setAttribute('aria-pressed',true)}btn.setAttribute('aria-pressed',layers[b]);map.classList.toggle('mono',layers.mono);paint()}
 if(['about','share','detail','bookmarks','compare'].includes(a))openModal(a);
 if(a==='hide')hideMenus();if(a==='close')dlg.close();
 if(a==='copy'){const input=$('.copy');input.select();try{await navigator.clipboard.writeText(input.value);btn.textContent=T('Kopyalandı','Copied')}catch{btn.textContent=document.execCommand('copy')?T('Kopyalandı','Copied'):T('Seçili bağlantıyı kopyala','Copy the selected text')}}
});
window.addEventListener('keydown',e=>{
 if(dlg.open||labNode.open||$("#tr20").open)return;
 if(e.key==='Escape'){
  const bare=box.hidden&&results.hidden&&!e.target.matches('input,textarea,select');
  hideMenus();if(bare&&hasSelection78()&&!orbitUI.active)dismiss78();return
 }
 if(e.target.matches('input,select'))return;
 if(e.key==='/'){e.preventDefault();$('#query').focus()}
 if(['ArrowLeft','ArrowRight','ArrowDown','ArrowUp'].includes(e.key)){e.preventDefault();locked=false;cx+=((e.key==='ArrowRight')-(e.key==='ArrowLeft'))*75/S;cy+=((e.key==='ArrowDown')-(e.key==='ArrowUp'))*75/S;paint()}
 if(e.key==='+'||e.key==='-')zoomBy(e.key==='+'?1.2:1/1.2)
});
function preferredLanguage(){
 const path=location.pathname.match(/^\/(tr|en)(?:\/|$)/i);
 const q=new URLSearchParams(location.search);
 const lang=path?.[1]||q.get('hl')||q.get('lang');
 return ['tr','en','fr','de','zh-Hans','zh-Hant','ko'].includes(lang)?lang:null
}
// Old Qible and guide links use #city/lat/lng/zoom, even without a city name.
function legacyView(){
 const parts=location.hash.slice(1).split('/');
 if(parts.length!==4||!parts.slice(1).every(v=>/^-?\d{1,3}(?:\.\d{1,12})?$/.test(v)))return false;
 const [,lat,lng,z]=parts.map(Number);
 if(Math.abs(lat)>85.05113||Math.abs(lng)>180||z<0||z>22)return false;
 cardOpen=false;locked=false;
 const base=small()?305:Math.min(512,Math.max(320,map.clientWidth*.267));
 manualZoom=Math.min(9,Math.max(.00055,256*2**(z-14)/base));
 [cx,cy]=xy5(lat,lng);
 return true
}
function readLink(){if(legacyView())return;if(link5())return;
 const m=location.hash.replace(/-(?:saf|3d|kaynak|ic|sehir|kiyas|tarih|pusula|analiz|kanit|siralama|rapor|goruntu|paris|deney|yeni|foto28|test27|incele27|tarama|sayilar|avm|turkiye|merkez|guven|oneriler|ekle)$/,"").match(/^#(\d+)-(\d+)$/);if(m&&+m[1]<=places.length&&+m[1]>0&&+m[2]<=45&&+m[2]>=1){selected=+m[1]-1;tol=+m[2]}
}
async function init(){
 places=atlasData;places.forEach(p=>{calc(p);inputModel(p)});init5();readLink();
 topUI();cardUI();size();paint();
 window.addEventListener('resize',()=>{stopFly();cardUI();size();paint()});
 window.addEventListener('hashchange',()=>{const deep=location.hash.split("-").at(-1);if(board8)exitBoard8();if(report8)exitReport8();if(labNode.open)labNode.close();if(legacyView()){stopFly();hideMenus();cardUI();size();paint();return}readLink();legendUI();moveTo(selected);applyDeep(deep);if(['kiyas','sehir','tarih','pusula','analiz','kanit','siralama','rapor'].includes(deep))history.replaceState({},'',location.pathname+location.search+hash5(selectedPlace())+'-'+deep)})
}
