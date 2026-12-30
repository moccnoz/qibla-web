// Geographic calculations are independent of the map projection and screen zoom.
const metric6=(p,b)=>{
 const a=p.lat*rad,c=b.lat*rad,l=(b.lng-p.lng)*rad;
 const h=Math.sin((a-c)/2)**2+Math.cos(a)*Math.cos(c)*Math.sin(l/2)**2;
 return {m:12742017.6*Math.asin(Math.sqrt(Math.min(1,h))),bearing:Math.atan2(Math.sin(l)*Math.cos(c),Math.cos(a)*Math.sin(c)-Math.sin(a)*Math.cos(c)*Math.cos(l))}
};
function area6(center,radius){
 const rows=[];
 const [mx,my]=xy5(center.lat,center.lng);
 const span=radius/(2400*Math.max(.075,Math.cos(center.lat*rad)))*1.15;
 pins28.each(places,mx,my,Math.abs(center.lng)+span/45>=180?17000:span,span,(p,i)=>{
  if(p.duplicate20||p.city||p.tags?.['tower:type']==='minaret'||Math.abs(p.lat-center.lat)>radius/110000)return;
  p=Turkey20.measured(p);
  const d=metric6(center,p);
  if(d.m<=radius)rows.push({...d,p,i,deg:!p.aux&&Number.isFinite(p.baseAxis)?Math.abs(Optics.ax(p.baseAxis-p.q)):null})
 });
 Turkey20.near(center,radius,rows);
 return rows.sort((a,b)=>a.m-b.m)
}
function stats6(rows,t){
 const values=rows.map(x=>x.deg).filter(Number.isFinite).sort((a,b)=>a-b),n=values.length,inside=values.filter(x=>x<=t).length;
 return {n,inside,unknown:rows.length-n,median:n?(values[Math.floor((n-1)/2)]+values[n>>1])/2:null,rate:n?100*inside/n:null}
}
const aliases6={104515:'mecca makka',109223:'medina al madinah',745044:'constantinople',2643743:'londra',360630:'kahire',750269:'bursa'};
const ids6=new Map(),normalize6=v=>fold5(String(v).replace(/[\u064b-\u065f\u0670\u0640]/g,'').replace(/[أإآ]/g,'ا').replace(/ى/g,'ي'));
const name6=p=>english?p.n:({745044:'İstanbul',104515:'Mekke',109223:'Medine',2643743:'Londra',360630:'Kahire',3191281:'Saraybosna'})[p.id]||p.n;
function city6([n,cc,lat,lng,id,pop,other],codes){
 const country=codes[cc]??=normalize6([cc,tr5.of(cc),en5.of(cc),({GB:'uk england ingiltere',US:'usa abd',AE:'uae bae',SA:'ksa',DE:'deutschland',TR:'turkiye'})[cc]].join(' '));
 const [x,y]=xy5(lat,lng),main=normalize6(n),alt=normalize6((aliases6[id]||'')+' '+other);
 const p={n,cc,lat,lng,x,y,id,type:'city',pop,main,alt,words:main+' '+alt+' '+country};
 ids6.set(id,p);return p
}
function typo6(x,y){
 if(Math.abs(x.length-y.length)>1)return false;
 if(x.length<y.length)return typo6(y,x);
 let i=0;while(i<y.length&&x[i]===y[i])i++;
 if(x.length!==y.length)return x.slice(i+1)===y.slice(i);
 return x.slice(i+1)===y.slice(i+1)||(x[i]===y[i+1]&&x[i+1]===y[i]&&x.slice(i+2)===y.slice(i+2))
}
function match6(query,city=true){
 const raw=normalize6(query).slice(0,120),parts=raw.split(' '),list=city?cities5:places;
 if(!raw)return [];
 const ranked=[],close=[];
 const candidates=city&&cityIndex28&&cities5===cityIndex28.rows?cityIndex28.ix.shortlist(parts):null;
 for(let i=0,n=candidates?candidates.length:list.length;i<n;i++){
  const p=list[candidates?candidates[i]:i];
  if(!city){
   if(p.duplicate20||p.city||p.tags['tower:type']==='minaret')continue;
   if((!p.foreign||p.cc==='TR')&&parts.some(k=>Turkey20.room.test(k))&&!/\bmesci[dt]/.test(normalize6(p.n)))continue;
   if(!p.search6){
    p.main=normalize6(p.n);
    p.search6=normalize6([p.words,p.atlasCity,aliases6[p.region18],p.tags['addr:street'],p.tags['addr:district'],p.tags['addr:suburb'],p.tags['addr:neighbourhood'],...Object.entries(p.tags).filter(([k])=>k.includes('name')).map(([,v])=>v),p.foreign?'':'Türkiye Turkey TR',p.id===places[1]?.id?'Blue Mosque Sultan Ahmed Mosque':'',p.id===places[2]?.id?'Hagia Sophia Ayasofya':''].join(' '))
   }
  }
  const words=city?p.words:p.search6;
  if(!parts.every(k=>words.includes(k)||!city&&Places18.words.test(k))){
   if(!city&&raw.length>=5&&parts.length===1&&!ranked.length&&p.main.split(' ').some(x=>typo6(x,raw)))close.push(p);
   continue
  }
  const score=p.main===raw||city&&(' '+p.alt+' ').includes(' '+raw+' ')?5:p.main.startsWith(raw)?4:p.main.includes(raw)?3:parts.includes(p.main)?2:1;
  ranked.push({p,score})
 }
 if(!ranked.length){
  if(city&&raw.length>=5&&parts.length===1)for(const p of list)if(typo6(p.main,raw))close.push(p);
  close.fuzzy=true;return close
 }
 return ranked.sort((a,b)=>b.score-a.score||(b.p.pop||0)-(a.p.pop||0)).map(r=>r.p)
}
let current6=null,near6=null,radius18=3000,gaps18=[],maybe18=[];
function importGaps18({gaps}){
 gaps18=gaps.filter(g=>coord5(g.lat,g.lng)&&Number.isSafeInteger(g.id)).map(g=>({
  n:g.name,cc:g.cc,d:g.region,type:'point',id:7000000000000000+g.id,lat:g.lat,lng:g.lng,
  words:normalize6([g.region,g.cc,g.name,...g.other,g.cc==='EG'?'kahire مصر القاهرة':''].join(' '))
 }))
}
function candidates18(){
 return maybe18.length?'<div class="sectiontitle">'+T('Doğrulanmamış adaylar','Unverified candidates')+' · GeoNames · '+maybe18.length+'</div>'+batch6('g',0):''
}
let unknown102=false,missing102=0;
let order97=false,onlySaved97=false,lastQuery97='';
function results97(ids,q){
 if(lastQuery97!==q){lastQuery97=q;unknown102=order97=onlySaved97=false}
 missing102=0;
 const here=Location76.get(),seen=new Set(),bins=new Map(),out=[];
 for(const id of ids){
  if(seen.has(id)||onlySaved97&&!saved.includes(id))continue;
  seen.add(id);
  const p=id<0?Turkey20.preview(-1-id):places[id];
  if(!p||p.duplicate20)continue;
  if(!onlySaved97&&!Locale52.name102(p)&&!q.includes(String(p.id))){
   missing102++;
   if(!unknown102)continue
  }
  // A 0.002 degree latitude bin covers more than 120 m. Widen longitude
  // bins towards the poles. Never merge by similar names alone.
  const x=Math.floor(p.lng*50),y=Math.floor(p.lat*500);
  let match=false;
  for(let i=x-1;i<=x+1&&!match;i++)for(let j=y-1;j<=y+1&&!match;j++){
   const pool=bins.get(i+':'+j);
   if(pool)match=pool.find(t=>Routes67.same97(t.p,p,metric6(t.p,p).m))
  }
  const row={id,p,m:here&&order97?metric6(here,p).m:0};
  if(match){
   if(match.id<0&&id>=0)Object.assign(match,row);
   continue
  }
  const cell=x+':'+y;
  if(!bins.has(cell))bins.set(cell,[]);
  bins.get(cell).push(row);
  out.push(row)
 }
 if(order97&&here)out.sort((a,b)=>a.m-b.m);
 return out.map(o=>o.id)
}
function filters97(){
 const item=(id,active,text)=>'<button data-a="filter97:'+id+'" aria-pressed="'+active+'">'+text+'</button>';
 const content=(missing102?item('unnamed',unknown102,T('Adı eksik kayıtlar','Missing names')+' · '+missing102):'')+
  (Location76.get()?item('distance',order97,T('Yakından uzağa','Nearest first')):'')+
  (saved.length?item('saved',onlySaved97,T('Kaydedilenler','Saved')):'');
 return content?'<div class="filters97">'+content+'</div>':''
}
function local5(q){
 const pair=q.match(/^(-?\d+\.?\d*)\s*[,; ]\s*(-?\d+\.?\d*)$/);
 remote5=normalize6(q).length>=2?match6(q):[];
 const mosques=match6(q,false);hits=results97(Turkey20.search(q,mosques.map(p=>idx5.get(dbKey(p)))),q);hits.fuzzy=mosques.fuzzy&&hits.length===mosques.length;
 if(pair&&coord5(+pair[1],+pair[2]))remote5.unshift({type:'point',lat:+pair[1],lng:+pair[2],id:Math.round((+pair[1]+90)*1e5)*36000001+Math.round((+pair[2]+180)*1e5),n:q});
 const parts=normalize6(q).split(' ');
 maybe18=normalize6(q).length>=2?gaps18.filter(g=>Turkey20.number({type:"geonames",id:g.id-7000000000000000})==null&&parts.every(k=>g.words.includes(k)||Places18.words.test(k))):[];
 const title=(s,a)=>s+(a.fuzzy?' · '+T('Yakın eşleşme','Similar'):'')+' · '+a.length;
 const m=hits.length?`<div class="sectiontitle">${title(T('Cami ve mescitler','Mosques & prayer rooms'),hits)}</div>`+batch6('m',0):'';
 const c=remote5.length?`<div class="sectiontitle">${title(T('Şehir ve konum','Cities & locations'),remote5)}</div>`+batch6('c',0):'';
 const first=pair||!hits.length||mosques.fuzzy||remote5[0]?.main===normalize6(q)||remote5.length&&!remote5.fuzzy&&(' '+remote5[0].alt+' ').includes(' '+normalize6(q)+' ');
 const overview=Totals19.suggestion(q)+(typeof Malls30==='undefined'?'':Malls30.suggestion(q));
 const pending=!globalReady8||Turkey20.pending();
 const status=Turkey20.failed()?el('retry29',T('Türkiye dizini eksik · Yeniden dene','Incomplete index · Retry'),'more6'):pending?`<div role="status" class="sectiontitle">${T('Yerel dizin hazırlanıyor…','Loading local index…')}</div>`:'';
 const extra30=typeof Geo30==='undefined'?'':Geo30.search(q);
 const other=candidates18();
 const extra50=typeof Names50==='undefined'?'':Names50.search(q);
 const extra53=typeof Asia53==='undefined'?'':Asia53.suggestion(q);
 const extra45=typeof Atlas45==='undefined'?'':Atlas45.search(q,!(extra53||c||overview||m||extra30||other||status));
 const filters=filters97();
 if(onlySaved97)return filters+(m||'<p class="muted">'+T('Kayıtlı eşleşme yok','No saved matches')+'</p>');
 return filters+(extra53+(first?c+overview+m:overview+m+c)+extra50+extra45+extra30+other+status||`<div class="sectiontitle">${T('Eşleşme yok. İlçe veya kısa cami adıyla dene.','No match. Try a district or shorter name.')}</div>`)+el('world:lookup',ic('world',18)+T('Dünya genelinde ara','Search worldwide')+' ↗','wide5')
}
function batch6(kind,start){
 const list=kind==='m'?hits:kind==='c'?remote5:kind==='g'?maybe18:current6;
 const end=start+(start?30:kind==='c'?6:12);
 return list.slice(start,end).map((o,j)=>kind==='g'?el('gap18:'+(start+j),'<i>'+ic('location',19)+'</i><span>'+esc(o.n)+'<small>GeoNames · '+esc(o.d)+'</small></span>','searchrow'):kind==='m'?entry(o):kind==='c'?row5({...o,n:name6(o)},start+j):nearRow6(o)).join('')+
 (list.length>end?el('page6:'+kind+':'+end,T('Daha fazla göster','Show more')+' · '+(list.length-end),'more6'):'')
}
const range6=m=>m<1000?Math.round(m)+' m':(m/1000).toFixed(1).replace('.',T(',','.'))+' km';
function nearRow6({p,i,m,deg}){
 return el('pick:'+i,`<i>${ic('mosque',20)}</i><span>${esc(Locale52.label(p))}<small>${esc(loc5(p))}</small></span><b>${range6(m)}<small>${deg==null?'—':format(deg)}</small></b>`,'searchrow')
}
function nearList5(p,state='',radius=p===near6?radius18:3000){
 if(!Turkey20.failed())Turkey20.start();
 stop5();near6=p;radius18=radius;current6=area6(p,radius);
 maybe18=gaps18.filter(g=>Turkey20.number({type:"geonames",id:g.id-7000000000000000})==null&&metric6(p,g).m<=radius).sort((a,b)=>metric6(p,a).m-metric6(p,b).m);
 results.hidden=false;cursor=-1;results.scrollTop=0;state=state||cacheNote6(p,radius);
 const distance=[1000,3000,5000].map(r=>'<button data-a="near6:radius:'+r+'" aria-pressed="'+(r===radius)+'">'+r/1000+' km</button>').join('');
 const date=current6.find(x=>x.p.date18)?.p.date18;
 const stamp=current6.some(x=>Turkey20.number(x.p)!=null)?' · Qible TR':date?' · OSM '+date:'';
 const note=state||(!globalReady8||Turkey20.pending()?T('Yükleniyor…','Loading…'):globalError8?T('Yerel veri eksik','Partial local data'):current6.length?T('Kayıtlı sonuçlar','Saved results'):T('Kayıt yok. Çevrimiçi aramayı dene.','No local data. Try searching online.'));
 results.innerHTML='<div class="sectiontitle">'+esc(p.type==='city'?name6(p):Locale52.label(p))+' · '+current6.length+' '+T('kayıt','records')+'</div><div class="radius18">'+distance+'</div><div class="sectiontitle">'+esc(note+stamp)+'</div>'+batch6('n',0)+candidates18()+el('near6:online',ic('world',17)+radius/1000+T(' km içinde çevrimiçi ara',' km · Search online'),'wide5')
}

// Only named public city centres are persisted. Device and free-map searches stay in memory.
const archiveKey6='area-snapshots-6',time6=24*3600*1000;
function snapshot6(now=Date.now()){
 const saved=read(archiveKey6,[]);
 return Array.isArray(saved)?saved.filter(x=>x&&Array.isArray(x.rows)&&Number.isSafeInteger(x.id)&&Number.isFinite(x.at)&&x.at<=now&&now-x.at<time6):[]
}
function keep6(p,r,rows){
 if(!rows.length||p.type!=='city'||!ids6.has(p.id)||metric6(p,ids6.get(p.id)).m>10)return;
 if(rows.partial&&snapshot6().some(x=>x.id===p.id&&x.r===r&&!x.partial))return;
 const stamp={id:p.id,name:p.n,cc:p.cc,r,rows,at:Date.now(),partial:!!rows.partial};
 const data=[stamp,...snapshot6().filter(x=>x.id!==p.id||x.r!==r)].slice(0,6);
 while(data.length&&JSON.stringify(data).length>450000)data.pop();
 if(data.length)write(archiveKey6,data)
}
function restore6(){
 const data=snapshot6();
 for(const x of data)for(const o of x.rows){
  try{if(Places18.kind(o.tags)&&['way','node','relation'].includes(o.type))add5(parse5(o,x.name||'',x.cc||''))}catch{}
 }
 write(archiveKey6,data)
}
function cacheNote6(p,r,cache=snapshot6()){
 const c=p.type==='city'&&cache.find(x=>x.id===p.id&&x.r===r);
 if(!c)return '';
 return (c.partial?T('Kısmi kayıt','Partial cache'):T('Son tarama','Last scan'))+' · '+new Date(c.at).toLocaleString(T('tr-TR','en-GB'),{day:'numeric',month:'short',hour:'2-digit',minute:'2-digit'})
}


const query6=Places18.query;
async function loadArea6(p,r,signal){
 const raw=await osm5(query6(p,r),signal,Places18.fast(p,r));
 if(signal.aborted)return '';
 const rows=Places18.clean(raw).filter(o=>Places18.within(p,o,r)).map(Places18.compact);
 rows.partial=!!raw.partial;
 keep6(p,r,rows);
 for(const o of rows)add5(parse5(o,p.type==='city'?p.n:'',p.cc));
 queuePaint();
 return (rows.partial?T('Kısmi tarama','Partial scan'):T('Çevrimiçi tarama','Online scan'))+' · '+rows.length
}
function areaButton6(){
 const b=$('#area6');if(!b)return;
 b.hidden=locked||orbitUI.active||!results.hidden||H<360||S<30;
 if(!b.hidden){
  if(!b.firstElementChild)b.innerHTML='<span></span><small></small>';
  const title=T('Bu alanda ara','Search this area');if(b.firstElementChild.textContent!==title)b.firstElementChild.textContent=title;
  b.classList.toggle('shift6',orbitUI.supported(selected)&&cardOpen)
 }
}
document.addEventListener('click',async e=>{
 const b=e.target.closest('[data-a]'),[a,k,n]=b?.dataset.a.split(':')||[];
 if(a==='globe45')return Atlas45.open(+k,+n);
 if(a==='again45')return Atlas45.retry();
 if(a==='region30')return Geo30.open(+k);
 if(a==='again30')return Geo30.retry();
 if(a==='retry29'){Turkey20.start();showResults();return}
 if(a==='page6'){b.insertAdjacentHTML('beforebegin',batch6(k,+n));b.remove();cursor=-1}
 if(a==='gap18'&&maybe18[k]){const i=add5(maybe18[k]);if(i>=0)moveTo(i);return}
 if(a!=='near6')return;
 if(k==='radius'&&near6&&[1000,3000,5000].includes(+n)){nearList5(near6,'',+n);return}
 if(k==='map'){
  hideMenus();
  const x=cx+(fx-screenX)/S,y=cy+(fy-screenY)/S;
  nearList5({n:T('Harita merkezi','Map center'),lat:Math.atan(Math.sinh(Math.PI*(1-(y+6138)/8192)))/rad,lng:(x+9506)*360/16384-180});
 }else if(k==='online'){
  const [ticket,signal]=task5(),p=near6;
  b.dataset.a='near6:cancel';b.textContent=T('Aranıyor · İptal','Searching · Cancel');
  try{const status=await loadArea6(p,radius18,signal);if(ticket===token5)nearList5(p,status)}
  catch{if(ticket===token5)nearList5(p,T('Bağlantı kurulamadı. Kayıtlı sonuçlar gösteriliyor.','Offline. Showing local results.'))}
 }else if(k==='cancel')nearList5(near6)
});
let added28=0;
async function nearby28(cell,signal){
 const q=Places18.fast(cell,cell.radius).replace('[timeout:30]','[timeout:8]').replace(');out center;',`nwr["amenity"~"^(prayer_room|musalla|mosque)$"](around:${cell.radius},${cell.lat},${cell.lng}););out center qt 251;`);
 const data=await get5('https://overpass-api.de/api/interpreter?data='+encodeURIComponent(q),signal,9000);
 if(!Array.isArray(data?.elements)||data.remark)throw Error('incomplete');
 const list=Places18.clean(data.elements).filter(o=>Places18.within(cell,o,cell.radius)).map(Places18.compact);
 list.partial=data.elements.length>=251;return list
}
function merge28(cell,list){
 if(!layers.auto28||document.hidden||!layers.pins)return;
 let count=0;
 for(const o of list){
  if(added28>=1500)break;
  if(!Places18.valid(o)||idx5.has(dbKey(o))||Turkey20.number(o)!=null)continue;
  if(add5(parse5(o))>=0){added28++;count++}
 }
 if(count)queuePaint()
}
const roam28=Speed28.roaming(nearby28,merge28);
function browse28(count){
 const p=selectedPlace();
 const skip=dlg.open||!layers.auto28||!layers.pins||added28>=1500||count>=4||drag.size||!globalReady8||orbitUI.active||
  !results.hidden||document.hidden||globalThis.navigator?.connection?.saveData||globalThis.navigator?.onLine===false||
  (locked&&p.type!=='city')||p.type==='point';
 roam28.move(skip?null:Speed28.viewport({x:cx,y:cy,scale:S,w:W,h:H}))
}
document.addEventListener('visibilitychange',()=>document.hidden?roam28.cancel():queuePaint());
function areaStatus30(pending,count){
 const b=$('#area6');if(!b||b.hidden||!b.lastElementChild)return;
 const txt=pending?'…':String(count);
 if(b.lastElementChild.textContent===txt)return;
 b.lastElementChild.textContent=txt;
 b.setAttribute('aria-busy',String(pending));
 const note=pending?T('Kayıtlar yükleniyor','Loading records'):count+T(' görünür bölge kaydı',' records in view');
 b.title=note;b.setAttribute('aria-label',b.firstElementChild.textContent+' · '+note)
}
