// Geographic calculations are independent of the map projection and screen zoom.
const metric6=(p,b)=>{
 const a=p.lat*rad,c=b.lat*rad,l=(b.lng-p.lng)*rad;
 const h=Math.sin((a-c)/2)**2+Math.cos(a)*Math.cos(c)*Math.sin(l/2)**2;
 return {m:12742017.6*Math.asin(Math.sqrt(Math.min(1,h))),bearing:Math.atan2(Math.sin(l)*Math.cos(c),Math.cos(a)*Math.sin(c)-Math.sin(a)*Math.cos(c)*Math.cos(l))}
};
function area6(center,radius){
 const rows=[];
 places.forEach((p,i)=>{
  if(p.city||p.tags?.['tower:type']==='minaret'||Math.abs(p.lat-center.lat)>radius/110000)return;
  const d=metric6(center,p);
  if(d.m<=radius)rows.push({...d,p,i,deg:!p.aux&&Number.isFinite(p.baseAxis)?Math.abs(Optics.ax(p.baseAxis-p.q)):null})
 });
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
 for(const p of list){
  if(!city){
   if(p.city||p.tags['tower:type']==='minaret')continue;
   if(!p.search6){
    p.main=normalize6(p.n);
    p.search6=normalize6([p.words,...Object.entries(p.tags).filter(([k])=>k.includes('name')).map(([,v])=>v),p.foreign?'':'Türkiye Turkey TR',p.id===places[1]?.id?'Blue Mosque Sultan Ahmed Mosque':'',p.id===places[2]?.id?'Hagia Sophia Ayasofya':''].join(' '))
   }
  }
  const words=city?p.words:p.search6;
  if(!parts.every(k=>words.includes(k))){
   if(raw.length>=5&&parts.length===1&&!ranked.length&&(city?typo6(p.main,raw):p.main.split(' ').some(x=>typo6(x,raw))))close.push(p);
   continue
  }
  const score=p.main===raw||city&&(' '+p.alt+' ').includes(' '+raw+' ')?5:p.main.startsWith(raw)?4:p.main.includes(raw)?3:parts.includes(p.main)?2:1;
  ranked.push({p,score})
 }
 if(!ranked.length){close.fuzzy=true;return close}
 return ranked.sort((a,b)=>b.score-a.score||(b.p.pop||0)-(a.p.pop||0)).map(r=>r.p)
}
let current6=null,near6=null;
function local5(q){
 const pair=q.match(/^(-?\d+\.?\d*)\s*[,; ]\s*(-?\d+\.?\d*)$/);
 remote5=normalize6(q).length>=2?match6(q):[];
 const mosques=match6(q,false);hits=mosques.map(p=>idx5.get(dbKey(p)));
 if(pair&&coord5(+pair[1],+pair[2]))remote5.unshift({type:'point',lat:+pair[1],lng:+pair[2],id:Math.round((+pair[1]+90)*1e5)*36000001+Math.round((+pair[2]+180)*1e5),n:q});
 const title=(s,a)=>s+(a.fuzzy?' · '+T('Yakın eşleşme','Similar'):'')+' · '+a.length;
 const m=hits.length?`<div class="sectiontitle">${title(T('Camiler','Mosques'),mosques)}</div>`+batch6('m',0):'';
 const c=remote5.length?`<div class="sectiontitle">${title(T('Şehir ve konum','Cities & locations'),remote5)}</div>`+batch6('c',0):'';
 const first=pair||!hits.length||mosques.fuzzy||remote5[0]?.main===normalize6(q)||remote5.length&&!remote5.fuzzy&&(' '+remote5[0].alt+' ').includes(' '+normalize6(q)+' ');
 return ((first?c+m:m+c)||`<div class="sectiontitle">${T('Kayıtlı sonuç yok','No local results')}</div>`)+el('world:lookup',ic('world',18)+T('Dünya genelinde ara','Search worldwide')+' ↗','wide5')
}
function batch6(kind,start){
 const list=kind==='m'?hits:kind==='c'?remote5:current6;
 const end=start+(start?30:kind==='c'?6:12);
 return list.slice(start,end).map((o,j)=>kind==='m'?entry(o):kind==='c'?row5({...o,n:name6(o)},start+j):nearRow6(o)).join('')+
 (list.length>end?el('page6:'+kind+':'+end,T('Daha fazla göster','Show more')+' · '+(list.length-end),'more6'):'')
}
const range6=m=>m<1000?Math.round(m)+' m':(m/1000).toFixed(1).replace('.',T(',','.'))+' km';
function nearRow6({p,i,m,deg}){
 return el('pick:'+i,`<i>${ic('mosque',20)}</i><span>${esc(p.n)}<small>${esc(loc5(p))}</small></span><b>${range6(m)}<small>${deg==null?'—':format(deg)}</small></b>`,'searchrow')
}
function nearList5(p,state=''){
 stop5();near6=p;current6=area6(p,3000);
 results.hidden=false;cursor=-1;results.scrollTop=0;state=state||cacheNote6(p,3000);
 results.innerHTML=`<div class="sectiontitle">${esc(p.type==='city'?name6(p):p.n)} · 3 km · ${current6.length}</div>`+(state?`<div class="sectiontitle">${state}</div>`:'')+batch6('n',0)+el('near6:online',ic('world',17)+T('3 km içinde çevrimiçi ara','Search online within 3 km'),'wide5')
}

// Only named public city centres are persisted. Device and free-map searches stay in memory.
const archiveKey6='area-snapshots-6',time6=24*3600*1000;
function snapshot6(now=Date.now()){
 const saved=read(archiveKey6,[]);
 return Array.isArray(saved)?saved.filter(x=>x&&Array.isArray(x.rows)&&Number.isSafeInteger(x.id)&&Number.isFinite(x.at)&&x.at<=now&&now-x.at<time6):[]
}
function keep6(p,r,rows){
 if(!rows.length||p.type!=='city'||!ids6.has(p.id)||metric6(p,ids6.get(p.id)).m>10)return;
 const stamp={id:p.id,name:p.n,cc:p.cc,r,rows,at:Date.now(),partial:!!rows.partial||rows.length>=65};
 const data=[stamp,...snapshot6().filter(x=>x.id!==p.id||x.r!==r)].slice(0,6);
 while(data.length&&JSON.stringify(data).length>450000)data.pop();
 if(data.length)write(archiveKey6,data)
}
function restore6(){
 const data=snapshot6();
 for(const x of data)for(const o of x.rows){
  try{if(['way','node','relation'].includes(o.type))add5(parse5(o,x.name||'',x.cc||''))}catch{}
 }
 write(archiveKey6,data)
}
function cacheNote6(p,r,cache=snapshot6()){
 const c=p.type==='city'&&cache.find(x=>x.id===p.id&&x.r===r);
 if(!c)return '';
 return (c.partial?T('Kısmi kayıt','Partial cache'):T('Son tarama','Last scan'))+' · '+new Date(c.at).toLocaleString(T('tr-TR','en-GB'),{day:'numeric',month:'short',hour:'2-digit',minute:'2-digit'})
}


const query6=(p,r)=>{
 const a='(around:'+r+','+p.lat+','+p.lng+')';
 const kind=p.type==='city'?'way':'nwr';
 return '('+kind+'["building"="mosque"]'+a+';'+kind+'["amenity"="place_of_worship"]["religion"="muslim"]'+a+';'+(kind==='way'?'relation["building"="mosque"]'+a+';':'')+');'
};
async function loadArea6(p,r,signal){
 const rows=await osm5(query6(p,r),signal);
 if(signal.aborted)return '';
 keep6(p,r,rows);
 for(const o of rows)add5(parse5(o,p.type==='city'?p.n:'',p.cc));
 queuePaint();
 return rows.length>=65||rows.partial?T('Kısmi sonuç · ','Partial results · ')+rows.length:'OpenStreetMap · '+rows.length
}
function areaButton6(){
 const b=$('#area6');if(!b)return;
 b.hidden=locked||orbitUI.active||!results.hidden||H<360||S<30;
 if(!b.hidden){
  const title=T('Bu alanda ara','Search this area');if(b.textContent!==title)b.textContent=title;
  b.classList.toggle('shift6',orbitUI.supported(selected)&&cardOpen)
 }
}
document.addEventListener('click',async e=>{
 const b=e.target.closest('[data-a]'),[a,k,n]=b?.dataset.a.split(':')||[];
 if(a==='page6'){b.insertAdjacentHTML('beforebegin',batch6(k,+n));b.remove();cursor=-1}
 if(a!=='near6')return;
 if(k==='map'){
  hideMenus();
  const x=cx+(fx-screenX)/S,y=cy+(fy-screenY)/S;
  nearList5({n:T('Harita merkezi','Map center'),lat:Math.atan(Math.sinh(Math.PI*(1-(y+6138)/8192)))/rad,lng:(x+9506)*360/16384-180});
 }else if(k==='online'){
  const [ticket,signal]=task5(),p=near6;
  b.dataset.a='near6:cancel';b.textContent=T('Aranıyor · İptal','Searching · Cancel');
  try{const status=await loadArea6(p,3000,signal);if(ticket===token5)nearList5(p,status)}
  catch{if(ticket===token5)nearList5(p,T('Bağlantı kurulamadı. Kayıtlı sonuçlar gösteriliyor.','Offline. Showing local results.'))}
 }else if(k==='cancel')nearList5(near6)
});
