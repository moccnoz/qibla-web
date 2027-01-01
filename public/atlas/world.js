
const xy5=(lat,lng)=>[(lng+180)*16384/360-9506,(1-Math.asinh(Math.tan(lat*rad))/Math.PI)*8192-6138];
const coord5=(a,b)=>Number.isFinite(a)&&Number.isFinite(b)&&Math.abs(a)<=85.05&&Math.abs(b)<=180;
const tr5=new Intl.DisplayNames(['tr'],{type:'region'}),en5=new Intl.DisplayNames(['en'],{type:'region'});
const loc5=p=>p.foreign?[p.flags45&2&&p.d?'≈ '+p.d:p.d,/^[A-Z]{2}$/.test(p.cc)?(english?en5:tr5).of(p.cc):''].filter(Boolean).join(', '):[p.d,'İstanbul'].filter(Boolean).join(', ');
const fold5=s=>norm(String(s)).replace(/[^\p{L}\p{N}]+/gu,' ').trim();
const pins28=Speed28.spatial();
let cityIndex28=null;
const atlasN=atlasData.length,idx5=new Map(),memo5=new Map();
let cities5=[],land5=[],remote5=[],token5=0,last5=0,ctrl5=null,querying5=false;
function hash5(p){return p.foreign?'#geo/'+p.type+'/'+p.id+'/'+p.lat+'/'+p.lng+'/'+tol+'/'+encodeURIComponent(p.n.slice(0,92))+'/'+encodeURIComponent((p.d||'').slice(0,90))+'/'+(p.cc||''):'#'+(selected+1)+'-'+tol}
function shape5(poly,q){
 if(!poly||poly.length<4||poly.length>1200||poly.some(p=>!coord5(...p)))return null;
 const [[lat,lon]]=poly,[a,b]=poly.at(-1);if(a!==lat||b!==lon)return null;
 const pts=poly.map(([x,y])=>[(y-lon)*Math.cos(lat*rad)*111320,(x-lat)*111320]);
 const cross=([x,y],[a,b],[c,d])=>(a-x)*(d-y)-(b-y)*(c-x);
 const chain=points=>{const h=[];for(const p of points){while(h.length>1&&cross(h.at(-2),h.at(-1),p)<=0)h.pop();h.push(p)}h.pop();return h};
 const sorted=pts.slice().sort(([a,b],[x,y])=>a-x||b-y),h=chain(sorted).concat(chain(sorted.reverse()));if(h.length<3)return null;
 let area=Infinity,axis;
 for(let i=0;i<h.length;i++){
  const [x,y]=h[i],[a,b]=h[(i+1)%h.length],angle=Math.atan2(a-x,b-y),c=Math.cos(angle),s=Math.sin(angle);
  const u=h.map(([X,Y])=>X*s+Y*c),v=h.map(([X,Y])=>X*c-Y*s),cost=(Math.max(...u)-Math.min(...u))*(Math.max(...v)-Math.min(...v));
  if(cost<area){area=cost;axis=(angle/rad+180)%180}
 }
 if(area<6||area>1500000)return null;
 if(Math.abs(Optics.ax(axis-q))>45)axis=(axis+90)%180;
 const X=pts.map(p=>p[0]),Y=pts.map(p=>p[1]),x=(Math.max(...X)+Math.min(...X))/2,y=(Math.max(...Y)+Math.min(...Y))/2;
 const k=100/Math.max(Math.max(...X)-Math.min(...X),Math.max(...Y)-Math.min(...Y));
 return {axis,poly,outline:'M'+pts.map(([u,v])=>((u-x)*k).toFixed(2)+','+((y-v)*k).toFixed(2)).join(' ')+'Z'}
}
// Aggregate Wikimedia referrals + a bounded, in-memory count of explicit choices.
// Never store query strings, device IDs or coordinates.
const Interest131=(()=>{
 const session=new Map(),key=p=>p?.type?.[0]+String(p?.id);
 let counts={},period='';
 const place=i=>i<0?Turkey20.preview(-1-i):places[i];
 function choose(k,search){
  if(!/^[nwrgek]\d+$/.test(k))return;
  const row=session.get(k)||{count:0,last:0};
  if(Date.now()-row.last<15000)return;
  session.set(k,{...row,count:Math.min(4,row.count+(search?2:1)),last:Date.now()});
  if(session.size>100)session.delete(session.keys().next().value)
 }
 // Only count a settled name if it identifies one known result unambiguously.
 let settled;
 document.addEventListener('input',e=>{
  if(e.target.id!=='query')return;
  clearTimeout(settled);
  settled=setTimeout(()=>{
   if(results.hidden||near6||Turkey20.pending()||!hits.length||hits.length>250||results.querySelector('.searchrow')?.dataset.a?.startsWith('remote:'))return;
   const clean=s=>normalize6(s).replace(/ (camii|cami|mosque)$/,'').replaceAll(' ','');
   const q=clean($('#query').value);
   if(q.length<5)return;
   const exact=hits.map(place).filter(p=>p&&clean(p.n)===q);
   if(exact.length!==1)return;
   const k=key(exact[0]),row=session.get(k)||{count:0,last:0};
   if(!row.searched&&session.size<100)session.set(k,{...row,searched:true})
  },1100)
 });
 function score(k){
  const [ref,links]=counts[k]||[0,0];
  return Math.log1p(ref)+.6*Math.log1p(links)+.7*(session.get(k)?.count||0)+(session.get(k)?.searched ? .35 : 0)
 }
 function sort(ids,q,landmark){
  if(ids.length<2||ids.length>2000)return;
  const terms=normalize6(q).split(' ').filter(t=>t.length>=2&&!Places18.words.test(t));
  if(!terms.length)return;
  const weight=new Map();
  for(const i of ids){
   const p=place(i),k=key(p);
   if(!p)continue;
   const name=normalize6(p.n+' '+(p.tags?.['name:en']||'')).replaceAll(' ','');
   // A street, district or city match alone does not imply interest in this mosque.
   if(terms.every(t=>name.includes(t))){
    const prefix=name.startsWith(terms.join(''));
    const s=score(k);
    if(s||prefix)weight.set(i,s+(prefix?6:0))
   }
  }
  if(!weight.size||![...weight.keys()].some(i=>score(key(place(i)))>0))return;
  const first=landmark&&!score(key(place(ids[0])))?ids[0]:null;
  const value=i=>i===first?100:weight.get(i)||0;
  ids.sort((a,b)=>value(b)-value(a))
 }
 function mark(p){
  const pair=counts[key(p)];
  if(!pair||pair[0]+pair[1]<500)return '';
  const label=T('Popüler · Wiki','Popular · Wiki');
  return ' <em class="popular131" title="'+esc('Wikimedia · '+period+' · '+pair[0]+' '+T('arama yönlendirmesi','search referrals')+' · '+pair[1]+' '+T('bağlantı tıklaması','link clicks'))+'">'+label+'</em>'
 }
 fetch('interest131.json',{cache:'no-cache'}).then(r=>r.ok?r.json():null).then(data=>{
  if(!data?.counts)return;
  counts=data.counts;period=data.period;
  if(typeof results!=='undefined'&&!results.hidden&&$('#query').value&&!near6&&!querying5&&cursor<0&&!results.scrollTop)showResults()
 }).catch(()=>{});
 return {sort,mark,score,choose,select:(i,search)=>choose(key(place(i)),search)}
})();

// Upgrade the existing atlas entry in place by index. A location without a
// verified polygon never receives a made-up bearing or a zero-degree offset.
// Independent directory entries are never OSM objects. Keep inferred footprints
// outside the measured-axis model, route filters and alignment statistics.
const Directory133=(()=>{
 let records=new Map(),possible={};
 const counts=Object.create(null);
 const urls={Japan:'https://yumaki5555.github.io/mosque-map/mosque.html#',Halalmap:'https://halalmap.org/en/places/mosques/south-korea',Overture:'https://explore.overturemaps.org/?id='};
 const key=p=>p.type[0]+p.id;
 function info(p){
  if(p.type!=='directory')return;
  const r=records.get(p.id);
  if(r&&r.cc===p.cc&&Math.abs(r.lat-p.lat)+Math.abs(r.lng-p.lng)<.00001)return r
 }
 function source(p){
  const r=info(p);
  if(!r)return '<div class="note9">'+T('Dizin kaydı doğrulanamadı','Directory record unavailable')+'</div>';
  const name=r.from133==='Japan'?'Japan Mosque Map':r.from133;
  const ref=urls[r.from133]+(r.from133==='Halalmap'?'':encodeURIComponent(r.ref));
  const links=[link(ref,name+' ↗')];
  if(r.proof)links.push(r.cc==='US'?link('https://www.arcgis.com/home/item.html?id=4dba295e62e64b4d9ca53bd90b35c2c7','HIFLD ↗'):link(urls.Overture+encodeURIComponent(r.proof),'Overture ↗'));
  if(r.provider)links.push(link('https://qible.app/atlas/credits133.html',T('Lisans','License')));
  return '<div class="note9 dir133">'+links.join(' · ')+'</div>'
 }
 function estimate(p){
  if(!p.unknown||p.city||!['directory','node'].includes(p.type)||p.type==='directory'&&!info(p))return '';
  const row=possible[key(p)];
  if(!row||!Geometry131.usable(p,row[1]))return '';
  const shape=shape5(row[1],p.q);
  if(!shape||!Number.isFinite(shape.axis))return '';
  const offset=Math.abs(Optics.ax(shape.axis-p.q));
  return '<details class="geometry131 guess133"><summary>'+T('Olası bina farkı','Possible building offset')+' ≈ '+format(offset)+'</summary>'+
   T('Konum bu binanın içinde. Camiyle eşleşmesi ve saf yönü doğrulanmadı.','The point lies inside this building. Its use and prayer rows are unverified.')+' '+link('https://www.openstreetmap.org/way/'+row[0],'© OpenStreetMap ↗')+'</details>'
 }
 async function load(pack){
  records=new Map(pack.rows.map(r=>[r.id,r]));possible=pack.possible;
  for(const [j,r] of pack.rows.entries()){
   if(!Number.isSafeInteger(r.id)||!coord5(r.lat,r.lng)||!['JP','US','KR'].includes(r.cc)||!Object.hasOwn(urls,r.from133))continue;
   const o={type:'directory',id:r.id,lat:r.lat,lng:r.lng,n:r.n,d:r.d,cc:r.cc,tags:{name:r.n,alt_name:r.alt||''}};
   const i=add5(o);
   if(i<0)continue;
   Object.assign(places[i],o,{search6:null});bundled8.add(dbKey(o));
   counts[o.cc]=(counts[o.cc]||0)+1;
   if(j%150===149)await new Promise(done=>setTimeout(done,0))
  }
 }
 return {source,estimate,load,count:cc=>counts[cc]||0}
})();

const Geometry131=(()=>{
 // Keep independent queues. A late response must only upgrade its own records.
 const packs=new Map(['LY','CN','HK','JP','KR','KP','US','GB','DE','FR','CA','NL','AU','EG','SA','AE','BG','MK','UZ','KZ','OM','KW','MY','BD','PK','IN','DZ'].map(cc=>[cc,{
  file:cc==='LY'?'libya131.json':'axes132-'+cc+'.json',waiting:new Set(),retryAt:0
 }]));
 function packFor(p){
  if(p.cc!=='ID')return packs.get(p.cc);
  const band=Math.floor(p.lng);
  if(!(band>=95&&band<=141))return;
  const id='ID-'+band;
  if(!packs.has(id))packs.set(id,{file:'axes132-'+id+'.json',waiting:new Set(),retryAt:0});
  return packs.get(id)
 }
 const attempted=new WeakSet(),busy=new WeakSet();
 const key=p=>p.type[0]+p.id;
 function usable(p,poly){
  if(!Array.isArray(poly)||poly.length<4||poly.length>256||poly.some(v=>!Array.isArray(v)||v.length!==2||!coord5(...v)))return false;
  const [[y,x]]=poly;
  if(y!==poly.at(-1)[0]||x!==poly.at(-1)[1])return false;
  let inside=false;
  for(let i=1;i<poly.length;i++){
   const [a,b]=poly[i-1],[c,d]=poly[i];
   if((a>p.lat)!==(c>p.lat)&&p.lng<(d-b)*(p.lat-a)/(c-a)+b)inside=!inside
  }
  return inside
 }
 function apply(p){
  const entry=packFor(p)?.items?.[key(p)];
  if(entry&&usable(p,entry[1])){
   p.poly=entry[1];p.source131=entry[0]
  }
 }
 function update(p){
  const i=idx5.get(dbKey(p));
  if(i==null||places[i]!==p||!p.unknown)return;
  const copy={...p};apply(copy);
  if(copy.poly){add5(copy);queuePaint(true)}
  if(selected===i&&cardOpen){cardUI();queuePaint()}
 }
 function attach(p){
  const pack=packFor(p);
  if(!pack||!['way','node','relation'].includes(p.type)||p.poly?.length)return;
  if(pack.items){apply(p);return}
  if(Date.now()<pack.retryAt)return;
  pack.waiting.add(dbKey(p));
  if(pack.loading)return;
  pack.loading=fetch(pack.file,{cache:'no-cache',signal:AbortSignal.timeout(16000)})
   .then(r=>{if(!r.ok)throw Error();return r.json()})
   .then(doc=>{
    if(!doc.items||p.cc!=='LY'&&doc.cc!==p.cc)throw Error();
    pack.items=doc.items
   })
   .catch(()=>{pack.retryAt=Date.now()+30000})
   .finally(()=>{
    pack.loading=null;
    const keys=[...pack.waiting];pack.waiting.clear();
    for(const id of keys){
     const row=places[idx5.get(id)];
     if(row&&row.cc===p.cc)update(row)
    }
   })
 }
 let clock;
 function selectedCard(p){
  clearTimeout(clock);
  if(!p?.unknown||p.city||p.cc==='TR'||!!packFor(p)||p.type!=='way'||attempted.has(p)||!Places18.kind(p.tags))return;
  clock=setTimeout(async()=>{
   if(selectedPlace()!==p||!cardOpen||!p.unknown)return;
   attempted.add(p);busy.add(p);cardUI();
   try{
    const [o]=await osm5('way('+p.id+');',AbortSignal.timeout(14000));
    if(!o||dbKey(o)!==dbKey(p)||!Places18.kind(o.tags)||!['mosque','yes','religious','place_of_worship'].includes(o.tags?.building))return;
    const {poly}=parse5(o);
    if(usable(p,poly)&&p.unknown&&places[idx5.get(dbKey(p))]===p)add5({...p,poly,source131:o.id})
   }catch{}finally{
    busy.delete(p);
    if(dbKey(selectedPlace())===dbKey(p)&&cardOpen){cardUI();queuePaint()}
   }
  },850)
 }
 function note(p){
  if(p.city||!p.unknown||!['node','way','relation'].includes(p.type))return '';
  const pack=packFor(p),pending=busy.has(p)||pack?.loading;
  if(pack&&!pack.items&&!pending)return '<div class="geometry131" role="status">'+T('Bina verisi yüklenemedi.','Building data unavailable.')+el('retry132',T('Yeniden dene','Retry'),'secondary')+'</div>';
  return '<div class="geometry131" role="status">'+(pending?T('Bina izi kontrol ediliyor…','Checking building footprint…'):T('Bina farkı hesaplanamadı. Uygun bina izi yok.','Building offset unavailable. No suitable footprint.'))+'</div>'
 }
 function retry(){
  const p=selectedPlace(),pack=packFor(p);
  if(!pack||pack.items||pack.loading)return;
  pack.retryAt=0;attach(p);cardUI()
 }
 return {attach,selectedCard,note,retry,usable,update,covered:p=>!!packFor(p)}
})();

function add5(o){
 if(!coord5(o.lat,o.lng)||!['city','point','way','relation','node','konya','eren','geonames','directory'].includes(o.type)||!Number.isSafeInteger(o.id))return -1;
 if(typeof Names50!=='undefined')o=Names50.apply({...o});
 Geometry131.attach(o);
 const old=idx5.get(dbKey(o));
 if(o.flags45!=null&&o.tags?.name)o={...o,n:o.tags.name};
 if(old!=null&&(!o.poly||!places[old].unknown)){
  if(places[old].unknown&&Places18.kind(o.tags)&&!Places18.kind(places[old].tags)){
   Object.assign(places[old],{tags:o.tags,n:o.n||places[old].n,search6:null})
  }
  return old
 }
 const [x,y]=xy5(o.lat,o.lng),p={n:o.n||T('İsimsiz cami','Unnamed mosque'),type:o.type,id:o.id,tags:o.tags||{},lat:o.lat,lng:o.lng,d:o.d||'',cc:o.cc||'',foreign:true,featured:true,x,y,axis:null,outline:'',poly:null};
 if(o.source131)p.source131=o.source131;
 if(o.flags45!=null){p.flags45=o.flags45;p.date18=o.date18;p.atlasCity=o.d}
 calc(p);
 const shape=shape5(o.poly,p.q);
 if(shape)Object.assign(p,shape);
 if(old!=null)p.atlasCity=places[old].atlasCity;
 p.unknown=!shape;p.city=o.city===true||['city','point'].includes(p.type);
 inputModel(p);
 p.words=fold5([p.n,...(typeof Locale52==='undefined'?[]:Object.values(Locale52.aliases(p))),p.d,loc5(p),p.id,...Object.entries(p.tags).filter(([s])=>s.includes('name')).map(a=>a[1])].join(' '));
 if(p.unknown){p.aux=true;p.axis=null;p.delta=null}
 const i=old??places.length;places[i]=p;pins28.update(p,i);idx5.set(dbKey(p),i);Turkey20.bind(p,i);return i
}
function parse5(o,d='',cc=''){
 const g=o.geometry||o.members?.filter(m=>m.role==='outer'&&m.geometry).sort((a,b)=>b.geometry.length-a.geometry.length)[0]?.geometry;
 const poly=g?.filter(Boolean).map(pt=>[pt.lat,pt.lon]),lat=o.lat??o.center?.lat??(poly?.reduce((s,p)=>s+p[0],0)/poly?.length),lng=o.lon??o.center?.lon??(poly?.reduce((s,p)=>s+p[1],0)/poly?.length);
 const tags=o.tags||{};
 return {type:o.type,id:o.id,lat,lng,tags,n:Places18.label(tags),d:tags['addr:city']||d,cc,poly}
}
function link5(){
 if(!location.hash.startsWith('#geo/'))return false;
 try{
  const [,type,id,x,y,t,n,d,cc]=location.hash.replace(/-(?:ic|3d|saf|kaynak)$/,'').split('/');
  const i=add5({type,id:+id,lat:+x,lng:+y,n:decodeURIComponent(n),d:decodeURIComponent(d),cc:/^[A-Z]{2}$/.test(cc)?cc:''});
  if(i<0)return false;
  tol=+t>=1&&+t<=45?+t:tol;selected=i;return true
 }catch{return false}
}
function remember5(){
 const p=selectedPlace();if(!p?.foreign)return;
 const list=read('world5',[]).filter(o=>dbKey(o)!==dbKey(p)),keys=read('savedWorld5',[]);
 write('world5',[p,...list].filter((o,k)=>o.type==='point'&&o.id===0?keys.includes(dbKey(o)):k<30||keys.includes(dbKey(o))))
}
const bundled8=new Set(atlasData.map(dbKey));
function importGlobal8(list){
 for(const [city,cc,o] of list){
  const i=add5(parse5(o,city,cc));
  if(i>=0){bundled8.add(dbKey(places[i]));places[i].atlasCity=city}
 }
}
async function import18(pack){
 for(const {city,cc,rows,timestamp,id} of pack.regions){
  for(let j=0;j<rows.length;j+=100){
   for(const o of rows.slice(j,j+100)){
    if(!Places18.valid(o))continue;
    const i=add5(parse5(o,city,cc)),p=places[i];if(!p)continue;
    bundled8.add(dbKey(p));p.atlasCity=city;p.region18=id;p.date18=timestamp.slice(0,10);p.search6=null
   }
   if(globalThis.document&&typeof requestAnimationFrame==='function')queuePaint();
   await (globalThis.scheduler?.yield?.()??new Promise(done=>setTimeout(done,0)))
  }
 }
}
function init5(){
 places.forEach((p,i)=>idx5.set(dbKey(p),i));
 for(const o of read('world5',[])){
  // Old coordinate-only history entries could have the translated alias as title.
  if(o.unknown&&o.cc&&o.cc!=='TR'&&o.tags?.name&&o.n===o.tags['name:tr'])o.n=o.tags.name;
  add5(o)
 }
 saved=[...new Set([...saved.filter(i=>i<atlasN),...read('savedWorld5',[]).map(k=>idx5.get(k)).filter(i=>i!=null)])];
 const json=s=>fetch(s+'.json',{signal:AbortSignal.timeout(20000)}).then(r=>{if(!r.ok)throw Error(s);return r.json()});
 // Independent downloads. Keep the original import order so numeric IDs stay stable.
 const optional=s=>json(s).catch(()=>{globalError8=true;return null});
 // Decode lightweight metro files concurrently, commit in canonical city order.
 const globalPack=optional('global');
 const metros=Promise.all(Packs29.metros.map(entry=>Region29.metro(entry))).then(regions=>({regions})).catch(()=>optional('places18'));
 const packs=[globalPack,metros,optional('gaps18'),optional('directory133')];
 json('cities').then(async list=>{
  const codes={},cities=[];
  // Yield to input and first paint while building the multilingual index.
  for(let i=0;i<list.length;i+=1500){
   cities.push(...list.slice(i,i+1500).map(row=>city6(row,codes)));
   if(i+1500<list.length)await (globalThis.scheduler?.yield?.()??new Promise(done=>setTimeout(done,0)))
  }
  cities5=cities;indexCities9(cities);ready8();
  buildCities28(cities);
  refresh6();
  if(!results.hidden&&!querying5&&$('#query').value)showResults();queuePaint()
 }).catch(()=>{refresh6(true);ready8()});
 json('land').then(a=>{land5=a.map(([l,t,r,b,d])=>[l,t,r,b,new Path2D(d),polygon64(d)]);queuePaint()}).catch(()=>{});
 packs.reduce((task,p,i)=>task.then(()=>p).then(async data=>{
  if(!data)return;
  await [importGlobal8,import18,importGaps18,Directory133.load][i](data);
  queuePaint()
 }).catch(()=>{globalError8=true}),Promise.resolve()).then(()=>{restore6();if(typeof Malls30!=='undefined')Malls30.seed();globalReady8=true;orbitUI.resume22?.();radar12.refresh();ready8();refresh6();updateInfo7();if(!results.hidden&&!querying5&&results.querySelector('.radius18')&&near6)nearList5(near6);else if(!results.hidden&&!querying5&&$('#query').value)showResults();cardUI();queuePaint()}).catch(()=>{});
}


async function buildCities28(cities){
 const ix=Speed28.index();
 for(let i=0;i<cities.length;i++){
  ix.add(cities[i].words,i);
  if(i%800===799)await (globalThis.scheduler?.yield?.()??new Promise(done=>setTimeout(done,0)))
 }
 if(cities===cities5)cityIndex28={ix,rows:cities}
}
function row5(o,i){return el('remote:'+i,`<i>${ic(o.type==='city'||o.level130!=null?'location':'world',19)}</i><span>${esc(Locale52.label(o))}<small>${esc(loc5({...o,foreign:true}))}</small></span>`,'searchrow')}
function stop5(){if(querying5&&$('#near5')?.disabled)cardUI();token5++;ctrl5?.abort();querying5=false}
async function get5(url,signal,timeout=10000){
 const resp=await fetch(url,{signal:AbortSignal.any([signal,AbortSignal.timeout(timeout)]),headers:{Accept:'application/json'}});
 if(!resp.ok)throw Error(resp.status);return resp.json()
}
async function osm5(query,signal,quick){
 const area=!!quick||query.startsWith('(nwr');
 const q=area?'[out:json][timeout:25];'+query+'out center qt 2501;':'[out:json][timeout:12];'+query+'out geom;';
 let err;
 for(const server of ['overpass-api.de','overpass.private.coffee']){
  if(signal.aborted)break;
  try{
   const fallback=quick&&server==='overpass.private.coffee';
   const data=await get5('https://'+server+'/api/interpreter?data='+encodeURIComponent(fallback?quick:q),signal,area?16000:13500);
   if(!Array.isArray(data.elements)||data.remark&&!data.elements.length)throw Error('busy');
   data.elements.partial=!!data.remark||!!fallback||area&&data.elements.length>=2501;
   return data.elements
  }catch(e){err=e;if(String(e.message)==='429')break}
 }throw err
}
function task5(){stop5();ctrl5=new AbortController();querying5=true;return [token5,ctrl5.signal]}
async function lookup5(){
 const q=$('#query').value.trim().slice(0,180);if(!q)return;
 const [ticket,signal]=task5();cursor=-1;results.hidden=false;results.scrollTop=0;
 results.innerHTML=el('world:cancel',T('Dünya genelinde aranıyor · İptal','Searching worldwide · Cancel'),'wide5');
 try{
  const direct=q.match(/^(way|node|relation)[ /:#]+(\d+)$/i),key=q+english;
  let data=memo5.get(key);
  if(!data){
   if(direct){data=(await osm5(direct[1].toLowerCase()+'('+direct[2]+');',signal)).filter(o=>Places18.kind(o.tags)).map(o=>parse5(o))}
   else{
    const due=Math.max(Date.now(),last5+1100);last5=due;
    await new Promise(r=>setTimeout(r,due-Date.now()));if(signal.aborted)return;
    const items=await get5('https://nominatim.openstreetmap.org/search?'+new URLSearchParams({q,format:'jsonv2',limit:40,extratags:1,addressdetails:1,namedetails:1,...(Places18.named(q)?{polygon_geojson:1}:{}),'accept-language':T('tr,en','en,tr')}),signal);
    data=items.filter(a=>a.osm_id&&coord5(+a.lat,+a.lon)).map(a=>({n:a.name||a.display_name.split(',')[0],d:[a.address?.city||a.address?.town||a.address?.province||a.address?.state,a.osm_type+' '+a.osm_id].filter(Boolean).join(' · '),cc:a.address?.country_code?.toUpperCase()||'',type:a.osm_type,id:a.osm_id,lat:+a.lat,lng:+a.lon,tags:a.namedetails||{},lookup:!!Places18.kind({...a.extratags,...a.namedetails,name:a.name,[a.category]:a.type})}))
   }
   if(memo5.size>45)memo5.clear();memo5.set(key,data)
  }
  if(token5!==ticket)return;remote5=data;
  results.innerHTML=`<div class="sectiontitle">OpenStreetMap · ${data.length}</div>`+remote5.map(row5).join('')+(!data.length?el('world:cancel',T('Eşleşme yok · Yerel sonuçlara dön','No matches · Back to local results'),'wide5'):'')
 }catch{if(ticket===token5)results.innerHTML=el('world:lookup',T('Servise ulaşılamadı · Tekrar dene','Service unavailable · Retry'),'wide5')+el('world:cancel',T('Yerel sonuçlar','Local results'),'wide5')}
 finally{if(ticket===token5)querying5=false}
}
async function around5(p,one=false){
 const [ticket,signal]=task5(),focus=selected;
 const prompt=$('#near5');if(prompt){prompt.textContent=T('Aranıyor…','Searching…');prompt.disabled=true}
 try{
  if(!one){
   const status=await loadArea6(p,3000,signal);
   if(token5===ticket&&focus===selected)nearList5(p,status);
   return
  }
  const rows=await osm5(p.type+'('+p.id+');',signal);if(token5!==ticket||focus!==selected)return;
  for(const o of rows)if(dbKey(o)===dbKey(p)&&Places18.kind(o.tags))add5(parse5(o,p.d,p.cc));
  toast(places[focus].unknown?T('Bina izi bulunamadı','No building footprint'):T('Bina izi alındı','Footprint loaded'));
  remember5()
 }catch{if(ticket===token5)toast(T('Cami servisine ulaşılamadı.','Mosque service unavailable.'))}
 finally{if(ticket===token5){querying5=false;cardUI();paint()}}
}
function profile5(p){
 const regional=!p.city&&Geometry131.covered(p),numbers=p.lat===21.4225&&p.lng===39.8262?'<div class="geoNumbers"><span>'+T('Kâbe noktası · Kıble açısı tanımsız','At the Kaaba · Bearing undefined')+'</span></div>':`<div class="geoNumbers"><span>${qLabel()}<b>${format(p.q)}</b></span><span>${T('Kabe’ye','To Kaaba')}<b>${p.km.toLocaleString(english?'en':'tr')} km</b></span></div>`;
 const geo=p.type==='point'&&p.id>=7000000000000000;
 const source=p.type==='directory'?Directory133.source(p):geo?'<div class="note9">'+link('https://www.geonames.org/'+(p.id-7000000000000000),'GeoNames ↗')+' · '+T('Doğrulanmamış konum','Unverified location')+'</div>':Places18.kind(p.tags)?'<div class="note9">'+link('https://www.openstreetmap.org/'+p.type+'/'+p.id,'OpenStreetMap ↗')+' · '+T('Bina ekseni bilinmiyor','Building axis unknown')+(p.flags45&2?T(' · Yakın yerleşim, GeoNames',' · Nearby locality, GeoNames'):'')+(p.flags45&4?T(' · Tahmini ülke',' · Approximate country'):'')+(p.tags.access==='private'?T(' · Özel erişim',' · Private access'):'')+'</div>':'';
 const retry=!Geometry131.covered(p)&&!p.city&&p.unknown&&['way','relation'].includes(p.type)&&(Places18.kind(p.tags)||Places18.named(p.n));
 return `<div class="panel geo5">${Live67.eligible(p)&&Selected67.display(p).length?'<button class="cover pending67" data-a="detail" aria-label="'+T('Detaylı analiz','Analysis')+'">'+imageFor(p)+Profile69.credit(Selected67.display(p)[0])+'</button>':Selected67.photoSource(p)}<div class="row cardtitle"><div><h1>${Live67.eligible(p)?el('detail',esc(Locale52.label(p)),'name101'):esc(p.type==='city'?name6(p):Locale52.label(p))}</h1><div class="location">${ic('location',15)}${esc(loc5(p)||coords(p))}</div></div>${ib('closecard','x',T('Kapat','Close'),'icon',18)}</div>${regional?numbers:''}${typeof Names50==='undefined'?'':Names50.badge(p)}${p.type==='directory'?'<div class="pair67">'+Routes67.routeButton()+'</div>':(Live67.eligible(p)||Enrich121.context(p)||Enrich121.candidate(p))?'<div class="pair67">'+el('tab:1',ic('building',16)+Selected67.profileLabel(),'secondary')+(Routes67.available(p)?Routes67.routeButton():'')+(Live67.allowed(p)?Process68.trigger(true):'')+'</div>':''}${Footprint66.note(p)||Turkey20.badge(p)||source}${typeof Review46==='undefined'?'':Review46.badge(p)}${typeof Malls30!=='undefined'?Malls30.context(p):''}${Directory133.estimate(p)||(p.type==='directory'?'<div class="geometry131">'+T('Dizin konumu · Bina izi doğrulanmadı','Directory location · Footprint unverified')+'</div>':Geometry131.note(p))}${regional?'':numbers}${p.type==='directory'||typeof Trust33==='undefined'?'':Trust33.badge(p)}<div class="flex cardactions"><button data-a="${retry?'world:shape':'world:list'}" id="near5" class="primary">${ic('search',16)}${retry?T('Yapı izini getir','Find footprint'):T('Yakındaki camiler','Nearby mosques')}</button>${ib('save','bookmark',T('Kaydet','Save'),'secondary'+(saved.includes(selected)?' saved':''),19,saved.includes(selected))}${ib('share','share',T('Paylaş','Share'),'secondary',19)}</div></div>`
}
document.addEventListener('click',e=>{
 const [a,id]=e.target.closest('[data-a]')?.dataset.a.split(':')||[];
 if(a==='retry132'){Geometry131.retry();return}
 if(a==='remote'){
  const p=remote5[+id];if(!p)return;
  if(orbitUI.active)orbitUI.flip(false);
  const k=add5(p.lookup===false?{...p,type:'point',id:Math.round((p.lat+90)*1e5)*36000001+Math.round((p.lng+180)*1e5)}:p);if(k<0)return;if(p.zoom130)places[k].zoom130=p.zoom130;moveTo(k);if(p.lookup&&places[k].unknown)around5(places[k],true)
 }
 if(a!=='world')return;
 if(id==='lookup')lookup5();if(id==='cancel')showResults();
 if(id==='list')nearList5(selectedPlace());
 if(id==='shape'){results.hidden=true;around5(selectedPlace(),true)}
});


const background5=document.createElement('canvas'),retry5=document.createElement('button');
background5.id='backup5';map.prepend(background5);retry5.id='retry5';retry5.hidden=true;map.after(retry5);
let delay5=0,save5='';
// Clip continent polygons to the visible area before scaling. At street
// zoom their original bounds may span millions of device pixels.
function polygon64(d){
 return d.slice(1,-1).trim().split(/\s+/).map(p=>p.split(',').map(Number))
}
function clip64(vertices,left,top,right,bottom){
 let v=vertices;
 for(const [axis,bound,sign] of [[0,left,1],[0,right,-1],[1,top,1],[1,bottom,-1]]){
  if(!v.length)break;
  const out=[];let prev=v[v.length-1],a=(prev[axis]-bound)*sign;
  for(const p of v){
   const b=(p[axis]-bound)*sign;
   if((a<0)!==(b<0)){
    const t=a/(a-b),other=1-axis;
    const cross=[bound,bound];cross[other]=prev[other]+t*(p[other]-prev[other]);out.push(cross)
   }
   if(b>=0)out.push(p);
   prev=p;a=b
  }
  v=out
 }
 return v
}
function land64(ctx){
 const x0=cx-(screenX+2)/S,y0=cy-(screenY+2)/S,x1=cx+(screenX+2)/S,y1=cy+(screenY+2)/S;
 for(const [x,y,r,b,path,coords] of land5){
  if(x>x1||r<x0||y>y1||b<y0)continue;
  if(!coords||Math.max(r-x,b-y)*S<8192){ctx.fill(path);continue}
  const clipped=clip64(coords,x0,y0,x1,y1);
  if(clipped.length<3)continue;
  ctx.beginPath();ctx.moveTo(...clipped[0]);
  for(let i=1;i<clipped.length;i++)ctx.lineTo(...clipped[i]);
  ctx.closePath();ctx.fill()
 }
}
function backup5(){
 const k=[W,H,cx,cy,S,dark,english,cities5.length,land5.length,layers.labels].join('|');if(k===save5)return;
 background5.labels64=layers.labels;background5.en64=english;
 background5.land64=land5.length;background5.cities64=cities5.length;
 save5=k;background5.dark11=dark;background5.x9=cx;background5.y9=cy;background5.s9=S;background5.style.transform='none';
 background5.width=W;background5.height=H;
 const ctx=background5.getContext('2d');
 ctx.fillStyle=dark?'#303844':'#e4e4e4';ctx.fillRect(0,0,W,H);
 ctx.save();ctx.translate(screenX-cx*S,screenY-cy*S);ctx.scale(S,S);
 ctx.fillStyle=dark?'#464648':'#fafafa';
 land64(ctx);
 ctx.restore();ctx.strokeStyle=dark?'#ffffff13':'#6868680e';ctx.beginPath();
 for(let x=(screenX-cx*S)%100;x<W;x+=100){ctx.moveTo(x,0);ctx.lineTo(x,H)}
 for(let y=(screenY-cy*S)%100;y<H;y+=100){ctx.moveTo(0,y);ctx.lineTo(W,y)}
 ctx.stroke();
 if(layers.labels){
  ctx.fillStyle=dark?'#dedee1':'#5f5f5f';ctx.font='500 13px Inter';const drawn=[];
  for(const p of visibleCities9(cx,cy,screenX/S,screenY/S)){
   if(Math.abs(p.x-cx)*S>screenX||Math.abs(p.y-cy)*S>screenY)continue;
   const [x,y]=position(p.x,p.y);
   if(drawn.every(([a,b])=>Math.abs(x-a)>113||Math.abs(y-b)>30)){ctx.fillText(name6(p),x,y);drawn.push([x,y])}if(drawn.length>70)break
  }
 }
}
retry5.onclick=()=>{cache.forEach((im,k)=>{if(im.dataset.fail){detach9(k,im);cache.delete(k)}});paint()};
