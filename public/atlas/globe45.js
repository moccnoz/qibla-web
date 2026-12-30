// Coordinate candidates only. Geometry and prayer direction are never inferred here.
const Globe45=(()=>{
 const types={n:'node',r:'relation',w:'way'};
 const key=k=>types[k[0]]+':'+k.slice(1);
 const prefix=word=>Array.from(word).slice(0,3).join('');
 function slot(word){
  let n=0;
  for(const c of prefix(word))n=(n*131+c.codePointAt(0))%1021;
  return n
 }
 const terms=(text,P)=>P.fold(text).split(' ').filter(x=>x.length>=3&&!P.words.test(x));
 function unpack(r){
  const [code,y,x,country,name,city,flags,en,tr,wd,commons]=r;
  if(!/^[nwr][1-9]\d{0,14}$/.test(code)||!Number.isSafeInteger(y)||!Number.isSafeInteger(x)||Math.abs(y)>85e6||Math.abs(x)>180e6||!/^[A-Z]{2}$/.test(country)||!Number.isInteger(flags)||flags<0||flags>7||![name,city,en,tr,wd,commons].every(v=>v===undefined||typeof v==='string'&&v.length<=200))throw Error('invalid record');
  const tags={amenity:'place_of_worship',religion:'muslim'};
  if(name)tags.name=name;
  if(en)tags['name:en']=en;
  if(tr)tags['name:tr']=tr;
  if(wd)tags.wikidata=wd;
  if(commons)tags.wikimedia_commons=commons;
  if(flags&1)tags.place_of_worship='musalla';
  return [{type:types[code[0]],id:+code.slice(1),lat:y/1e6,lon:x/1e6,tags},city,country,'2026-12-25',flags]
 }
 return {key,slot,terms,unpack}
})();
if(typeof module==='object')module.exports=Globe45;

const Atlas45=(()=>{
 let manifest,loading,nextTry=0;
 function prime(){
  if(manifest)return Promise.resolve(manifest);
  if(loading)return loading;
  if(Date.now()<nextTry)return Promise.reject(Error('cooldown'));
  loading=Region29.demand('regions45/'+Coverage45.manifest,undefined,12000).then(pack=>{
   if(!pack?.world||!pack.cells||!pack.search||pack.size!==384)throw Error('index');
   manifest=pack;return pack
  }).catch(e=>{nextTry=Date.now()+8000;setTimeout(()=>queuePaint(true),8050);throw e}).finally(()=>{loading=null;queuePaint(true)});
  return loading
 }
 const local={world:{},cells:{},size:384},regions=new Set(),pending=new Map();
 let fallback=false,compact,small;
 // Avoid a second round trip per region on a long trip. A constrained browser
 // only downloads the regional subsets needed by its current viewport.
 function compactIndex(){
  if(compact||small)return;
  small=Region29.demand('regions45/'+Zones46.smallName,undefined,8000).then(part=>{
   if(!part?.world||part.size!==384||!Array.isArray(part.cells))throw Error('map index');
   // Check the compact schema once, materialize only requested cells.
   if(!part.cells.every(t=>typeof t==='string'&&/^[0-9a-f]{12}[0-9a-z]+$/.test(t)))throw Error('bad token');
   compact={size:384,world:part.world,cells:Object.create(null),tokens:part.cells}
  }).catch(()=>{fallback=true}).finally(()=>{small=null;queuePaint(true)})
 }
 function zoneView(x,y,w,h){
  const size=Zones46.size,targets=new Set();
  for(let i=Math.floor((x-w)/size);i<=Math.floor((x+w)/size);i++)
   for(let j=Math.floor((y-h)/size);j<=Math.floor((y+h)/size);j++){
    const file=Zones46.files[i+'_'+j];
    if(file&&!regions.has(file))targets.add(file)
   }
  for(const [file,ctrl] of pending)if(!targets.has(file)){
   pending.delete(file);ctrl.abort()
  }
  for(const file of targets){
   if(pending.size>=2)break;
   if(pending.has(file))continue;
   const ctrl=new AbortController();
   pending.set(file,ctrl);
   Region29.demand('regions45/'+file,ctrl.signal,6000).then(zone=>{
    if(ctrl.signal.aborted)return;
    if(!zone?.cells||!zone.world||zone.size!==local.size)throw Error('region');
    Object.assign(local.world,zone.world);Object.assign(local.cells,zone.cells);
    regions.add(file)
   }).catch(()=>{if(!ctrl.signal.aborted)fallback=true}).finally(()=>{
    if(pending.get(file)===ctrl){pending.delete(file);queuePaint(true)}
   })
  }
 }
 function view(x,y,w,h,read){
  // The Istanbul core is covered exclusively by the Turkish inventory.
  if(x-w>=0&&x+w<=10&&y-h>=-2&&y+h<=8)return [];
  if(!manifest&&!fallback&&typeof Zones46!=='undefined'&&Zones46.manifest===Coverage45.manifest){
   if(![x,y,w,h].every(Number.isFinite)||w<=0||h<=0||w>200||h>200)return [];
   if(compact)return read(compact,compact,x,y,w,h,true);
   const conn=globalThis.navigator?.connection;
   // Fetch the first region alone. Keep reading it during the first pan.
   // Only switch to the global index on a trip outside that region.
   if(regions.size&&!conn?.saveData&&!/2g/.test(conn?.effectiveType||'')){
    const size=Zones46.size;
    for(let i=Math.floor((x-w)/size);i<=Math.floor((x+w)/size);i++)
     for(let j=Math.floor((y-h)/size);j<=Math.floor((y+h)/size);j++)
      if(Zones46.files[i+'_'+j]&&!regions.has(Zones46.files[i+'_'+j])){
       compactIndex();return read(local,local,x,y,w,h,true)
      }
    return read(local,local,x,y,w,h,true)
   }
   zoneView(x,y,w,h);
   return read(local,local,x,y,w,h,true)
  }
  if(!manifest){if(!loading&&Date.now()>=nextTry)prime().catch(()=>{});return []}
  return read(manifest,manifest,x,y,w,h,true)
 }
 function entryFor(id){
  if(!/^g(?:0|[1-9]\d*)$/.test(id))return;
  const known=manifest?.cells[id]||local.cells[id]||compact?.cells[id];
  if(known)return known;
  const token=compact?.tokens[+id.slice(1)];
  if(token)return compact.cells[id]=[id+'-'+token.slice(0,12)+'.json',null,parseInt(token.slice(12),36)]
 }
 function predict(x,y,w,h,read){
  const pack=manifest||compact||local,options=[];
  for(const id of read(pack,pack,x,y,w,h,true)){
   const e=entryFor(id);
   if(e&&e[2]<=120&&(!e[1]||e[1]<=96000))options.push([id,'regions45/'+e[0]])
  }
  return options
 }
 async function load(id,signal){
  const entry=entryFor(id)||(await prime()).cells[id];
  if(!entry||!/^g\d+$/.test(id))throw Error('cell');
  const part=await Region29.demand('regions45/'+entry[0],signal,8500);
  if(part.id!==id||part.records?.length!==entry[2])throw Error('incomplete');
  const records=part.records.map(Globe45.unpack);
  if(records.some(([o])=>!Places18.valid(o)))throw Error('invalid');
  return {id,records}
 }
 const cache=new Map(),countries=new Map();
 const labels=cc=>{
  if(!countries.has(cc))countries.set(cc,Places18.fold([cc,tr5.of(cc),en5.of(cc),({US:'usa abd',GB:'uk england ingiltere',AE:'uae bae',SA:'ksa',DE:'deutschland'})[cc]].filter(Boolean).join(' ')));
  return countries.get(cc)
 };
 let countryWords;
 function narrower(parts,pack){
  countryWords??=new Set(Object.keys(Coverage45.counts).flatMap(cc=>labels(cc).split(' ')));
  const candidates=parts.filter(x=>!countryWords.has(x));
  return (candidates.length?candidates:parts).map(Globe45.slot).filter(x=>pack.search[x]).sort((a,b)=>pack.search[a][1]-pack.search[b][1])[0]
 }
 function match(rows,parts,raw,has){
  const found=[];
  for(const r of rows){
   const label=Places18.fold(r[2]),name=Places18.fold(r[2]+' '+r[5]),all=name+' '+Places18.fold(r[3])+' '+labels(r[4]);
   if(parts.every(x=>all.includes(x))&&!has(Globe45.key(r[0]))){
    const score=(label===raw?40:label.startsWith(raw)?20:0)+parts.filter(x=>name.includes(x)).length*2+(r[6]&2?0:1);
    found.push({r,score})
   }
  }
  return found.sort((a,b)=>b.score-a.score||Interest131.score(b.r[0])-Interest131.score(a.r[0]))
 }
 let current,timer,serial=0;
 function render(c){
  if(c.failed)return el('again45',T('Dünya dizinini yeniden dene','Retry world directory'),'more6');
  if(!c.rows)return '<div class="sectiontitle" role="status">'+T('Dünya dizini taranıyor…','Searching world index…')+'</div>';
  if(!c.rows.length)return c.solo?'<div class="sectiontitle" role="status">'+T('Kayıtlı sonuç yok','No local results')+'</div>':'';
  return '<div class="sectiontitle">'+T('Dünya dizini','World index')+' · '+c.rows.length+'</div>'+c.rows.slice(0,12).map(({r},i)=>{
   const city=(r[6]&2?'≈ ':'')+r[3];
   return el('globe45:'+c.id+':'+i,'<i>'+ic('mosque',18)+'</i><span>'+esc(Locale52.label({n:r[2],type:r[0][0],id:r[0].slice(1),tags:{'name:en':r[5]}}))+'<small>'+esc(loc5({foreign:true,d:city,cc:r[4]}))+'</small></span>','searchrow')
  }).join('')+(c.rows.length>12?'<div class="sectiontitle">'+T('İlk 12 sonuç · Şehir ekleyerek daraltın','First 12 · Add a city')+'</div>':'')
 }
 async function request(c){
  try{
   const pack=await prime();if(c!==current)return;
   const id=narrower(c.parts,pack);
   if(id==null)c.rows=[];
   else{
    let rows=cache.get(id);
    if(!rows){
     rows=await Region29.demand('regions45/'+pack.search[id][0],c.ctrl.signal,12000);
     if(!Array.isArray(rows)||c!==current)return;
     cache.set(id,rows);if(cache.size>4)cache.delete(cache.keys().next().value)
    }
    c.rows=match(rows,c.parts,c.raw,k=>idx5.has(k))
   }
  }catch{c.failed=true}
  const slot=$('#global45');
  if(c===current&&slot&&!results.hidden&&String(c.id)===slot.dataset.version)slot.innerHTML=render(c)
 }
 function clear(){clearTimeout(timer);current?.ctrl.abort();current=null}
 function search(q,solo=false){
  const raw=Places18.fold(q).slice(0,120),parts=Globe45.terms(raw,Places18);
  if(!parts.length||/^[-\d., ]+$/.test(q)){clear();return ''}
  if(current?.raw!==raw){
   clear();const c=current={id:++serial,ctrl:new AbortController(),parts,raw};
   timer=setTimeout(()=>request(c),140)
  }
  current.solo=solo;
  return '<div id="global45" data-version="'+current.id+'">'+render(current)+'</div>'
 }
 async function open(version,i){
  const c=current,r=c?.rows?.[i]?.r;
  if(!r||version!==c.id)return;
  const q=$('#query').value;
  try{
   const cell=await load(r[1],c.ctrl.signal);
   if(c!==current||results.hidden||q!==$('#query').value)return;
   const row=cell.records.find(([o])=>dbKey(o)===Globe45.key(r[0]));
   if(!row)throw Error('not found');
   const ix=Geo30.add45(row);if(ix<0)throw Error('invalid');
   Interest131.choose(r[0],true);if(orbitUI.active)orbitUI.flip(false);moveTo(ix)
  }catch{if(c===current&&!results.hidden)toast(T('Konum yüklenemedi, tekrar deneyin.','Could not load place. Please retry.'))}
 }
 return {prime,view,load,predict,search,open,clear,match,narrower,pending:()=>!!small||!!loading||pending.size>0,retry:()=>{clear();nextTry=0;showResults()}}
})();
