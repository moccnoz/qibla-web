// Nationwide points stay outside the per-frame places array until selected.
const Turkey20=(()=>{
const types={w:'way',n:'node',r:'relation',k:'konya',e:'eren',g:'geonames'};
 const source={w:'OpenStreetMap',r:'OpenStreetMap',n:'OpenStreetMap',k:'Konya BŞB',e:'erenfazlioglu',g:'GeoNames'};
 const licenses={w:'© OpenStreetMap contributors ODbL',e:'erenfazlioglu Apache 2.0',g:'GeoNames CC BY 4.0',k:'Konya BŞB CC BY 4.0'};
 const refs=r=>[r[0],...(r[6]?r[6].split(','):[])];
 const credit=r=>[...new Set(refs(r).map(k=>licenses[k[0]]||licenses.w))].join(' · ');
 const id=p=>p&&types[p.type[0]]===p.type?p.type[0]+p.id:'';
 const get=async file=>{const response=await fetch('tr20/'+file+'.json');if(!response.ok)throw Error(file);return response.json()};
 const tick=()=>globalThis.scheduler?.yield?.()??new Promise(resolve=>setTimeout(resolve,0));
 let indexing28=false,search28=null,rows=[],axes=[],districts,stats,areas,ready,grid,words,coords,lookup=new Map(),bound=new Map();
 const shapes=new Map(),number=p=>lookup.get(id(p));
 const provenance=p=>rows[number(p)]?credit(rows[number(p)]):licenses.w;
 const cell=(x,y)=>x*10000+y;
 // OSM names matched by object ID and coordinates when building the inventory.
 const tagged102={"w380034658": "Önder Merkez Camii", "w601490839": "Yolçatı Köyü Cami", "w1252219340": "Yeşiltepe Köyü Cami", "w1258514580": "Tavak Köü Cami", "w600763924": "Mustafa Emine Durna Cami", "w960057635": "Bakacak Köyü Cami", "w506395383": "Ahmediye Cami", "w461296115": "İpekyolu Hatuniye Camii", "w1592186111": "Doğtaş Camii", "w1564754180": "Molla Gürani Cami"};
 // Unique nearby OSM snapshot candidates only. Do not use as verified identity.
 const hints103={w496659626:'Kaleyolu Mahallesi Camii',e2795429:'Asri Mezarlık Cami',e974969:'Asfalt Cami ve Kuran Kursu'};
 const suggestion103=p=>{
  const r=rows[number(p)];
  return r&&id(p)===r[0]&&!name50(r)&&Math.hypot(p.lat-r[2]/1e6,(p.lng-r[3]/1e6)*.78)*111200<10?hints103[r[0]]:''
 };
 const name50=r=>r[1]&&!Locale52.unnamed102(r[1])?r[1]:tagged102[r[0]]||(typeof Names50!=='undefined'&&Names50.label(r[0]))||'';
 function known102(p){
  const r=rows[number(p)];
  if(r&&Math.hypot(p.lat-r[2]/1e6,(p.lng-r[3]/1e6)*.78)*111200<=45)return name50(r)
 }
 function bind(p,i){
  const j=number(p);if(j==null)return;
  const old=bound.get(j);
  if(old!=null&&old!==i){
   if(places[old].unknown&&!p.unknown)places[old].duplicate20=true;
   else{p.duplicate20=true;return}
  }
  bound.set(j,i);
  const r=rows[j];
  p.tags={...Checks21.tags(r[0]),...p.tags};
  if(name50(r)&&(!p.n||/^(İsimsiz cami|Unnamed mosque|Cami|Camii|Mosque)$/i.test(p.n))){
   p.name=p.n=name50(r);p.words+=' '+normalize6(p.n);p.search6=null
  }
 }
 let full29=false,loader29,last29='',pending29=false,failed29=false;
 function stage29({records,loc}){
  if(full29)return;
  if(!grid){grid=new Map();districts=[];coords=[];areas=Packs29.names}
  Object.assign(districts,loc);
  const changed=new Set();
  for(const [j,r,axis] of records){
   if(rows[j])continue;
   const [x,y]=xy5(r[2]/1e6,r[3]/1e6),key=cell(Math.floor(x),Math.floor(y));
   if(!grid.has(key))grid.set(key,[]);
   grid.get(key).push(j);rows[j]=r;axes[j]=axis;
   coords[j*2]=x;coords[j*2+1]=y;
   for(const k of refs(r)){
    lookup.set(k,j);
    const i=idx5.get(types[k[0]]+':'+k.slice(1));if(i!=null)changed.add(i)
   }
  }
  for(const i of [...changed].sort((a,b)=>a-b))bind(places[i],i);
  return changed.has(selected)
 }
 function region29(){
  if(full29)return false;
  if(!loader29){
   const cells={...Packs29.cells,...Packs30.cells};
   loader29=Region29.stream({cells,total:Packs29.total},batch=>{
    const selectedChanged=stage29(batch);last29=null;queuePaint(true);
    if(selectedChanged){attach(selected);cardUI()}
   },()=>{pending29=false;start()},(file,signal)=>file[0]==='t'?Region29.demand('regions30/'+file,signal):Region29.get(file,signal))
  }
  const ids=S>=20&&layers.pins&&!document.hidden?Geo30.wanted(Packs30,Packs29,cx,cy,W/(2*S),H/(2*S)):[];
  const key=ids.join('|');
  if(last29!==key){
   last29=key;pending29=loader29.move(ids)
  }
  return pending29
 }
 async function install(data,meta,onPoints){
  const list=data.r,loc=data.d;
  if(!list.length||list.length!==meta.total||Object.keys(meta.areas).length!==81)throw Error('inventory');
  const byId=new Map(),xy=new Float64Array(2*list.length),index=new Map(),tokens=[];
  const names=loc.map(t=>normalize6(t.join(' ')));
  for(let j=0;j<list.length;j++){
   const r=list[j],[x,y]=xy5(r[2]/1e6,r[3]/1e6);
   xy[2*j]=x;xy[2*j+1]=y;
   const bucket=cell(Math.floor(x),Math.floor(y));
   if(!index.has(bucket))index.set(bucket,[]);
   index.get(bucket).push(j);
   for(const k of refs(r))byId.set(k,j);
   // Point geometry is available before text indexing and optional evidence.
   if(j%1600===1599)await tick()
  }
  full29=true;loader29?.finish();pending29=false;
  axes=data.a||[];stats=meta;areas=Object.keys(stats.areas);districts=loc;coords=xy;words=tokens;lookup=byId;grid=index;rows=list;bound=new Map();
  search28=null;places.forEach(bind);
  if(onPoints)onPoints();
  const ix=Speed28.index();
  for(let j=0;j<list.length;j++){
   const r=list[j];
   const s=tokens[j]=Places18.fold(r[7]?.length?[name50(r),...r[7]].join(' '):name50(r))+' '+names[r[4]]+' '+Places18.fold(hints103[r[0]]||'')+' '+Places18.fold(typeof Local71==='undefined'?'':Local71.alias(r[0]));
   ix.add(s,j);
   if(j%850===849)await tick()
  }
  if(rows===list)search28=ix
 }
 function start(){
  if(!ready){if(typeof Enrich121!=='undefined')Enrich121.start();failed29=false;indexing28=true;ready=Promise.all([get('index'),get('stats')]).then(async ([data,meta])=>{
   await install(data,meta,()=>{queuePaint();attach(selected)});
   // Enrichment must never gate pins, search, or a selected footprint.
   Checks21.load(data,lookup,decisions).then(()=>{places.forEach(bind);cardUI();queuePaint()}).catch(()=>{});
  }).then(()=>{
   indexing28=false;
   if(!results.hidden&&!querying5){if(near6)nearList5(near6);else if($('#query').value)showResults()}
   attach(selected);cardUI();queuePaint();refresh6();ready8();return true
  }).catch(()=>{indexing28=false;failed29=true;ready=null;if(!results.hidden&&!near6&&!querying5)showResults();return false})}
  return ready
 }
 function preview(j){
  const r=rows[j],[area,town]=districts[r[4]],k=r[0];
  const p={type:types[k[0]],id:+k.slice(1),cc:'TR',n:name50(r)||T('İsimsiz cami','Unnamed mosque'),d:[town,area].filter(Boolean).join(', '),
   lat:r[2]/1e6,lng:r[3]/1e6,x:coords[j*2],y:coords[j*2+1],aux:true,unknown:true,foreign:true,featured:true,axis:null,baseAxis:null,tags:{...Checks21.tags(k),...(r[5]&4?{access:'private'}:{})}};
  calc(p);p.qibla=p.q;p.delta=null;
  if(Number.isFinite(axes[j])){p.aux=false;p.axis=p.baseAxis=axes[j]/10000;p.delta=Math.abs(Optics.ax(p.axis-p.q))}
  return p
 }
 function within(x,y,w,h,visit){
  if(!grid||x+w< -200||x-w>760||y+h< -100||y-h>360)return;
  const test=j=>{if(rows[j]&&!bound.has(j)&&Math.abs(coords[j*2]-x)<=w&&Math.abs(coords[j*2+1]-y)<=h)visit(j)};
  if(w*h>12000){for(let j=0;j<rows.length;j++)test(j);return}
  for(let u=Math.floor(x-w);u<=Math.floor(x+w);u++)for(let v=Math.floor(y-h);v<=Math.floor(y+h);v++){
   const batch=grid.get(cell(u,v));if(batch)batch.forEach(test)
  }
 }
 function measured(p){
  if(!p.unknown)return p;
  const j=number(p);return Number.isFinite(axes[j])?preview(j):p
 }
 const deltas22=new Map();
 function visible(draw){
  if(S<20)return;
  within(cx,cy,W/(2*S),H/(2*S),j=>{
   const aux=!Number.isFinite(axes[j]);
   if(!aux&&!deltas22.has(j))deltas22.set(j,preview(j).delta);
   draw({x:coords[2*j],y:coords[2*j+1],n:name50(rows[j])||T('İsimsiz cami','Unnamed mosque'),featured:true,aux,delta:deltas22.get(j)},-1-j)
  })
 }
 function frame(list){list=list.map(measured);within(cx,cy,W/(2*S),H/(2*S),j=>list.push(preview(j)));return list}
 function near(center,radius,list){
  const [x,y]=xy5(center.lat,center.lng);
  within(x,y,radius/1500,radius/1500,j=>{
   const p=preview(j),d=metric6(center,p);
   if(d.m<=radius)list.push({...d,p,i:-1-j,deg:p.delta})
  })
 }
 const room=/^mesci(?:t|d|di|tler|tleri)$/;
 function search(text,base){
  const q=normalize6(text).slice(0,120);
  if(!rows.length||!search28||q.length<2)return base;
  const parts=q.split(' '),want=parts.some(t=>room.test(t));
  const terms=parts.filter(t=>!Places18.words.test(t)&&!['turkiye','turkey','tr'].includes(t)&&!room.test(t));
  if(!terms.length&&!want&&!parts.some(t=>['turkiye','turkey','tr','cami','camii','camiler'].includes(t)))return base;
  const found=[],top=[],used=new Set(base.map(i=>number(places[i])));
  const candidates=search28?.shortlist(terms);
  for(let i=0,n=candidates?candidates.length:rows.length;i<n;i++){
   const j=candidates?candidates[i]:i;
   if(want&&!(rows[j][5]&8)||used.has(j))continue;
   const s=words[j];
   if(!terms.every(t=>s.includes(t)))continue;
   (s.startsWith(q)?top:found).push(bound.get(j)??-1-j)
  }
  if(typeof Enrich121!=='undefined'&&terms.some(w=>w.length>2)){
   const extra=Enrich121.matches(terms,(id,text)=>{
    const j=lookup.get(id);
    if(j==null||used.has(j)||want&&!(rows[j][5]&8))return;
    if(terms.every(t=>(words[j]+' '+text).includes(t)))return bound.get(j)??-1-j
   });
   found.push(...extra)
  }
  if(typeof UX120!=='undefined'){
   const extra=UX120.streetMatches(terms,(id,y,x,address)=>{
    const j=lookup.get(id),r=rows[j];
    if(!r||used.has(j)||want&&!(r[5]&8)||Math.hypot((r[2]/1e6-y)*111200,(r[3]/1e6-x)*84000)>45)return;
    const line=words[j]+' '+address;
    if(terms.every(t=>line.includes(t)))return bound.get(j)??-1-j
   });
   return [...new Set([...top,...base,...found,...extra])]
  }
  return [...top,...base,...found]
 }
 async function attach(i){
  const p=places[i],j=number(p),r=rows[j];
  if(!r||!(r[5]&1)||p.poly?.length||!p.unknown&&!Number.isFinite(p.baseAxis))return;
  const a=areas.indexOf(districts[r[4]][0]);
  if(!shapes.has(a)){
   if(shapes.size>=4)shapes.delete(shapes.keys().next().value);
   shapes.set(a,get(a))
  }
  try{
   const data=(await shapes.get(a))[r[0]],poly=[];
   if(places[i]!==p||!data||metric6(p,preview(j)).m>75)return;
   for(let k=0;k<data.length;k+=2)poly.push([(r[2]+data[k])/1e6,(r[3]+data[k+1])/1e6]);
   if(p.unknown)add5({...p,poly});else p.poly=poly;
   if(selected===i){remember5();cardUI();queuePaint();orbitUI.resume22?.()}
  }catch{shapes.delete(a);if(selected===i)toast(T('Bina izi yüklenemedi. Konumu yeniden seçin.','Could not load outline. Select again.'))}
 }
 function pick(j){
  const i=bound.get(j)??add5(preview(j));
  if(i>=0)moveTo(i)
 }
const fmt=n=>n.toLocaleString(english?'en':'tr');
 const panel=()=>$('#tr20'),find=s=>panel().querySelector(s);
 const badge=p=>{
  const j=number(p),r=rows[j];if(!r)return '';
  return `<button class="badge20" data-a="tr20:${j}">${ic('map',16)}${r[5]&2?T('Olası tekrar','Possible duplicate'):T('Konum kaydı','Location record')} · ${refs(r).length} ${T('kayıt','records')} ↗</button>`
 };
 const close20=()=>`<button class="x20" data-op="close" aria-label="${T('Kapat','Close')}">${ic('x',19)}</button>`;
 const label=r=>esc(Locale52.label({n:name50(r),d:districts[r[4]][1],id:r[0]}));
 const pos=r=>(r[2]/1e6).toFixed(6)+', '+(r[3]/1e6).toFixed(6);
 const sub=r=>esc(districts[r[4]].slice().reverse().filter(Boolean).join(', '));
 const ext=(url,t)=>`<a href="${esc(url)}" target="_blank" rel="noopener noreferrer">${esc(t)} ↗</a>`;
 const urls={e:'https://huggingface.co/datasets/erenfazlioglu/turkiyecamiler50k',k:'https://acikveri.konya.bel.tr/dataset/camiler',g:'https://www.geonames.org/',w:'https://www.openstreetmap.org/copyright'};
 function sourceLine(k){
  const a=k[0],n=k.slice(1),url=a==='g'?urls.g+n:urls[a]&&a!=='w'?urls[a]:'https://www.openstreetmap.org/'+types[a]+'/'+n;
  return ext(url,source[a]+' · '+k)
 }
 const sum=o=>Object.values(o).reduce((a,b)=>a+b,0);
 const decisions=read('pairReview20',{}),pairKey=(a,b)=>a+'_'+b;
 let report35,request35,failed35=false;
 const tags35=()=>({
  name:T('Uyumlu ad ve bina izi','Name and outline agree'),wall:T('Tek ad ve yakın bina sınırı','Unique name near outline'),
  buildings:T('İki bina izi','Two building outlines'),boundary:T('İlçe veya erişim kontrolü','Check district or access'),type:T('Tür farkı','Different types'),
  points:T('Bina izi yetersiz','Insufficient outline'),multiple:T('Çoklu eşleşme','Multiple candidates'),crowded:T('Yakında başka aday var','Another site nearby'),
  distance:T('Mesafe sınırı aşıldı','Distance limit exceeded'),legacy:T('Mevcut grupta','Already grouped'),check:T('Ek kanıt gerekli','More evidence needed'),conflict:T('Karşı kayıt çelişkili','Conflicting peer'),
  dual:T('İki kaynak ve ad uyumu','Two sources and name agree'),single:T('Tek yerleşim kaynağı','Single locality source'),village:T('Adres uyumlu · adı kontrol et','Address agrees · check name'),
  nearName:T('Yakındaki kayıt · adı kontrol et','Nearby record · check name'),prior:T('Yakındaki ad · zayıf kanıt','Nearby name · weak support'),
  dense:T('Yakında başka konum var','Nearby locations'),remote:T('Yerleşim belirsiz','Unclear locality'),taken:T('Ortak kayıt adayı','Competing record'),noShape:T('Bina izi eksik','Missing outline'),noMatch:T('Tekil adres bulunamadı','No unique address')
 });
 const methods35=new Set(['dual','single','village']);
 const pair35=x=>x==='name'||x==='wall';
 const entry35=k=>report35?.records[k];
 const tags36=()=>({
  inside:T('Aynı bina içinde','Inside the same building'),
  near:T('Bina sınırına yakın','Close to outline'),
  other:T('Farklı bina olasılığı','Potentially separate buildings'),
  unscored:T('Örtüşüyor · puan yok','Overlap · no score'),
  weak:T('Bina kanıtı zayıf','Weak building evidence'),
  missing:T('İkinci bina izi eksik','No usable second outline')
 });
 const entry36=k=>pair35(entry35(k)?.[0])?report35?.pairInfo.get(k):null;
 function fields36(k){
  const v=entry36(k)||[];
  return Array.from({length:6},(_,i)=>v[i+1]??'')
 }
 const options35=()=>report35?[
   ['35-pairs',T('Öncelikli çiftler','Priority pairs')],['35-names',T('Yeni ad önerileri','New name proposals')],
   ...Object.entries(tags36()).map(([id,title])=>['35-ml-'+id,title]),
   ...Object.entries(tags35()).map(([id,title])=>['35-'+id,title])]:[];
 function matches35(k,filter){
  const item=entry35(k);
  if(!item)return false;
  if(filter.startsWith('35-ml-'))return report35.first.has(k)&&entry36(k)?.[1]===filter.slice(6);
  if(filter==='35-pairs')return report35.first.has(k);
  if(filter==='35-names')return methods35.has(item[0]);
  return item[0]===filter.slice(3)
 }
 function summary35(){
  if(!report35)return '<button class="start35" data-op="load35" '+(request35?'disabled':'')+'>'+ic('layers',16)+(request35?T('İnceleme yükleniyor…','Loading review…'):failed35?T('İncelemeyi yeniden yükle','Retry review'):T('Çiftleri ve isimsiz konumları incele','Review pairs and unnamed sites'))+'</button>';
  const values=report35.byArea.get(province)||[0,0];
  return '<div class="audit34">'+options35().slice(0,2).map(([id,title],j)=>'<button data-op="filter21" data-v="'+id+'" aria-pressed="'+(mode===id)+'"><b>'+fmt(values[j])+'</b>'+title+'</button>').join('')+'</div><small>'+T('Çiftleri filtreleyerek OSM ve Microsoft bina izlerini karşılaştır. Kayıtlar ve sayım korunur.','Filter pairs to compare OSM and Microsoft footprints. Records and totals stay unchanged.')+'</small>'
 }
 async function load35(){
  if(request35||report35)return;
  request35=true;failed35=false;
  find('#audit35').innerHTML=summary35();
  try{
   const doc=await fetch('tr20/review35.json',{cache:'no-cache',signal:AbortSignal.timeout(12000)}).then(r=>r.json());
   if(doc.version!==35||doc.stamp!==stats.stamp||doc.sha256!==cross30.sha256)throw Error('snapshot');
   const first=new Set(),byArea=new Map(),search=new Map(),tags=tags35();
   for(const [k,v] of Object.entries(doc.records)){
    const j=lookup.get(k),kind=v[0];
    if(!Object.hasOwn(tags,kind)||!['duplicate','unnamed'].includes(code34(j)))throw Error('index');
    if(methods35.has(kind))search.set(j,normalize6(v.at(-1)));
    if(pair35(kind)){
     const other=rows[v[1]][0];
     if(first.has(other))continue;
     first.add(k)
    }else if(!methods35.has(kind))continue;
    for(const area of ['',districts[rows[j][4]][0]]){
     const counts=byArea.get(area)||[0,0];
     counts[Number(!pair35(kind))]++;byArea.set(area,counts)
    }
   }
   const pairInfo=new Map(),labels=tags36();
   for(const [k,v] of Object.entries(doc.audit36?.pairs||{})){
    const a=first.has(k)?k:v[0],b=a===k?v[0]:k;
    if(!Object.hasOwn(labels,v[1])||!first.has(a)||rows[doc.records[a][1]][0]!==b||pairInfo.has(k)||pairInfo.has(v[0]))throw Error('pair');
    pairInfo.set(k,v);pairInfo.set(v[0],v)
   }
   if(pairInfo.size!==2*first.size)throw Error('incomplete');
   report35={...doc,first,byArea,search,pairInfo}
  }catch{failed35=true}
  request35=false;
  if(panel().open&&find('#audit35')){
   find('#audit35').innerHTML=summary35();
   for(const [id,title] of options35())find('#flag20').add(new Option(title,id));
   render()
  }
 }
 function fields35(k){
  const v=entry35(k);if(!v)return Array(10).fill('');
  const [kind,idx,d,w]=v;
  if(methods35.has(kind))return [kind,'','','',idx,v.at(-1),d,w,v.length===7?v[4]:'',v.length===7?v[5]:''];
  return [kind,rows[idx]?.[0]||'',d??'',w??'','',rows[idx]?.[1]||'','','','','']
 }
 function line35(k,detail=false){
  if(!entry35(k))return '';
  const [kind,peer,m,gap,id,name,node,range,gn,gm]=fields35(k);
  const parts=[tags35()[kind]],v=entry36(k);
  if(v){
   parts.push(tags36()[v[1]]);
   if(detail&&v.length===7){
    parts.push(T('Bina örtüşmesi %','Outline overlap ')+Math.round(v[2]*100)+(english?'%':''),'Microsoft · '+fmt(v[3])+' m');
    if(v[6]<0)parts.push(T('Kaynak puanı yok','No source score'))
   }
  }
  if(name)parts.push(esc(name));
  if(detail){
   if(id)parts.push('CSV #'+id,'OSM #'+node+' · '+fmt(range)+' m');
   if(gn)parts.push('GeoNames #'+gn+' · '+fmt(gm)+' m');
   if(peer)parts.push(esc(peer));
   if(m!=='')parts.push(T('Noktalar arası ','Between points ')+fmt(m)+' m');
   if(gap!=='')parts.push(T('Bina izine ','To outline ')+fmt(gap)+' m');
  }
  return '<small class="why35">'+parts.join(' · ')+'</small>'
 }
 let cross30,review30;
 const matched30=k=>cross30?.links[k];
 const reasons34=()=>({
  duplicate:T('Olası mükerrer','Possible duplicate'),other:T('Yeterli ad veya adres eşleşmesi yok','Insufficient name or address match'),
  ambiguous:T('Belirsiz eşleşme','Ambiguous match'),unnamed:T('Adı eksik','Missing name'),generic:T('Genel veya kısa ad','Generic or short name'),
  conflict:T('Çelişen kayıtlar','Conflicting records'),area:T('İlçe eksik','Missing district'),private:T('Özel erişim','Private access')
 });
 const code34=j=>cross30?.categories?.[cross30.codes?.[j]]||'';
 const methods34=()=>({district34:T('yerleşim ve ad','locality and name'),alias34:T('ilçede tek ad','unique district name'),spelling34:T('yerleşim ve benzer ad','locality and similar name'),village34:T('köy ve tek bina adayı','village and isolated footprint')});
 function audit34(){
  if(!cross30?.codes)return '';
  const metrics=province?counts19.provinces.find(row=>row[0]===province)?.[1]:counts19.countries[0][1];
  if(!metrics)return '';
  return '<div class="audit34">'+[['reg30',T('Eşleşme önerisi','Proposed'),metrics.linked],['waiting34',T('Bekleyen','Unmatched'),metrics.mapped-metrics.linked]].map(([key,title,n])=>'<button data-op="filter21" data-v="'+key+'" aria-pressed="'+(mode===key)+'"><b>'+fmt(n)+'</b>'+title+'</button>').join('')+'</div>'
 }
 const options32=()=>[['waiting34',T('Tüm bekleyenler','All unmatched')],['new34',T('Yeni öneriler · V34','New proposals · V34')],['village34',T('Köy eşleşmeleri','Village proposals')],...Object.entries(reasons34()).filter(([k])=>k!=='conflict').map(([k,label])=>['why34-'+k,label]),['cross32',T('2026 · Mahalle ve sokak önerileri','2026 · Area and street proposals')],['conflict32',T('2026 · Çelişen kayıtlar','2026 · Conflicting records')]];
 const line30=k=>{
  const conflict=cross30?.conflicts?.[k];
  if(conflict)return '<small>'+T('Çelişki · CSV #','Conflict · CSV #')+conflict.map(Number).join(' / #')+'</small>';
  const m=matched30(k);
  if(!m){
   const code=code34(lookup.get(k));
   return code?'<small>'+T('Bekliyor','Pending')+' · '+reasons34()[code]+(review30?.has(k)?T(' · Öncelikli',' · Priority'):'')+'</small>':''
  }
  const method={...methods34(),local32:T('mahalle ve ad','area and name'),street32:T('sokak ve ad','street and name'),name:T('ad','name'),address:T('adres','address'),'address+name':T('ad ve adres','name and address'),mall:T('AVM','Mall')};
  return '<small>'+T('2026 · Aday eşleşme','2026 · Proposed match')+' · CSV #'+m[0]+' · '+method[m[1]]+(cross30.villages?.[k]?T(' · Köy merkezine ',' · Village center ')+cross30.villages[k][1]+' m':'')+'</small>'
 };
 const queue99=new Map();
 let loaded99=false;
 function decision99(a,b){
  if(!Object.keys(decisions).length)return;
  const x=rows[number(a)]?.[0],y=rows[number(b)]?.[0];
  if(x&&y&&x!==y)return decisions[pairKey(x,y)]||decisions[pairKey(y,x)]
 }
 async function load99(){
  if(loaded99)return;
  const pairs=await get('pairs99');
  for(const pair of pairs){
   const [a,b]=pair;
   if(!lookup.has(a)||!lookup.has(b))continue;
   for(const k of [a,b]){
    if(!queue99.has(k))queue99.set(k,[]);
    queue99.get(k).push(pair)
   }
  }
  loaded99=true;
  if(panel().open&&find('#flag20')&&!find('[value="near99"]'))find('#flag20').add(new Option(title99(),'near99'))
 }
 const title99=()=>T('Yakın ve aynı adlı kayıtlar','Nearby matching names');
 let grouped=false,pairs,audit,province='',mode='',term='',offset=0,list=[],seq=0;
 const reasons=()=>({
  name:T('Aynı ad','Same name'),spelling:T('Yazım benzerliği','Similar spelling'),suffix:T('Ortak ad sonu','Shared suffix'),
  inside:T('Bina içinde','Inside outline'),'near-wall':T('Bina sınırına yakın','Near outline'),close:T('Yakın konum','Close points'),
  overlap:T('Örtüşen bina','Overlapping building'),outer:T('Aynı dış sınır','Shared outline'),wikidata:'Wikidata'
 });
 function place(j){
  const r=rows[j];
  return `<div class="loc20"><b>${label(r)}</b>${!r[1]&&name50(r)?'<small>'+T("Ad önerisi · Harita kartında kanıtları gör","Name suggestion · See map card for sources")+"</small>":""}<small>${sub(r)}${r[5]&4?T(' · Özel erişim',' · Private access'):''}</small><small>${pos(r)}</small>${r[7]?.length?'<small>'+T('Diğer adlar','Other names')+' · '+esc(r[7].join(' / '))+'</small>':''}
   ${Number.isFinite(axes[j])?'<small>'+T('Tahmini bina ekseni','Estimated building axis')+' · '+format(axes[j]/10000)+' · '+T('Saf yönü ayrıca incelenir','Prayer rows require separate evidence')+'</small>':''}
   <button data-op="map" data-id="${j}">${ic('map',16)}${T('Haritada aç','View on map')}</button>
   ${refs(r).map(k=>`<small>${sourceLine(k)}</small>`).join('')}</div>`
 }
 async function detail(j){
  const r=rows[j],request=++seq;
  panel().innerHTML=`<header><button data-op="back">${ic('back',16)}${T('Liste','List')}</button>${close20()}</header>
   <h2>${T('Konum kaydı','Location record')}</h2>${place(j)}${line30(r[0])}${line35(r[0],true)}<section id="parts23"></section>
   ${Checks21.evidence(r,ext)}<section id="evidence20">${T('Eşleşmeler yükleniyor…','Loading matches…')}</section>`;
  panel().scrollTop=0;
  Architecture23.load().then(()=>{if(request===seq&&find('#parts23'))find('#parts23').innerHTML=Architecture23.record(r[0])});
  try{
   const [links,log]=await Promise.all([r[5]&2?(pairs||get('review')):[],r[6]?(audit||get('audit')):null]);
   if(request!==seq)return;
   if(links.length)pairs=links;
   if(log)audit=log;
   const matches=log?log.merged.filter(a=>a[0]===r[0]):[];
   const linked=links.filter(([a,b])=>a===r[0]||b===r[0]);
   for(const pair of queue99.get(r[0])||[]){
    if(!linked.some(x=>x[0]===pair[0]&&x[1]===pair[1]))linked.push(pair)
   }
   find('#evidence20').innerHTML=(matches.length?`<h3>${T('Otomatik eşleştirme','Automatic matches')}</h3>`+matches.map(([,k,reason,d])=>`<p>${k} · ${reasons()[reason]} · ${fmt(d)} m</p>`).join(''):'')+
    (linked.length?`<h3>${T('Olası tekrarlar','Possible duplicates')}</h3><p>${T('Kararın bu cihazda saklanır. Kaynak verisi ve toplamlar korunur.','Decisions stay on this device. Source data and totals stay intact.')}</p>`+linked.map(([a,b,m])=>{
     const k=pairKey(a,b),other=lookup.get(a===r[0]?b:a);
     return `<article><strong>${fmt(m)} m</strong>${place(other)}<div class="vote20">${[['same',T('Aynı yer','Same site')],['different',T('Ayrı yerler','Distinct sites')],['',T('Kararsız','Unsure')]].map(([v,t])=>`<button data-op="vote" data-key="${k}" data-v="${v}" aria-pressed="${(decisions[k]||'')===v}">${t}</button>`).join('')}</div></article>`
    }).join(''):`<p>${T('İnceleme sırasında açık bir eşleşme adayı yok.','No pending pairs for this record.')}</p>`)
  }catch{if(request===seq)find('#evidence20').innerHTML=`<button data-op="info" data-id="${j}">${T('Yeniden dene','Retry')}</button>`}
 }
 function render(){
  const terms=normalize6(term).split(' ').filter(Boolean);
  list=[];
  for(let j=0;j<rows.length;j++){
   const r=rows[j];
   if(province&&districts[r[4]][0]!==province)continue;
   if(mode==='near99'?!queue99.has(r[0]):mode.startsWith('35-')?!matches35(r[0],mode):mode==='waiting34'?!code34(j):mode==='new34'?!matched30(r[0])?.[1]?.endsWith('34'):mode==='village34'?!cross30?.villages?.[r[0]]:mode.startsWith('why34-')?mode.slice(6)!==code34(j):mode==='conflict32'?!cross30?.conflicts?.[r[0]]:mode==='cross32'?!['local32','street32'].includes(matched30(r[0])?.[1]):mode==='reg30'?!matched30(r[0]):mode==='review30'?!review30?.has(r[0]):Checks21.isMode(mode)?!Checks21.matches(r[0],mode):mode==='merged'?!r[6]:mode==='label50'?!!r[1]||!name50(r):mode==='blank'?!!name50(r):mode&&!(r[5]&Number(mode)))continue;
   if(terms.every(x=>words[j].includes(x)||report35?.search.get(j)?.includes(x)||Checks21.suggested(r[0]).includes(x)||lookup.get(x)===j||room.test(x)&&!!(r[5]&8)))list.push(j)
  }
  if(grouped&&!mode){list=[...new Set(list.map(j=>lookup.get(Checks21.group(rows[j][0]))??j))]}
  if(offset>=list.length)offset=0;
  find('#number20').textContent=fmt(list.length)+' '+(mode==='35-pairs'||mode.startsWith('35-ml-')?T('çift','pairs'):T('konum','locations'));
  find('[data-op="csv"]').disabled=!list.length;
  const page=list.slice(offset,offset+25);
  find('#items20').innerHTML=page.map(j=>{
   const r=rows[j];
   return `<div class="item20"><button data-op="info" data-id="${j}"><span>${label(r)}<small>${sub(r)} · ${pos(r)}</small>${Checks21.line(r,mode)}${line30(r[0])}${line35(r[0])}</span><em class="${r[5]&2?'check20':''}">${r[5]&2?T('İncele','Review'):r[5]&1?T('Bina izi','Outline'):T('Nokta','Point')}</em></button><button data-op="map" data-id="${j}" aria-label="${T('Haritada aç','Open map')} · ${label(r)}">${ic('map',18)}</button></div>`
  }).join('')||`<p>${T('Bu filtreyle kayıt bulunamadı.','No matching records.')}</p>`;
  find('#pages20').innerHTML=`<button data-op="prev" ${offset?'':'disabled'}>← ${T('Önceki','Previous')}</button><span>${list.length?fmt(offset+1)+' – '+fmt(offset+page.length):'0'}</span><button data-op="next" ${offset+25<list.length?'':'disabled'}>${T('Sonraki','Next')} →</button>`
 }
 function dashboard(){
  seq++;
  const values=province?stats.areas[province]:Object.values(stats.areas).reduce((s,v)=>s.map((n,i)=>n+v[i]),[0,0,0,0,0]);
  const items=[T('Konum','Locations'),T('Bina izi','Outlines'),T('İncelenecek','To review'),T('Birleştirilen satır','Merged rows')];
  panel().innerHTML=`<header><span>Qible Atlas &nbsp; / &nbsp; ${T('81 il','81 provinces')}</span>${close20()}</header>
   <h2>${T('Türkiye envanteri','Türkiye inventory')}</h2>
   <select id="area20" aria-label="${T('İl','Province')}"><option value="">${T('Türkiye geneli','All of Türkiye')}</option>${areas.slice().sort((a,b)=>a.localeCompare(b,'tr')).map(a=>`<option ${a===province?'selected':''}>${esc(a)}</option>`).join('')}</select>
   <div class="counts20">${items.map((s,i)=>`<div><strong>${fmt(values[i])}</strong><small>${s}</small></div>`).join('')}</div>
   ${mode==='near99'?'<p>'+T('Aynı ilçede, adı eşleşen ve en fazla 75 m uzaklıktaki kayıtlar. Karşılaştırmak için kayda dokunun.','Matching names within 75 m in the same district. Tap a record to compare.')+'</p>':''}
   <div id="audit34">${audit34()}</div><div id="audit35" aria-live="polite">${cross30?summary35():''}</div>
   ${Checks21.summary(province,mode)}${Checks21.context(mode)}
   <div class="filter20"><input type="search" id="q20" maxlength="90" aria-label="${T('Envanterde ara','Search inventory')}" placeholder="${T('Cami, ilçe veya kayıt kodu','Name, district or ID')}" value="${esc(term)}">
   <select id="flag20" aria-label="${T('Filtre','Filter')}">${[['',T('Tüm konumlar','All locations')],...(loaded99?[['near99',title99()]]:[]),...(cross30?[['reg30',T('2026 · Eşleşme önerileri','2026 · Proposed links')],['review30',T('2026 · Liste dışı adaylar','2026 · Unresolved candidates')],...options32(),...options35()]:[]),...Object.entries(Checks21.title()),['2',T('Olası tekrarlar','Possible duplicates')],['merged',T('Eşleştirilmiş','Matched')],['8',T('Adında mescit','Named prayer room')],['1',T('Bina izi var','Has outline')],['label50',T('Bulunan adlar','Recovered names')],['blank',T('Adı eksik','Missing name')],['4',T('Özel erişim','Private access')]].map(([v,t])=>`<option value="${v}" ${v===mode?'selected':''}>${t}</option>`).join('')}</select></div>
   ${!mode?`<label class="group21"><input id="group21" type="checkbox" ${grouped?"checked":""}>${T("İkinci incelemede aynı ada çıkan çiftleri listede grupla","Group matching names in the list")}</label>`:""}<div class="line20"><b id="number20" aria-live="polite"></b><button data-op="csv">${ic('save8',15)} CSV</button></div>
   <details><summary>${T('Yöntem, kaynaklar ve inceleme kararları','Method, credits and decisions')}</summary>
   <p>${T("Liste gruplama, tek adaylı çiftlerde yazım farkı giderilince adı eşleşenleri ve aynı yer olarak işaretlediklerinizi birleştirir. Ayrı yerler seçimi önceliklidir. Gruplama listeye ve CSV dosyasına uygulanır. Üstteki toplamlar olası tekrarları içerir.","Grouping combines unique normalized pairs and reviewed matches in the list and CSV. Distinct votes take priority. Totals include possible duplicates.")}</p>
   <p>${T('Türkiye genelinde','Nationwide')} ${fmt(sum(stats.raw))} ${T('satırdan','rows,')} ${fmt(sum(stats.excluded))} ${T('satır ayrıldı. Ad, mesafe ve bina sınırlarıyla eşleştirme yapıldı.','excluded. Matching uses names, distances and building outlines.')} ${fmt(stats.pairs)} ${T('çift incelemede. Bina izi saf yönünü doğrulamaz.','pairs to review. Outlines cannot verify prayer rows.')}</p>
   <p>${T('Bekleyen kayıtlar her ilde birincil nedene göre sınıflandırılır. Köy önerileri için ilçe, köy adı ve adres aynı olmalı. 320 m içinde tek bina adayı aranır. Yakınında başka aday olan binalar ayrılır. Öneriler toplam sayıyı değiştirmez.','Pending records use a single primary reason. Village proposals require the district, village name and address to agree with an isolated footprint within 320 m. Proposals do not change totals.')}</p>
   <p>${T('Bina ekseni, kıbleye en yakın dikdörtgen kenarından tahmin edilir. Kare ve karmaşık planlarda yanıltıcı olabilir.','Estimates use the oriented bounding rectangle. Square or irregular buildings can be misleading.')}</p>
   <p>${ext(urls.w,licenses.w)} · ${stats.stamp.slice(0,10)} · ${ext(urls.e,licenses.e)} · ${ext(urls.k,licenses.k)} · ${ext(urls.g,licenses.g)} · ${ext('https://www.geoboundaries.org/','geoBoundaries TUR 2021 · OSM · ADM1 CC BY-SA 2.0 / ADM2 ODbL')} · ${ext('tr20/APACHE-2.0.txt','Apache 2.0')} · ${ext('tr20/audit.json',T('İşlem günlüğü','Audit log'))}</p>
   <button data-op="decisions">${T('Kararlarım','My decisions')} · ${Object.keys(decisions).length} · CSV</button></details>
   <section id="items20"></section><footer id="pages20"></footer>`;
  render()
 }
async function open(j=null){
  if(dlg.open)dlg.close();
  hideMenus();
  const node=panel(),request=++seq;
  node.innerHTML=`<header>${T('Konumlar yükleniyor…','Loading locations…')}${close20()}</header>`;
  if(!node.open)node.showModal();
  node.scrollTop=0;
  if(!search28&&!(await start())){
   if(request===seq)node.innerHTML=`<header><button data-op="retry">${T('Veri yüklenemedi. Yeniden dene','Could not load data. Retry')}</button>${close20()}</header>`;
   return
  }
  if(request!==seq||!node.open)return;
  load99().catch(()=>{});
  if(!cross30&&typeof counts19!=='undefined')fetch('matches30.json',{cache:'no-cache',signal:AbortSignal.timeout(12000)}).then(r=>r.json()).then(doc=>{
   if(doc.sha256!==counts19.info.sha256||!doc.links||!Array.isArray(doc.review)||doc.codes?.length!==rows.length||Object.keys(doc.links).length!==counts19.countries[0][1].linked)throw Error('snapshot');
   cross30=doc;review30=new Set(doc.review);
   if(node.open&&find('#flag20')&&!find('[value="reg30"]')){
    find('#audit34').innerHTML=audit34();find('#audit35').innerHTML=summary35();
    const f=find('#flag20');
    f.add(new Option(T('2026 · Eşleşme önerileri','2026 · Proposed links'),'reg30'));
    f.add(new Option(T('2026 · Liste dışı adaylar','2026 · Unresolved candidates'),'review30'));
    for(const [key,title] of options32())f.add(new Option(title,key));
    render()
   }else if(node.open&&find('#parts23')&&request+1===seq&&j!=null)find('#parts23').insertAdjacentHTML('beforebegin',line30(rows[j][0]))
  }).catch(()=>{if(node.open&&find('#audit34'))find('#audit34').innerHTML='<button data-op="retry">'+T('Eşleşmeleri yeniden yükle','Retry proposed matches')+'</button>'});
  if(j!=null){province=districts[rows[j][4]][0];mode=term='';offset=0;detail(j)}else dashboard()
 }
 document.addEventListener('click',e=>{
  const btn=e.target.closest('[data-op], [data-a^="tr20:"]');
  if(!btn)return;
  if(btn.dataset.a){const action=btn.dataset.a.split(':')[1];return open(action==='open'?null:+action)}
  if(!panel().contains(btn))return;
  const {op,id,key,v}=btn.dataset;
  if(op==='close')panel().close();
  if(op==='load35')return load35();
  if(op==='filter21'){mode=mode===v?'':v;offset=0;term='';dashboard()}
  if(op==='retry21'){Checks21.load({r:rows,d:districts},lookup,decisions).then(()=>{if(panel().open&&find('#flag20'))dashboard()})}
  if(op==='retry')open();
  if(op==='back'){dashboard();panel().scrollTop=0}
  if(op==='map'){panel().close();if(orbitUI.active)orbitUI.flip(false);pick(+id)}
  if(op==='info')detail(+id);
  if(op==='vote'){
   if(v)decisions[key]=v;else delete decisions[key];
   write('pairReview20',decisions);
   for(const b of btn.parentNode.children)b.setAttribute('aria-pressed',String(b===btn))
  }
  if(op==='prev'||op==='next'){offset+=op==='prev'?-25:25;render();find('.filter20').scrollIntoView({block:'start'})}
  if(op==='decisions')csv8('qible-review',[['a','b','decision'],...Object.entries(decisions).map(([k,v])=>[...k.split('_'),v])]);
  if(op==='csv')csv8('qible-tr',[['id','name','province','district','lat','lon','outline','estimated_building_axis_deg','review','private','sources','attribution','evidence_score_5','mufti_source','suggested_name','suggestion_m','review_method','candidate_outline_m2','interior_images','grouped_ids','proposal_row_2026','proposal_method_2026','conflicting_rows_2026','pending_reason','village_osm_node','village_distance_m','review_35','peer_id','point_distance_m','footprint_gap_m','suggested_register_row','candidate_or_peer_name','osm_place','osm_place_m','geonames_id','geonames_m','outline_review','iou','ms_gap_m','ms_tile','ms_line_zero_based','ms_confidence','display_name','name_basis'],...list.map(j=>{
   const r=rows[j];return [r[0],r[1],...districts[r[4]],r[2]/1e6,r[3]/1e6,!!(r[5]&1),Number.isFinite(axes[j])?axes[j]/10000:null,!!(r[5]&2),!!(r[5]&4),refs(r).join('|'),credit(r),...Checks21.exportFields(r),grouped&&!mode?Checks21.joined(r[0]):'',...(matched30(r[0])||['','']),(cross30?.conflicts?.[r[0]]||[]).join('|'),code34(j),...(cross30?.villages?.[r[0]]||['','']),...fields35(r[0]),...fields36(r[0]),name50(r),r[1]?'original':(typeof Names50!=='undefined'&&Names50.lookup(r[0])?.[1])||'']
  })])
 });
 document.addEventListener('input',e=>{
  if(e.target.id==='q20'){term=e.target.value;offset=0;render()}
 });
 document.addEventListener('change',e=>{
  if(e.target.id==='area20'){province=e.target.value;offset=0;dashboard()}
  if(e.target.id==='group21'){grouped=e.target.checked;offset=0;render()}
  if(e.target.id==='flag20'){mode=e.target.value;offset=0;dashboard()}
 });
 panel().addEventListener('close',()=>{
  seq++;
  if(location.hash.endsWith('-turkiye'))history.replaceState({},'',location.pathname+location.search+location.hash.replace(/-turkiye$/,''))
 });
 function region70(p){
  const r=rows[number(p)];
  if(!r||r[5]&4||Math.hypot((p.lat-r[2]/1e6)*111200,(p.lng-r[3]/1e6)*84000)>45)return;
  return {area:districts[r[4]],name:name50(r),key:r[0],aliases:r[7]||[]}
 }
 return {suggestion103,known102,decision99,region70,has37:id=>full29||!!loader29?.has(id),region29,stage29,failed:()=>failed29,pending:()=>indexing28,start,install,measured,bind,number,search,near,visible,frame,preview,attach,pick,open,badge,provenance,room}
})();
