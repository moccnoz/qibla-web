// V54: private scan log + reviewed public metadata. No writes, no axis updates.
const Photos54=(()=>{
 const say=(...v)=>v[['tr','en','de','fr','zh-Hans','zh-Hant'].indexOf(Locale52.current)]||v[1];
 const title=()=>say('İstanbul fotoğrafları','Istanbul photos','Fotos aus Istanbul','Photos d’Istanbul','伊斯坦布尔照片','伊斯坦堡相片');
 const key=k=>k.replace(/^(\w)\w*:/,'$1');
 const inside=()=>say('İç mekan','Interior','Innenraum','Intérieur','内部','內部');
 const outside=()=>say('Dış cephe','Exterior','Fassade','Façade','外观','外觀');
 const partial=()=>say('Eksik yanıt','Partial scan','Unvollständig','Incomplet','部分缺失','部分缺漏');
 const empty=()=>say('Aday bulunamadı','No candidate','Kein Treffer','Aucun résultat','暂无候选','暫無候選');
 function combine(primary,seed){
  const sites=new Map(),seen=new Set();
  for(const batch of [primary,seed])for(const r of batch.data){
   if(!/^(way|node|relation):[1-9]\d+$/.test(r.key)||typeof r.name!=='string'||typeof r.city!=='string')continue;
   let m=sites.get(r.key);
   if(!m){m={...r,interior:[],exterior:[]};sites.set(r.key,m)}
   for(const kind of ['interior','exterior'])for(const o of r[kind]||[]){
    if(!o||seen.has(o.hash)||o.key!==r.key||o.kind!==kind||!Discovery12.safe(o))continue;
    seen.add(o.hash);m[kind].push(o)
   }
  }
  return [...sites.values()]
 }
 let loading;
 function snapshot(){
  return loading??=fetch('istanbul54.json',{signal:AbortSignal.timeout(6500)}).then(async r=>{
   if(!r.ok)throw Error('batch');
   const j=await r.json();if(j.version!==54||j.data.length!==32||!Array.isArray(j.local))throw Error('version');
   return j
  }).catch(e=>{loading=null;throw e})
 }
 const known=new Set();
 function remember(data){
  for(const m of data)if(/^(İ|I)stanbul$/.test(m.city)&&(m.interior.length||m.exterior.length))known.add(key(m.key))
 }
 function badge(p){
  const id=p.type?.[0]+p.id,extra=Media55.entry(p);
  if(!['way','node','relation'].includes(p.type)||!PhotoKeys54[id]&&!known.has(id)&&!extra?.interior.length&&!extra?.exterior.length)return '';
  return el('v33:photos54:'+id,ic('gallery',17)+say('Fotoğraf adaylarını incele','Review photos','Fotos prüfen','Examiner les photos','查看候选照片','查看候選相片'),'act33')
 }
 function photo(o,cache,idx){
  const item=Media55.lookup(o);
  const hint=[say('Belirgin iz yok','No clear cues','Keine Hinweise','Aucun indice','无明显线索','無明顯線索'),say('Olası saf','Possible row','Mögliche Reihe','Rang possible','可能的礼拜排线','可能的禮拜排線'),say('Olası mihrap','Possible mihrab','Möglicher Mihrab','Mihrab possible','可能的壁龛','可能的壁龕'),say('Olası saf ve mihrap','Possible row and mihrab','Reihe und Mihrab möglich','Rang et mihrab possibles','可能有排线与壁龛','可能有排線與壁龕')];
  const action=item?.kind==='interior'&&item.pixels?'<small>'+esc(hint[item.pixels])+'</small>':'';
  const a=(u,s)=>'<a href="'+esc(u)+'" target="_blank" rel="noopener noreferrer">'+s+'</a>';
  return '<figure>'+a(o.url,esc(o.title)+' ↗')+
   '<figcaption>'+a(o.url,esc(o.by)+' ↗')+' · '+(o.link?a(o.link,esc(o.license)):esc(o.license))+(o.date?' · '+esc(o.date.slice(0,4)):'')+'</figcaption>'+action+'</figure>'
 }
 async function show(panel,id=''){
  const host=panel(title(),'<section class="photos54" aria-busy="true"><p role="status">'+T('Görseller alınıyor…','Loading images…')+'</p></section>');
  const body=host.querySelector('.photos54');
  let seed,db;
  try{
   [seed,db]=await Promise.all([snapshot(),readPhotos54()]);
  }catch{
   if(!host.isConnected)return;
   body.removeAttribute('aria-busy');
   body.innerHTML='<button class="act33">'+T('Yeniden dene','Retry')+'</button>';
   body.firstElementChild.onclick=()=>show(panel,id);return
  }
  if(!host.isConnected||!dlg.open)return;
  const cache=new Set(seed.local);
  const data=combine(db,{data:seed.data.concat(Media55.quick)}).filter(m=>/^(İ|I)stanbul$/.test(m.city));
  remember(data);
  const groups=[()=>true,m=>m.interior.length,m=>m.exterior.length,m=>m.interior.length&&m.exterior.length,m=>m.failed,m=>!m.failed&&!m.quick55&&!m.interior.length&&!m.exterior.length,m=>!!Media55.entry({type:m.key.split(':')[0],id:m.key.split(':')[1]})?.exterior.length,m=>m.quick55&&!m.failed&&!m.interior.length&&!m.exterior.length];
  const count=i=>data.filter(groups[i]).length;
  const labels=[say('Tümü','All','Alle','Tout','全部','全部'),inside(),outside(),say('İkisi de','Both','Beides','Les deux','两者','兩者'),partial(),empty(),say('Kapak','Cover','Titelbild','Couverture','封面','封面'),say('Ek tarama','Follow-up','Nachsuche','À approfondir','待深查','待深入查找')];
  const ph=say('Cami adıyla ara','Find a mosque','Moschee suchen','Rechercher une mosquée','搜索清真寺','搜尋清真寺');
  const total=data.reduce((a,r)=>a+r.interior.length+r.exterior.length,0);
  const note=say('Saf ve mihrap izleri model önerisidir. Yön doğrulaması bekliyor.','Row and mihrab cues are suggestions. Direction needs verification.','Reihen und Mihrab sind Vorschläge. Richtung ungeprüft.','Rangs et mihrab proposés. Orientation à vérifier.','礼拜排线和壁龛为模型提示，方向待验证。','禮拜排線及壁龕為模型提示，方向待核實。');
  body.innerHTML='<div class="counts28">'+[0,1,2].map(i=>'<div><strong>'+count(i)+'</strong>'+(i?labels[i]:say('Taranan','Scanned','Geprüft','Analysés','已扫描','已掃描'))+'</div>').join('')+'</div>'+
   '<p>'+total+' · Wikimedia Commons · '+esc([db.date,seed.date].filter(Boolean).sort().at(-1))+(db.offline?' · '+T('Kayıtlı kopya','Snapshot'):'')+'<br>'+note+'</p>'+
   '<input type="search" maxlength="100" placeholder="'+ph+'" aria-label="'+ph+'"><div class="tags54">'+labels.map((s,i)=>'<button data-filter54="'+i+'">'+s+' · '+count(i)+'</button>').join('')+'</div><p role="status"></p><div class="images54"></div>';
  body.removeAttribute('aria-busy');
  const input=body.querySelector('input'),list=body.querySelector('.images54'),status=body.querySelector('[role=status]');
  const buttons=body.querySelectorAll('[data-filter54]');
  const rich=m=>Number(!!m.interior.length)*2+Number(!!m.exterior.length);
  const order=data.sort((a,b)=>rich(b)-rich(a)||a.name.localeCompare(b.name,'tr'));
  let mode=0,limit=12;
  const selected=data.find(m=>key(m.key)===id);
  if(selected)input.value=selected.name;
  const display=m=>Locale52.label({type:m.key.split(':')[0],id:m.key.split(':')[1],n:m.name});
  function card(m,open){
   const idx=places.findIndex(p=>dbKey(p)===m.key);
   const gallery=(k,l)=>m[k].length?'<h3>'+l+' · '+m[k].length+'</h3><div class="grid54">'+m[k].map(o=>photo(o,cache,idx)).join('')+'</div>':'';
   const stats=(m.interior.length?inside()+' '+m.interior.length+'  ':'')+(m.exterior.length?outside()+' '+m.exterior.length:'');
   return '<details '+(open?'open':'')+'><summary><b>'+esc(display(m))+'</b><small>'+[stats,m.failed?partial():stats?'':m.quick55?labels[7]:empty()].filter(Boolean).join(' · ')+'</small></summary>'+
    gallery('interior',inside())+gallery('exterior',outside())+
    (idx>=0?'<button class="act33" data-pick54="'+idx+'">'+ic('map',16)+say('Haritada aç','Open on map','Karte öffnen','Voir sur la carte','在地图中打开','在地圖上開啟')+'</button>':'')+'</details>'
  }
  function draw(keep=false){
   const q=Places18.fold(input.value),terms=q.split(' ').filter(Boolean);
   const matches=order.filter(m=>groups[mode](m)&&(!id||key(m.key)===id)&&terms.every(t=>Places18.fold(m.name+' '+display(m)).includes(t)));
   status.textContent=(matches.length?matches.length+' / '+data.length:T('Eşleşme yok','No matches'));
   buttons.forEach((b,i)=>b.setAttribute('aria-pressed',String(i===mode)));
   const open=keep?Array.from(list.querySelectorAll('details'),d=>d.open):[];
   list.innerHTML=matches.slice(0,limit).map((m,i)=>card(m,open[i]??(i===0))).join('')+(limit<matches.length?'<button class="act33" data-more54>'+T('Devamını göster','Show more')+'</button>':'')
  }
  input.oninput=()=>{id='';limit=12;draw()};
  body.onclick=e=>{
   const b=e.target.closest('button');if(!b)return;
   if(b.hasAttribute('data-filter54')){if(id)input.value='';id='';mode=+b.dataset.filter54;limit=12;draw()}
   if(b.hasAttribute('data-more54')){const i=limit;limit+=12;draw(true);list.children[i]?.querySelector('summary')?.focus({preventScroll:true})}
   if(b.hasAttribute('data-lab55')){
    const i=+b.dataset.lab55,hash=b.dataset.photo55,p=places[i];
    if(!p||p.aux||!Media55.entry(p)?.interior.some(o=>o.hash===hash))return;
    if(orbitUI.active)orbitUI.flip(false);
    moveTo(i);startLab(p,0,hash);return
   }
   if(b.hasAttribute('data-pick54')){if(orbitUI.active)orbitUI.flip(false);moveTo(+b.dataset.pick54)}
  };
  body.addEventListener('error',e=>{if(e.target.tagName==='IMG')e.target.replaceWith(document.createTextNode(T('Kaynağı aç','Open source')+' ↗'))},true);
  draw()
 }
 return {combine,snapshot,remember,badge,title,show}
})();
