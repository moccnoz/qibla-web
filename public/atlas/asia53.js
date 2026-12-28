// Keep the 2,222 original records in a lazy directory. Localized labels never replace a source name.
const Asia53=(()=>{
 const say=(...v)=>v[['tr','en','de','fr','zh-Hans','zh-Hant'].indexOf(Locale52.current)]||v[1];
 const title=()=>say('Hong Kong ve Çin','Hong Kong & China','Hongkong und China','Hong Kong et Chine','香港与中国内地','香港與中國內地');
 const rooms=()=>say('İbadet alanları','Prayer spaces','Gebetsräume','Espaces de prière','祈祷空间','祈禱空間');
 const review=()=>say('Adaylar','Candidates','Vorschläge','À vérifier','待核实','待核實');
 const airport='https://www.hongkongairport.com/en/passenger-guide/airport-facilities-services/prayer-rooms';
 const sites=[
  ['HKG · Hong Kong International Airport','香港国际机场','香港國際機場','havalimanı havaalanı flughafen aeroport hkia terminal',airport],
  ['HKCEC · Hong Kong Convention and Exhibition Centre','香港会议展览中心','香港會議展覽中心','expo fuar kongre','https://www.hkcec.com/zh/muslim-friendly'],
  ['Ocean Park','香港海洋公园','香港海洋公園','thrill mountain the flash summit','https://www.oceanpark.com.hk/en/faq'],
  ['Ngong Ping 360','昂坪市集','昂坪市集','village','https://www.np360.com.hk/media/q25l5jqh/press-release-ngong-ping-360-winter-travel-experience.pdf#page=6']
 ];
 const leads=[
  ['Changying Mosque','常营清真寺','常營清真寺','6433517677','Q18653098','5.9','https://chyrd.bjchy.gov.cn/gongzuoshi/changying/hdjychangying/8a24f0b495eceed30195eeed3e970006.html'],
  ['Zhengyuan Mosque','正源清真寺','正源清真寺','13086220701','Q19852915','23.5','https://www.bjtzb.gov.cn/wwwroot/sdtyzx/publish/article/55/12431.shtml']
 ];
 function labels(k,lang){
  const v=Names53[k];if(!v)return '';
  const [s,t,en,estimated]=v;
  if(lang==='zh-Hant')return t||s;
  if(lang==='zh-Hans')return s;
  if(lang==='en'&&en)return (estimated?'≈ ':'')+en;
  return ''
 }
 const norm=s=>Places18.fold(s).replace(/\s+/g,'');
 const keys=Object.keys(Names53);
 const words=s=>Places18.fold(s).split(' ').filter(x=>!Places18.words.test(x)).join('');
 const byRegion={HK:/^(hk|hongkong|hongkongda|香港|香港清真寺)$/,CN:/^(cn|china|cin|chine|中国|中國|中国内地|中國內地)$/};
 const roomQuery=/^(hkg|hkia|hongkongairport|hongkonghavalimani|hongkonginternationalairport|香港機場|香港机场|香港國際機場|香港国际机场|hongkongmescitleri|hongkongprayerrooms|香港祈禱室|香港祈祷室)$/;
 let index;
 function find(q){
  const text=q.slice(0,120),s=words(text);
  if(!s)return [];
  if(byRegion.HK.test(s)||byRegion.CN.test(s))return keys.filter(k=>Names53[k][6]===(byRegion.HK.test(s)?'HK':'CN'));
  if(s.length<2||(!/\p{Script=Han}/u.test(s)&&s.length<3)||/^\d+$/.test(s))return [];
  index??=keys.map(k=>[k,[0,1,2,4,5].map(i=>norm(Names53[k][i])).filter(Boolean)]);
  const hit=[];
  for(const [k,items] of index){
   const score=items.includes(s)?3:items.some(x=>x.startsWith(s))?2:items.some(x=>x.includes(s))?1:0;
   if(score)hit.push([k,score])
  }
  return hit.sort((a,b)=>b[1]-a[1]).map(([k])=>k)
 }
 const facilityMatch=(v,q)=>!q||roomQuery.test(norm(q))||v.slice(0,4).some(x=>norm(x).includes(norm(q)));
 const leadMatch=(v,q)=>!q||v.slice(0,3).some(x=>norm(x).includes(words(q)));
 function suggestion(q){
  const s=words(q);
  if(!s||(!/\p{Script=Han}/u.test(s)&&s.length<4&&!/^(hk|cn|hkg)$/.test(s))||s.length<2||/^\d+$/.test(s))return '';
  const row=(tab,a,b)=>el('v33:asia53:'+tab,'<i>'+ic('world',18)+'</i><span>'+esc(a)+'<small>'+esc(b)+' ↗</small></span>','searchrow');
  if(leads.some(v=>v.slice(0,3).some(x=>words(x)===s)))return row('review','Beijing · '+review(),title());
  if(!byRegion.HK.test(s)&&(roomQuery.test(norm(q))||sites.some(v=>facilityMatch(v,q))))return row('rooms','Hong Kong · '+rooms(),'HKG · HKCEC · Ocean Park · Ngong Ping');
  const hits=find(q);
  const hk=byRegion.HK.test(s),cn=byRegion.CN.test(s);
  if(!hits.length)return leads.some(v=>leadMatch(v,q))?row('review','Beijing · '+review(),title()):'';
  const k=hits[0],v=Names53[k];
  if(!hk&&!cn&&hits.length>16&&!/\p{Script=Han}/u.test(s))return '';
  return row(hk?'HK':cn?'CN':'search',hk?'Hong Kong · 香港':cn?'China · 中国':labels(k,Locale52.current)||labels(k,'en')||v[0]||title(),hk?rooms()+' · 7 '+T('kayıt','records'):cn?title():title()+' · '+hits.length)
 }
 const link=(url,text)=>'<a href="'+esc(url)+'" rel="noopener noreferrer" target="_blank">'+esc(text)+' ↗</a>';
 function facility(v){
  const i=sites.indexOf(v),gate=say('Kapı','Gate','Gate','Porte','登机口','登機閘口'),arr=say('Geliş','Arrivals','Ankunft','Arrivées','到达','抵港'),dep=say('Gidiş','Departures','Abflug','Départs','出发','離港');
  const notes=[
   say('Ortak kullanım. Kıble işareti var. Bazı odalarda ayak yıkama yeri bulunur.','Shared spaces with Qibla signs. Some rooms have foot basins.','Gemeinschaftsräume mit Qibla-Markierung, teils mit Fußwaschbecken.','Espaces partagés avec indication de la qibla. Certains ont un lave-pieds.','共用空间，标有礼拜方向，部分设洗脚池。','共用空間，標有朝拜方向，部分設洗腳盆。'),
   say('2. kat · Kadın ve erkekler için ayrı alanlar, seccade ve kıble işareti.','Level 2 · Separate spaces for women and men, prayer mats and Qibla signs.','Ebene 2 · Getrennte Räume, Gebetsteppiche und Qibla-Markierung.','Niveau 2 · Espaces séparés, tapis et indication de la qibla.','二楼 · 男女分设，提供礼拜毯及方向标记。','二樓 · 男女分設，提供禮拜氈及方向標記。'),
   say('The Summit · Thrill Mountain, The Flash yanında.','The Summit · Thrill Mountain, beside The Flash.','The Summit · Thrill Mountain, neben The Flash.','The Summit · Thrill Mountain, près de The Flash.','高峰乐园 · 动感天地，The Flash 旁。','高峰樂園 · 動感天地，The Flash 旁。'),
   say('Ngong Ping Village · Seccade ve abdest imkanı. Oda için danışmaya başvur.','Ngong Ping Village · Prayer mats and ablution facilities. Ask for the room.','Ngong Ping Village · Gebetsteppiche und Waschgelegenheit. Lage vor Ort erfragen.','Ngong Ping Village · Tapis et espace pour les ablutions. Demander sur place.','昂坪市集 · 提供礼拜毯及净礼设施。请现场查询。','昂坪市集 · 提供禮拜氈及淨禮設施。請向職員查詢。')
  ];
  const lines=['T1 · L5 · '+arr+' · 35','T1 · L5 · '+dep+' · '+gate+' 13–21 · Satellite','T1 · L6 · '+dep+' · '+gate+' 42','T1 · L6 · '+dep+' · '+gate+' 211 · Midfield','T1 · L7 · Check-in A','T2 · L7 · Check-in V'];
  return '<section><b>'+v[0]+'</b><small>'+v[Locale52.current==='zh-Hans'?1:2]+'</small><p>'+notes[i]+'</p>'+(!i?lines.map(l=>'<div class="gate53">'+l+'</div>').join(''):'')+link(v[4],say('Tesis bilgisi','Venue details','Informationen','Détails','场地信息','場地資訊'))+'</section>'
 }
 function proposed(v){
  return '<section><b>'+v[0]+'</b><small>北京 · '+v[1]+' · '+v[2]+'</small><p>OSM ↔ Wikidata · '+v[5]+' m</p>'+
   [link('https://www.openstreetmap.org/node/'+v[3],'OSM'),link('https://www.wikidata.org/wiki/'+v[4],'Wikidata'),link(v[6],say('Yerel kaynak','Local source','Lokale Quelle','Source locale','当地资料','當地資料'))].join(' ')+'</section>'
 }
 let catalog;
 function load(){
  return catalog??=fetch('asia53.json',{signal:AbortSignal.timeout(8500)}).then(async res=>{
   if(!res.ok)throw Error('directory');
   const rows=await res.json();
   if(rows.length!==2222||new Set(rows.map(r=>r[0])).size!==rows.length||rows.some(r=>!['CN','HK'].includes(r[3])||!!r[4]!==!!Names53[r[0]]))throw Error('index');
   return new Map(rows.map(r=>[r[0],r]))
  }).catch(e=>{catalog=null;throw e})
 }
 function show(panel,mode='HK',q=''){
  const modes={HK:'香港 · HK',CN:'中国 · CN',rooms:rooms(),review:review()};
  const ph=say('Cami, şehir veya isim ara','Search by name or city','Name oder Ort suchen','Nom ou ville','搜索名称或城市','搜尋名稱或城市');
  const host=panel(title(),'<div class="asia53"><nav>'+Object.entries(modes).map(([k,v])=>'<button data-tab53="'+k+'">'+v+'</button>').join('')+'</nav>'+
   '<input type="search" aria-label="'+ph+'" placeholder="'+ph+'" maxlength="120" autocomplete="off"><div class="state53" role="status"></div><div class="items53"></div></div>');
  let limit=20,db,error=false;
  const input=host.querySelector('input'),list=host.querySelector('.items53'),status=host.querySelector('.state53');
  input.value=mode==='search'?q:'';
  const buttons=host.querySelectorAll('[data-tab53]');
  const outside=say('Cami toplamına dahil edilmez.','Excluded from mosque totals.','Nicht in der Moscheezahl enthalten.','Hors du total des mosquées.','未计入清真寺总数。','未計入清真寺總數。');
  const unnamed=say('Adı eksik','Missing name','Ohne Namen','Sans nom','未命名','未命名');
  const generic=say('Genel ad','Generic name','Allgemeiner Name','Nom générique','通称','通稱');
  function item(k){
   const [code,y,x,cc,n,d,flags]=db.get(k),v=Names53[k];
   const l=labels(k,Locale52.current)||labels(k,'en')||n||unnamed;
   const extra=[v?.[7]?generic:'',n!==l?n:'',v?.[2]&&!l.includes(v[2])&&!n.includes(v[2])?(v[3]?'≈ ':'')+v[2]:'',d?((flags&2?'≈ ':'')+d):'',cc,(!n||v?.[7])?(y/1e6).toFixed(5)+', '+(x/1e6).toFixed(5):''].filter(Boolean);
   return '<button class="place53" data-code53="'+code+'"><span><b>'+esc(l)+'</b><small>'+esc(extra.join(' · '))+'</small></span>'+ic('next',16)+'</button>'
  }
  function draw(){
   for(const b of buttons)b.setAttribute('aria-pressed',b.dataset.tab53===mode?'true':'false');
   const s=input.value.trim();
   const empty=say('Sonuç yok','No matches','Keine Treffer','Aucun résultat','没有结果','沒有結果');
   if(mode==='rooms'||mode==='review'){
    const isRoom=mode==='rooms';
    input.hidden=true;
    status.textContent=outside+' '+(isRoom?say('Giriş koşullarını tesisten kontrol et.','Check access with the venue.','Zugang vor Ort prüfen.','Vérifier les conditions d’accès.','请向场地确认准入条件。','請向場地確認入場條件。'):say('İki konum verisi arasındaki fark gösterilir.','Distances compare the two sources.','Abstand zwischen den Quellen.','Écart entre les deux positions.','显示两来源的坐标间距。','顯示兩個來源的座標距離。'));
    list.innerHTML=isRoom?sites.map(facility).join(''):leads.map(proposed).join('');
    return
   }
   input.hidden=false;
   if(!db){
    status.textContent=error?'':say('Yükleniyor…','Loading…','Laden…','Chargement…','加载中…','載入中…');
    list.innerHTML=error?'<button class="act33" data-retry53>'+T('Tekrar dene','Retry')+'</button>':'';
    return
   }
   const codes=s?find(s):Array.from(db.keys()).sort((a,b)=>Number(!!Names53[b])-Number(!!Names53[a]));
   const all=codes.filter(k=>mode==='search'||db.get(k)[3]===mode);
   if(s&&norm(s).length>=2){
    const seen=new Set(all);
    for(const [k,r] of db)if(!seen.has(k)&&(mode==='search'||r[3]===mode)&&norm(r[5]).includes(norm(s)))all.push(k)
   }
   const count=all.filter(k=>!Names53[k]).length;
   const g=all.filter(k=>Names53[k]?.[7]).length;
   status.textContent=all.length?[all.length+' '+say('kayıt','records','Einträge','fiches','条记录','筆記錄'),count?unnamed+' '+count:'',g?generic+' '+g:'',all.some(k=>Names53[k]?.[3])?'≈ Pinyin':''].filter(Boolean).join(' · '):empty;
   list.innerHTML=all.slice(0,limit).map(item).join('')+(all.length>limit?'<button data-more53 class="act33">'+say('Daha fazla','More','Mehr','Plus','更多','更多')+'</button>':'')+'<small>© OpenStreetMap · Wikidata</small>'
  }
  function start(){
   error=false;draw();
   load().then(rows=>{db=rows;if(host.isConnected)draw()}).catch(()=>{error=true;if(host.isConnected)draw()})
  }
  host.addEventListener('click',e=>{
   const b=e.target.closest('button');if(!b)return;
   if(b.dataset.tab53){mode=b.dataset.tab53;input.value='';limit=20;draw();dlg.scrollTop=0}
   if(b.hasAttribute('data-retry53'))start();
   if(b.hasAttribute('data-more53')){const first=limit;limit+=20;draw();list.children[first]?.focus({preventScroll:true})}
   if(b.dataset.code53){
    try{
     const i=Geo30.add45(Globe45.unpack(db.get(b.dataset.code53)));
     if(i<0)throw Error('place');
     if(orbitUI.active)orbitUI.flip(false);
     moveTo(i)
    }catch{status.textContent=T('Konum yüklenemedi.','Could not load place.')}
   }
  });
  input.oninput=()=>{limit=20;draw()};
  input.onkeydown=e=>{if(e.key==='Enter'&&!e.isComposing)list.querySelector('button[data-code53]')?.click()};
  start()
 }
 return {title,suggestion,find,show,labels,load}
})();
