// Display labels only. Keep identity, source tags, geometry and photo matches independent.
const Names50=(()=>{
 const kinds={n:'node',w:'way',r:'relation',e:'eren'};
 const key=p=>p?.type&&kinds[p.type[0]]===p.type?p.type[0]+p.id:'';
 const extra=typeof Labels51==='undefined'?{}:Labels51;
 const local=typeof Labels52==='undefined'?{}:Labels52;
 // Direct tags validated against the original way and its full geometry.
 const verified79=[['w1564754180','Molla Gürani Cami','tag','TR',41.027777,29.118307,[73872,'İstanbul','Ümraniye'],['OSM v3 · 2026-12-29',2.8],null]];
 const suggested80=[["r7399608","Florya Camii","directory","TR",40.970138,28.803171,[69883,"İstanbul","Bakırköy"],["e2154595","/istanbul/bakirkoy/florya-cami",8,8],null],["w315612673","Hazreti Halit Cami","directory","TR",40.997683,28.677168,[70521,"İstanbul","Beylikdüzü"],["e3004616","/istanbul/beylikduzu/hz-halit-cami",7,26],null],["w317476214","Karaağaç Mahallesi Camii","directory","TR",41.108219,28.590169,[70802,"İstanbul","Büyükçekmece"],["e1454127","/istanbul/buyukcekmece/karaagac-mahallesi-cami",16,16],null],["w561174208","Nuray Artam Camii","directory","TR",41.16826,28.989369,[73000,"İstanbul","Sarıyer"],["w1524030492","/istanbul/sariyer/bahcekoy-nuray-artam-cami",14,13],null],["w316801508","Bahşayiş Camii","directory","TR",41.111404,28.542335,[73688,"İstanbul","Çatalca"],["e2349644","/istanbul/catalca/bahsayis-cami",17,17],null],["w527756709","Kalfaköy Cami","directory","TR",41.288989,28.439593,[73691,"İstanbul","Çatalca"],["e4027303","/istanbul/catalca/kalfakoy-mahallesi-cami",18,18],null]];
 const suggested82=[["w697661084","Hacı Salih Sultan Cami","directory","TR",41.224577,28.682035,[69466,"İstanbul","Arnavutköy"],["e2041455","/istanbul/arnavutkoy/haci-salih-sultan-cami",16,16],null],["e1992047","Ali Rıza Efendi Cami","directory","TR",41.026645,28.59177,[70825,"İstanbul","Büyükçekmece"],["w391661573","/istanbul/buyukcekmece/ali-riza-efendi-cami",4,14],null],["w498837579","Ulubatlı Hasan Cami","directory","TR",41.086612,28.936932,[71170,"İstanbul","Eyüpsultan"],["e2645921","/istanbul/eyupsultan/ulubatli-hasan-cami",10,27],null],["w1184927712","Yerebatan Üskübi İbrahim Ağa Camii","directory","TR",41.00922,28.977412,[71331,"İstanbul","Fatih"],["w307332872","/istanbul/fatih/yerebatan-cami-uskubi-ibrahim-aga-cami",21,15],null],["e556741","Uzun Yusuf Camii","directory","TR",41.010637,28.928164,[71411,"İstanbul","Fatih"],["w1320388064","/istanbul/fatih/uzun-yusuf-cami",18,16],null],["w1252025643","Siteler Fatih Camii","directory","TR",41.084134,28.875203,[73414,"İstanbul","Sultangazi"],["w1252023750","/istanbul/sultangazi/siteler-fatih-cami",12,12],null],["e799930","Huzur Cami","directory","TR",41.028771,29.184148,[73793,"İstanbul","Çekmeköy"],["w499614467","/istanbul/cekmekoy/huzur-cami",9,14],null],["w305839895","Medine Cami","directory","TR",41.024642,29.093637,[73873,"İstanbul","Ümraniye"],["w1486245272","/istanbul/umraniye/medine-cami",4,4],null],["w307003274","Halilurrahman Camii","directory","TR",41.017832,29.109623,[73874,"İstanbul","Ümraniye"],["w761324240","/istanbul/umraniye/halilurrahman-cami",10,3],null],["w854977028","Hafız Mustafa Efendi Camii Şerifi","directory","TR",40.997615,29.141769,[73875,"İstanbul","Ümraniye"],["e4169413","/istanbul/umraniye/hafiz-mustafa-efendi-cami",19,19],null],["w1433582797","İmrenli Köyü Cami","directory","TR",41.145889,29.739085,[74362,"İstanbul","Şile"],["w1433582796","/istanbul/sile/imrenli-koyu-cami",15,12],null]];
 const fresh79=Object.fromEntries([...verified79,...suggested80,...suggested82].map(([k,n,m,c,y,x])=>[k,[n,m,c,y,x]]));
 const lookup=k=>Object.hasOwn(fresh79,k)?fresh79[k]:Object.hasOwn(local,k)?local[k]:Object.hasOwn(extra,k)?extra[k]:typeof Labels50!=='undefined'&&Object.hasOwn(Labels50,k)?Labels50[k]:null;
 function upgrade(base,audit,added={rows:[]},batch=[]){
  const rows=base.rows.map(r=>{
   if(r[2]!=='near')return r;
   const a=audit.items[r[0]],label=Object.hasOwn(extra,r[0]);
   if(!a||!!a[4]!==label)throw Error('Evidence mismatch');
   const copy=r.slice();copy[9]=a;if(label)copy[2]='cross';return copy
  });
  rows.push(...added.rows,...batch);
  const proposals=batch.filter(r=>r[2]==="directory").length;
  const n=Object.keys(extra).length,s=base.stats;
  return {rows,stats:{...s,total:s.total+n+added.rows.length+batch.length,methods:{...s.methods,directory:proposals,tag:s.methods.tag+batch.length-proposals,local:added.rows.length,cross:n,near:s.methods.near-n}},report:audit.stats}
 }
 const hits=r=>r[9]?.[5]?.some(f=>Object.keys(f[4]).length);
 const matches=(r,m)=>m==='shown'?r[2]!=='near':m==='ocr'?hits(r):m==='media'?!!r[9]?.[5]:m==='outside'?r[9]?.[0]==='outside':r[2]===m;
 function photo([pid,meters,within,shared,tokens,preview]){
  const href='https://commons.wikimedia.org/?curid='+pid;
  let content=link(href,'Commons · '+pid)+' · '+(meters==null?T('GPS yok','No GPS'):'GPS '+meters+' m');
  if(meters>80||shared)content+=' · '+T('İnceleme gerekli','Check required');
  const keys=Object.keys(tokens);
  if(keys.length){
   content+='<br>'+T('Tabelada okunan','Sign text')+' · <b>'+keys.map(k=>esc(k)+' ×'+tokens[k]).join(' · ')+'</b>';
   if(preview){
    const [name,by,lic,url,h]=preview;
    content+='<small> · '+esc(name)+' · '+esc(by)+' · '+link(url,esc(lic))+'</small>'
   }
  }
  return '<div class="photo51">'+content+'</div>'
 }
 function detail(a){
  if(!a)return '';
  const [geo,area,reg,flag,method,media]=a;
  const where=geo==='inside'?T('Wikidata noktası alan içinde','Wikidata point inside outline'):geo==='outside'?T('Wikidata noktası alan dışında','Wikidata point outside outline'):T('Alan sınırı yok','No outline');
  const note=({assigned:T('Liste kaydı başka bir eşleşmede','Registry row already linked'),crowded:T('Birden fazla olası konum','Competing locations'),conflict:T('Kaynak çelişkisi','Conflicting data'),inactive:T('Etkinlik belirsiz','Possibly inactive')})[flag];
  const reason=({registry:T('İlçede tekil ad ve cami binası uyumlu','Unique district name and mosque footprint'),sign:T('Tabela ve cami binası uyumlu','Sign and mosque footprint agree'),gps:T('Fotoğrafın GPS noktası bina içinde. Wikidata konumu kontrol edilmeli.','Photo GPS inside building. Review Wikidata position.')})[method];
  return '<br>'+where+(area?' · '+format(area)+' m²':'')+
   (reg?'<br>'+link(registry,T('Liste satırı ','Registry row ')+reg[0])+' · '+esc(reg[1]):'')+
   (note||reason?'<br><b>'+(note||reason)+'</b>':'')+(media||[]).map(photo).join('')
 }
 const format=n=>n.toLocaleString(english?'en':'tr');
 const title=k=>({directory:T('Rehber ve yakın kayıt','Directory and nearby record'),local:T('Yerleşim sınırı','Local boundaries'),cross:T('V51 önerileri','V51 suggestions'),ocr:T('Tabela eşleşmeleri','Sign matches'),media:T('Fotoğraf taraması','Photo screening'),outside:T('Alan dışı noktalar','Outside outline'),pair:T('İki bina izi · olası tekrar','Two outlines · possible duplicate'),tag:T('Harita etiketi','Map tag'),wd:T('Wikidata kimliği','Wikidata ID'),near:T('Yakın konum · incele','Nearby · review'),reg:T('Liste ve yerleşim uyumu','Registry and locality')})[k];
 const label=k=>lookup(k)?(lookup(k)[1]==='tag'?'':'≈ ')+lookup(k)[0]:'';
 const empty=n=>!n||/^(İsimsiz cami|İsimsiz mescit|Unnamed mosque|Unnamed prayer room|Cami|Camii|Mosque)$/i.test(n);
 function apply(p,k=key(p)){
  const n=label(k);
  if(n&&empty(p.n)){
   p.n=n;p.search6=null;
   if(p.words)p.words+=' '+Places18.fold(n)
  }
  return p
 }
 function badge(p){
  const k=key(p),v=lookup(k);
  if(!v||p.n!==label(k))return '';
  return '<button class="badge20 badge50" data-a="v33:names50:'+k+'">'+(v[1]==='tag'?T('Ad kaynağı','Name source'):T('Önerilen ad','Suggested name'))+' · '+T('Kanıtları gör','View evidence')+'</button>'
 }
 const osm=id=>'https://www.openstreetmap.org/'+kinds[id[0]]+'/'+id.slice(1);
 const wiki=q=>'https://www.wikidata.org/wiki/'+q;
 const registry='https://burakkocer.com/veri-setleri/kultur-ve-spor/diyanet-isleri-baskanligi-cami-listesi-2026';
 const country=cc=>(english?en5:tr5).of(cc);
 const locationOf=r=>r[6]?r[6].slice(1).reverse().join(', '):country(r[3]);
 function evidence(r){
  const [k,n,mode,cc,y,x,tr,v,wd]=r;
  const display=typeof Locale52==='undefined'?n:Locale52.label({n,type:k[0],id:k.slice(1)});
  const info=mode==='directory'?
   'Camiler.org'+' · '+v[2]+' m<br>'+T('Yakın kayıt','Nearby record')+' · '+esc(v[0])+' · '+v[3]+' m<br>'+T('Olası çift kayıt. İsim önerisi inceleme bekliyor.','Possible duplicate. Name pending review.'):
   mode==='local'?
   link(registry,T('Liste satırı ','Registry row ')+v[0])+' · '+esc(v[1])+'<br>'+
   link('https://www.openstreetmap.org/'+v[3],T('Yerleşim sınırı','Boundary'))+' · '+T('TÜİK kodu ','Locality ID ')+v[4]+'<br>'+
   T('Sınır içinde tek konum · En yakın diğer kayıt ','One mapped site inside · Nearest other record ')+format(v[5])+' m':
   mode==='pair'?
   link(registry,T('Liste satırı ','Registry row ')+v[0])+' · '+esc(v[5])+'<br>'+
   T('Eş kayıt ','Peer ')+esc(v[1])+' · '+T('Bina sınırına uzaklık','Distance to outline')+'<br>OSM '+v[2]+' m · Microsoft '+v[3]+' m · '+T('Örtüşme','Overlap')+' '+Math.round(v[4]*100)+'%':
   mode==='reg'?
   link(registry,T('Liste satırı ','Registry row ')+v[0])+' · '+esc(v[5])+'<br>'+
   link('https://www.openstreetmap.org/node/'+v[1],T('OSM yerleşimi','OSM locality'))+' '+v[2]+' m · '+link('https://www.geonames.org/'+v[3],'GeoNames')+' '+v[4]+' m'+(wd?' · '+link(wiki(wd),'Wikidata'):''):
   mode==='tag'?T('Aynı OSM kaydı','Same OSM ID')+' · '+esc(v[0])+' · '+v[1]+' m':
   link(wiki(v[0]),'Wikidata · '+v[0])+' · '+v[1]+' m';
  return '<article><small>'+esc(locationOf(r))+' · '+title(mode)+'</small><h3 dir="auto">'+esc(display)+'</h3><div>'+(display===n?'':esc(n)+'<br>')+info+detail(r[9])+'</div><footer>'+(k.startsWith('e')?'erenfazlioglu · '+esc(k):link(osm(k),'OSM · '+k))+(mode==='near'?'':'<button class="act33" data-focus="'+k+'">'+T('Haritada aç','View on map')+'</button>')+'</footer></article>'
 }
 async function focus(k){
  const v=lookup(k);if(!v)return;
  if(v[1]==='reg'||v[2]==='TR'){
   if(!await Turkey20.start())return toast(T('Konum yüklenemedi','Location unavailable'));
   const j=Turkey20.number({type:kinds[k[0]],id:+k.slice(1)});
   if(j==null)return;
   if(dlg.open)dlg.close();Turkey20.pick(j);return
  }
  const i=add5({type:kinds[k[0]],id:+k.slice(1),lat:v[3],lng:v[4],cc:v[2],tags:{amenity:'place_of_worship',religion:'muslim'},n:label(k)});
  if(i>=0){if(dlg.open)dlg.close();moveTo(i)}
 }
 let cache,index;
 function search(q){
  const parts=Places18.fold(q).split(' ').filter(t=>t.length>1&&!Places18.words.test(t));
  if(!parts.length||typeof Labels50==='undefined')return '';
  index??=Object.entries({...Labels50,...extra}).filter(([k,v])=>v[2]&&v[2]!=='TR').map(([k,v])=>[k,Places18.fold(v[0]+' '+tr5.of(v[2])+' '+en5.of(v[2]))]);
  return index.filter(([k,s])=>!idx5.has(kinds[k[0]]+':'+k.slice(1))&&parts.every(t=>s.includes(t))).slice(0,6).map(([k])=>el('name50:'+k,'<i>'+ic('mosque',20)+'</i><span>'+esc(label(k))+'<small>'+esc(country(lookup(k)[2]))+' · '+title(lookup(k)[1])+'</small></span>','searchrow')).join('')
 }
 async function show(panel,initial=''){
  const host=panel(T('Cami adları','Mosque names'),'<p role="status">'+T('Kaynaklar yükleniyor…','Loading sources…')+'</p>');
  try{
   cache??=Promise.all(['names50.json','audit51.json','evidence52.json'].map(path=>fetch(path,{signal:AbortSignal.timeout(18000)}).then(r=>{if(!r.ok)throw Error();return r.json()}))).then(([base,audit,added])=>upgrade(base,audit,added,[...verified79,...suggested80,...suggested82]));
   const {rows,stats:s,report}=await cache;
   if(!host.isConnected)return;
   const box=document.createElement('div');box.className='review46 survey49 list50';
   const codes=[...new Set(rows.map(r=>r[3]))].sort((a,b)=>country(a).localeCompare(country(b),english?'en':'tr'));
   box.innerHTML='<div class="level33">'+[[s.blankWorld+s.blankTR,T('Taranan','Screened')],[s.total,T('Ad gösteriliyor','Labeled')],[s.methods.near,T('Bekleyen aday','Pending candidates')]].map(([n,t])=>'<div><strong>'+format(n)+'</strong><small>'+t+'</small></div>').join('')+'</div>'+
    '<p>'+T('≈ işareti önerilen adı gösterir. Yalnızca mesafeye dayanan adaylar haritada kullanılmaz.','≈ marks a suggested name. Proximity candidates stay off the map.')+'</p>'+
    '<div class="chips51">'+[['local',s.methods.local,T('Yeni öneri','New')],['ocr',report.hits,T('Tabela','Signs')],['media',report.sites,T('Fotoğraflı','With photos')]].map(([id,n,t])=>'<button data-mode="'+id+'" aria-pressed="false">'+t+' · '+n+'</button>').join('')+'</div>'+
    '<details><summary>'+T('Adları nasıl eşleştirdik?','How did we match names?')+'</summary><p>'+T('V52 için aynı yerleşim sınırında tek bina, tek liste adresi ve ad kökü arandı. Sınırlar OSM kaynaklıdır.','V52 requires one mapped site, a unique registry address and a matching name stem. Boundaries are from OSM.')+' '+link('https://github.com/topografya/veri','Topografya')+' · '+link('https://opendatacommons.org/licenses/odbl/1-0/','© OpenStreetMap · ODbL')+'</p><p>'+T('Yeni önerilerde Wikidata, harita sınırı ve ilçe listesi veya tabela karşılaştırıldı. 167 konumun 191 fotoğrafı tarandı. × aynı görüntüdeki tekrar sayısıdır. Ayrı kaynak sayılmaz. GPS uzaklığı fotoğraf ile harita kaydı arasındadır.','New suggestions compare Wikidata, outlines and registry or signage. We scanned 191 photos of 167 sites. × counts repeated readings of one image. GPS measures camera to map point.')+'</p><p>'+T('Türkiye’de bina izi, diğer camilere uzaklık, ilçe, tekil liste adı ve adresi, OSM ve GeoNames yerleşimleri karşılaştırıldı. İki yerleşim kaynağı aynı veriden türemiş olabilir. Diğer yöntemler aynı OSM kimliğindeki adları veya açıkça bağlı Wikidata kaydını kullanır. Saha doğrulaması bekleniyor.','Türkiye checks footprints, isolation, district, registry names and addresses against OSM and GeoNames settlements. Sources can overlap. Other matches use the same OSM ID or a linked Wikidata ID. Field checks are pending.')+'</p><small>© OpenStreetMap · ODbL / GeoNames · CC BY 4.0 / Wikidata · CC0 / Microsoft Building Footprints · CDLA</small></details>'+
    '<div class="set47 controls49"><select aria-label="'+T('Ad eşleşmesi','Name matching')+'">'+['shown','directory','local','cross','ocr','media','outside','reg','pair','tag','wd','near'].map(k=>'<option value="'+k+'">'+(k==='shown'?T('Haritadaki adlar','Map labels'):title(k))+'</option>').join('')+'</select>'+
    '<select aria-label="'+T('Ülke seç','Country')+'"><option value="">'+T('Tüm ülkeler','All regions')+'</option>'+codes.map(k=>'<option value="'+k+'">'+esc(country(k))+'</option>').join('')+'</select></div>'+
    '<input type="search" maxlength="90" aria-label="'+T('Ad veya konum ara','Search names')+'" placeholder="'+T('Ad, il, ilçe veya kayıt kodu','Name, region or ID')+'"><small role="status"></small><section></section><button class="act33">'+T('Daha fazla göster','Show more')+'</button>';
   host.querySelector('p').replaceWith(box);
   const [mode,place]=box.querySelectorAll('select'),input=box.querySelector('input'),list=box.querySelector('section'),more=box.lastElementChild,status=box.querySelector('[role=status]');
   const words=rows.map(r=>Places18.fold([r[0],r[1],locationOf(r),r[7][0],r[8],r[9]?.[2]?.join(" "),r[9]?.[5]?.map(f=>f[0]).join(" ")].join(' ')));
   let selected=[],offset=0;
   function next(){
    list.insertAdjacentHTML('beforeend',selected.slice(offset,offset+12).map(evidence).join(''));
    offset+=12;more.hidden=offset>=selected.length
   }
   function filter(){
    const t=Places18.fold(input.value).split(' ').filter(Boolean);
    selected=rows.filter((r,i)=>matches(r,mode.value)&&(!place.value||r[3]===place.value)&&(lookup(input.value)?r[0]===input.value:t.every(k=>words[i].includes(k))));
    if(mode.value==='cross'||mode.value==='media')selected.sort((a,b)=>Number(!!hits(b))-Number(!!hits(a)));
    for(const b of box.querySelectorAll('[data-mode]'))b.setAttribute('aria-pressed',String(mode.value===b.dataset.mode));
    status.textContent=format(selected.length)+T(' kayıt',' records');
    list.textContent='';offset=0;next()
   }
   for(const b of box.querySelectorAll('[data-mode]'))b.onclick=()=>{mode.value=b.dataset.mode;place.value=input.value='';filter()};
   if(['local','cross'].includes(initial))mode.value=initial;
   if(initial&&lookup(initial))input.value=initial;
   list.onclick=e=>{const b=e.target.closest('[data-focus]');if(b)focus(b.dataset.focus)};
   mode.onchange=place.onchange=input.oninput=filter;more.onclick=next;filter()
  }catch{
   cache=null;if(host.isConnected){const b=document.createElement('button');b.className='act33';b.textContent=T('Yeniden dene','Retry');b.onclick=()=>show(panel,initial);host.replaceChildren(b)}
  }
 }
 return {apply,lookup,label,badge,show,search,focus}
})();
