
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const coords=p=>p.lat.toFixed(6)+', '+p.lng.toFixed(6);
const auxMessage=()=>selectedPlace().unknown?T('Yapı izi olmadan bina ekseni hesaplanamaz.','No footprint to estimate a building axis.'):T('Minare kaydı. Bu yapı için ibadet yönü hesaplanmaz.','Minaret record. Prayer orientation is unavailable.');
const statusColor=p=>p.aux||!Number.isFinite(p.delta)?'#777b81':valid(p)?'var(--good)':'var(--bad)';
const sign=p=>((p.axis-p.q+450)%180)-90;
const where=p=>p.foreign?loc5(p):[p.d,p.tags['addr:neighbourhood'],'İstanbul'].filter(Boolean).join(', ');
const direction=p=>p.delta<.05?T('Aynı yönde','Aligned'):sign(p)<0?T('sola','left'):T('sağa','right');
const dbKey=p=>p.type+':'+p.id;
const statusName=p=>p.aux||!Number.isFinite(p.delta)?T('Yön bilinmiyor','Bearing unknown'):valid(p)?inTol():outTol();
const linePoint=(a,r)=>[r*Math.sin(a*rad),-r*Math.cos(a*rad)];
const svgPoint=([x,y])=>x.toFixed(3)+' '+y.toFixed(3);
function sector(p,r,detail=false){
 if(p.aux)return "";
 const angle=sign(p),sweep=angle<0?0:1;
 const q=p.q,axis=q+angle,mid=q+angle/2,c=statusColor(p);
 const pt=(a,d)=>svgPoint(linePoint(a,d)),l=r*(detail?.92:1.08);
 const wedge=(rr)=>`M0 0 L${pt(q,rr)} A${rr} ${rr} 0 0 ${sweep} ${pt(axis,rr)}Z`;
 let result=`<g class="sector" style="color:${c}"><path d="${wedge(l)}" fill="currentColor" opacity=".36"/>
 <path d="M${pt(q,l*.88)} A${l*.88} ${l*.88} 0 0 ${sweep} ${pt(axis,l*.88)}" fill="none" stroke="currentColor" stroke-width="${detail?2:3.5}"/>
 <path d="M0 0L${pt(axis,l)}" stroke="white" stroke-opacity=".8" stroke-width="${detail?3.4:5}"/>
 <path d="M0 0L${pt(axis,l)}" stroke="currentColor" stroke-dasharray="${detail?'4 2':'7 4'}" stroke-width="${detail?2:3}" stroke-linecap="round"/>
 <circle cx="${linePoint(axis,l)[0]}" cy="${linePoint(axis,l)[1]}" r="${detail?3:5}" fill="currentColor" stroke="#fff" stroke-width="1.6"/></g>`;
 return result
}
function labelAngle(p,r){
 if(p.aux)return "";
 const turn=sign(p)<0?-1:1,angle=p.q+sign(p),compact=small()||W<940;
 let [x,y]=linePoint(angle,r*1.10);
 const dx=Math.cos(angle*rad)*turn,dy=Math.sin(angle*rad)*turn;
 x+=dx*(compact?24:33);y+=dy*(compact?23:30);
 x=Math.min(x,W*.5-54);y=Math.max(y,-r-14);
 return `<div class="angleBadge ${valid(p)?'':'out'}" style="left:${x}px;top:${y}px">${format(p.delta)}</div>`
}
function inputModel(p){
 p.aux=p.tags['tower:type']==='minaret';p.baseAxis=p.axis;p.baseMethod='edge-analysis';p.osmType=p.type;p.qibla=p.q;
 p.legacy=p.poly?buildingQiblaEdge(p.poly,p.q)?.angle:null;
 p.geomComplexity=p.poly?computeGeometryComplexity(p.poly):null;
 p.name=p.n;p.wiki??={};p.photos??=[];p.interior??=[];
 if(typeof Facades65!=='undefined')Facades65.attach(p);
 if(typeof Media55!=='undefined')Media55.attach(p);
 p.words=norm([p.n,p.d,...(typeof Locale52==='undefined'?[]:Object.values(Locale52.aliases(p))),p.foreign?p.cc:'İstanbul',p.id,p.tags['name:ar'],p.tags['name:en'],p.tags['name'],p.tags['alt_name'],p.tags['addr:neighbourhood'],p.tags['addr:street'],p.wiki.tr,p.wiki.en].join(' '));
 revise(p)
}
function revise(p){
 applyAxisFusion(p);p.delta=p.diff;
 p.liveLabel=getManualAxisRecord(p)?.moderation.status==='accepted';
}
const validUrl=s=>{try{let u=new URL(s);return ['https:','http:'].includes(u.protocol)?u.href:''}catch{return ''}};
function link(h,t,c=''){return validUrl(h)?`<a href="${esc(validUrl(h))}" class="${c}" target="_blank" rel="noopener noreferrer">${t}</a>`:''}
function credits(o){return `<figcaption>${o.bundled102?T('WebP önizleme','WebP preview')+' · ':''}${o.candidate69?T('Fotoğraf adayı · ','Photo candidate · '):o.facade65?esc(o.title)+" · ":""}${link(o.url,o.provider69||(o.street68?'Panoramax':'Wikimedia Commons'))} · ${esc(o.by)}${o.license?' · '+(o.link?link(o.link,esc(o.license)):esc(o.license)):''}</figcaption>`}
function shot(o,p){return `<figure>${link(o.url,`<img referrerpolicy="no-referrer" alt="${esc(Locale52.label(p))}" loading="lazy" style="object-position:${Profile69.position(o)}" src="${esc(o.img)}">`)}${credits(o)}</figure>`}
function imageFor(p){
 return Covers19.markup(p)
}
function drawing(p){
 return `<div class="plan"><svg viewBox="-170 -88 340 176" role="img" aria-label="${esc(Locale52.label(p))}"><g fill="none" stroke="currentColor"><circle r="73" stroke-opacity=".18"/><circle r="68" stroke-dasharray="1 5" stroke-width="3" stroke-opacity=".32"/><path d="M-88 0h176M0 -83V82" opacity=".17"/><path d="${p.outline}" fill="currentColor" fill-opacity=".11" stroke-width="1.15"/><path d="M0 0V-70" transform="rotate(${p.q+sign(p)+180})" stroke-dasharray="3 3" opacity=".45"/></g>${sector(p,74,true)}<g transform="rotate(${p.q})"><path stroke="currentColor" stroke-width="2.2" d="M0 0V-78"/><path fill="currentColor" d="M0 -84L-4 -74H4Z"/></g><circle r="3.8" fill="currentColor" stroke="var(--paper)" stroke-width="1.6"/><text x="0" y="-77" text-anchor="middle" fill="currentColor" font-size="10">${T('K','N')}</text></svg></div>`
}
function dataRows(rows){
 return `<dl class="facts">${rows.filter(([k,v])=>v!=null&&v!=='').map(([k,v,source])=>{
  const ref=source?.oldid&&Number.isSafeInteger(source.oldid)&&source.oldid>0&&['tr','en'].includes(source.lang)
   ?link('https://'+source.lang+'.wikipedia.org/w/index.php?oldid='+source.oldid,T('Vikipedi','Wikipedia')+' · '+source.lang.toUpperCase()+' ↗','ref90'):'';
  return `<div><dt>${esc(k)}</dt><dd>${esc(v)}${ref}</dd></div>`
 }).join('')}</dl>`
}
function action(name,i,t){return el(name,ic(i,17)+t,'subaction')}
function wikiLink(p){
 const w=p.wiki,tag=p.tags.wikipedia||'',lang=english&&w.en?'en':w.tr?'tr':w.en?'en':tag.split(':')[0];
 const title=w[lang]||tag.slice(tag.indexOf(':')+1);
 return /^[a-z-]{2,10}$/.test(lang)&&title?`https://${lang}.wikipedia.org/wiki/${encodeURIComponent(title.replaceAll(' ','_'))}`:''
}
function recordLinks(p){
 const t=p.tags,osm=`https://www.openstreetmap.org/${p.type}/${p.id}`;
 const topic=p.wiki.commons||(t.wikimedia_commons||'').replace('Category:','');
 const wiki=wikiLink(p);
 const external=[...(Live67.allowed(p)?[link(osm,'OpenStreetMap'),link(`https://www.openstreetmap.org/edit?${p.type}=${p.id}`,T('OSM’de düzenle','Edit in OSM'))]:[]),link(`https://www.google.com/maps/search/?api=1&query=${p.lat},${p.lng}`,'Google Maps'),wiki?link(wiki,'Wikipedia'):'',t.wikidata?link('https://www.wikidata.org/wiki/'+t.wikidata,'Wikidata'):'',topic?link('https://commons.wikimedia.org/wiki/Category:'+encodeURIComponent(topic),'Wikimedia Commons'):'',link(t.website||t['contact:website'],T('Web sitesi','Website')),link(t.image,T('Görsel kaynağı','Image source'))];
 return '<div class="sources">'+external.join('')+'</div>'
}
function references91(p,record,local,live){
 const links=[];
 const ke=record?.ke;
 const showKE=/^[1-9][0-9]{0,7}$/.test(ke)&&!live?.ke69&&(!live?.keId69||ke===live.keId69);
 if(showKE)links.push(link('https://kulturenvanteri.com/yer/?p='+ke,'Kültür Envanteri ↗'));
 if(/^[a-z0-9-]{1,160}$/.test(record?.tdv||''))links.push(link('https://islamansiklopedisi.org.tr/'+record.tdv,'TDV İslâm Ansiklopedisi ↗'));
 if(local?.tags&&Live67.allowed(p))links.push(link('https://www.openstreetmap.org/'+p.type+'/'+p.id,'OpenStreetMap ↗'));
 if(record)links.push(link('https://www.wikidata.org/wiki/'+record.q,'Wikidata ↗'));
 const matches=(local?.refs||[]).map(([id,n])=>{
  const file=local.files?.[id];
  if(!file||!file[1].startsWith('https://webdosyasp.diyanet.gov.tr/')||!Number.isSafeInteger(n))return '';
  return link(file[1],esc(file[0])+' · #'+n+' ↗')
 }).filter(Boolean);
 const note=matches.length?'<small>'+T('Müftülük listesinde ad ve ilçe eşleşti. Konum ayrıca doğrulanmadı.','Name and district match a mufti list. Location is unconfirmed.')+'</small>'+matches.join(''):'';
 return {showKE,html:links.length||note?'<section class="refs91"><strong>'+T('Künye kaynakları','Profile sources')+'</strong>'+links.join('')+note+'</section>':''}
}
// Image coordinates are normalized to the uncropped frame. They are not bearings.
function profile100(p,s){
 if(Live67.secondary(p)||p.aux||p.unknown)return '';
 const a=s?.analysis,e=resultFor(p);
 const offset=Number.isFinite(p.axis)&&Number.isFinite(p.q)?format(Math.abs(Optics.ax(p.q-p.axis))):'—';
 const bearing=Number.isFinite(e.axis)?format(e.axis)+' ±'+format(e.width):T('Ölçüm yok','No reading');
 const cell=(label,value)=>'<div><small>'+label+'</small><b>'+value+'</b></div>';
 const lines=(a?.rows||[]).filter(line=>line.length===4&&line.every(Number.isFinite)).map(([x,y,u,v])=>
  '<line x1="'+x*100+'" y1="'+y*100+'" x2="'+u*100+'" y2="'+v*100+'" vector-effect="non-scaling-stroke"/>').join('');
 const frame=a?'<figure><button class="frame100" data-a="preview67" aria-label="'+T('Saf çizgilerini incele','Inspect row lines')+'">'+
  '<img alt="" referrerpolicy="no-referrer" src="'+esc(a.o.img)+'"><svg aria-hidden="true" viewBox="0 0 100 100" preserveAspectRatio="none">'+lines+'</svg></button>'+
  credits(a.o)+'</figure><p>'+[a.archived?T('Arşiv','Archive'):T('Otomatik analiz','Automatic analysis'),a.rows.length+' '+T('aday çizgi','candidate lines'),Multi77.describe(a)].join(' · ')+'</p>':
  '<p>'+((s?.computing||s?.pending)?T('İç mekân fotoğrafları inceleniyor…','Checking interior photos…'):T('Saf analizi için iç mekân fotoğrafı ekleyebilirsiniz.','Add an interior photo to analyze rows.'))+'</p>';
 return '<section class="profile100"><h3>'+T('Kıble ve saf yönü','Qibla and prayer rows')+'</h3><div class="readings100">'+
  cell(T('Kıble','Qibla'),Number.isFinite(p.q)?format(p.q):'—')+cell(T('Bina farkı','Building offset'),offset)+cell(T('İbadet yönü','Prayer bearing'),bearing)+'</div>'+
  '<p class="note120">'+T('Bina farkı dış hatlardan tahmin edilir. Saf yönü ayrı ölçülür.','The footprint gives a building estimate. Prayer rows are measured separately.')+
  (Number.isFinite(e.axis)&&Number.isFinite(e.width)&&Number.isFinite(p.q)?' '+T('Saf ile kıble arasındaki fark','Row to Qibla offset')+' ≈ '+format(Math.abs(Optics.ax(e.axis-p.q)))+' ±'+format(e.width):'')+'</p>'+
  frame+(a?'<small>'+T('Çizgiler fotoğraftaki saf adaylarını gösterir. Gerçek yön için bağımsız kuzey referansı gerekir.','Lines mark possible rows. An independent north reference is needed for a bearing.')+'</small>':'')+
  '<div class="buttons100">'+el(a?'preview67':'lab',a?T('Çizgileri incele','Inspect lines'):labName())+el('tab:0',T('Ayrıntılı analiz','Full analysis'))+'</div></section>'
}
// Province directorate facts are linked by exact national OSM ID and Wikidata QID.
function localFacts103(p,record){
 const id=p.type+':'+p.id;
 const feature={
  'way:300235498':['Q132134404','manisa','73024/hatuniye-camii--ve--kulliyesi-manisa-merkez',T('Külliye yapım yılı','Complex built'),'1490',T('Külliyenin banisi','Complex patron'),'Hüsn-i Şah Sultan'],
  'way:683842187':['Q127787992','sakarya','340337/tarihi-rahime-sultan-cami',T('Yapım yılı (il müdürlüğü)','Construction year (province)'),'1892',T('Minare','Minaret'),T('1999 depreminden sonra yeniden yapıldı','Rebuilt after the 1999 earthquake')],
  'way:155248585':['Q21523718','sakarya','340178/tarihi-orhan-cami',T('Adına yaptırılan','Dedicated to'),'Orhan Gazi',T('Mevcut yapı','Present building'),T('Sonradan yenilendi','Rebuilt')],
  'relation:1653339':['Q1381468','adana','231181/sabanci-merkez-cami',T('Ana kubbe çapı','Main dome diameter'),'32 m',T('İç kapasite','Indoor capacity'),(20000).toLocaleString(english?'en':'tr')],
  'way:26434413':['Q32339','bursa','70236/camiler',T('Plan ölçüleri','Plan dimensions'),'55 × 69 m',T('İç alan','Interior area'),(3165.5).toLocaleString(english?'en':'tr')+' m²'],
  'way:874965679':['Q127632856','ankara','398368/camiler',T('Minber ustası','Minbar craftsman'),'Mehmet Bin Beyazit',T('Minber tarihi','Minbar date'),'1413'],
  'way:928922066':['Q127632880','ankara','398368/camiler',T('Banisi (il müdürlüğü)','Patron (provincial source)'),'Ahi Yakup',T('Yapım yılı (il müdürlüğü)','Construction year (provincial source)'),'1392'],
  'way:155197582':['Q769575','ankara','398368/camiler',T('Duvar malzemesi','Wall material'),T('Tuğla','Brick'),T('Çatı kaplaması','Roof covering'),T('Kiremit','Tile')]
 }[id];
 if(!feature||record?.q!==feature[0])return null;
 const [,province,slug,k,v,k2,v2]=feature;
 return {rows:[[k,v],[k2,v2]],ref:link('https://'+province+'.ktb.gov.tr/TR-'+slug+'.html',T('İl Kültür ve Turizm Müdürlüğü','Provincial Directorate of Culture and Tourism')+' ↗')}
}
function facts(original){
 const p=Selected67.view(original),extra=Local71.extra(original,Selected67.state(original));
 const historical80=Fast70.valid(original,Selected67.state(original))?.profile80;
 const directory=Fast70.directory81(original,Selected67.state(original));
 const info81=Fast70.profile81(original,Selected67.state(original));
 const record=Selected67.national(original),box=record?.box;
 const local=Selected67.local91(original);
 const localized=v=>v?.[english?'en':'tr']||v?.tr||v?.en;
 // Keep every supplemental fact paired with its own language and revision.
 function supplement(label,key,existing){
  if(existing!=null&&existing!=='')return [label,existing];
  for(const lang of ['tr','en']){
   const entry=box?.[lang];
   if(entry?.[key]!=null&&Number.isSafeInteger(entry.id)&&entry.id>0)
    return [label,entry[key],{lang,oldid:entry.id}]
  }
  return [label,null]
 }
 const roofLabel=value=>new Map([
  ['hipped',T('Kırma çatı','Hipped')],['gabled',T('Beşik çatı','Gabled')],['dome',T('Kubbe','Dome')],
  ['cone',T('Konik','Conical')],['flat',T('Düz','Flat')],['round',T('Yuvarlak','Round')],
  ['mansard',T('Mansart','Mansard')],['pitched',T('Eğimli','Pitched')],
  ['roof_tiles',T('Kiremit','Tiles')],['metal',T('Metal','Metal')],['copper',T('Bakır','Copper')]
 ]).get(value);
 const provincial=localFacts103(original,record);
 const revisions=[...new Set([historical80?.id,info81?.id].filter(Boolean))];
 const live=Selected67.state(original)?.r,ke=live?.ke69,pin=live?.mismatch?null:Profile69.known(p);
 const state=Selected67.state(original),t={...UX120.tags(original),...p.tags},w=p.wiki,dates=time7(p);
 const combine=(...values)=>[...new Set(values.filter(Boolean).flatMap(v=>String(v).split(' / ')))].join(' / ');
 const year=combine(dates.label,w.year,t.construction_date),opening=combine(dates.open,w.open,t.opening_date);
 const yr=year7(year),c=yr?Math.ceil(yr/100):null;
 const architect=w.architect||t.architect||t['building:architect']||t[english?'architect:en':'architect:tr']||t['architect:tr']||t['architect:en']||ke?.architect;
 const patron=w.patron||t.patron||t.founder;
 const boxHistory=[box?.tr,box?.en].some(v=>v&&(v.started||v.completed||v.opened||v.architect||v.patron));
 const history=boxHistory||year||opening||architect||patron||ke?.patron||ke?.date||extra.book?.year||historical80?.architect||historical80?.completed||info81?.architect||info81?.completed||info81?.started||info81?.opened;
 const notice=history?'':state?.localPending?T('Künye bilgileri aranıyor…','Looking up profile details…'):T('Yapım tarihi, mimar ve bani bilgileri henüz doğrulanmadı.','No date, architect or patron found in the available records.');
 const [city70,district70]=Turkey20.region70(p)?.area||[];
 const rows=[
 [Locale52.name102(p)?.startsWith('≈ ')?T('Ad önerisi','Suggested name'):T('Kayıt adı','Recorded name'),Enrich121.candidate(original)&&Locale52.name102(p)?.startsWith('≈ ')?null:Locale52.name102(p)||T('Ad doğrulanmadı','Name unconfirmed')],
 [T('Diğer ad','Other name'),t['alt_name']||t['official_name']||extra.site?.title||pin?.alias||ke?.name||t['name:en']||w.en],
 [T('Adının kaynağı','Named after'),localized(record?.named)],
 [T('Rehberdeki ad','Directory name'),directory?.name&&directory.name!==p.n&&directory.name!==t.alt_name?directory.name:null],
 [T('Yapım / kuruluş','Construction / inception'),year],
 [T('Tarih kaynağı','Date source'),[dates.ref,t.construction_date&&!dates.ref.includes('OSM')?'OSM':''].filter(Boolean).join(' · ')],[T('Açılış','Opening'),opening],[T('Mimar','Architect'),architect],
 ...(!architect?[supplement(T('Mimar','Architect'),'architect',historical80?.architect||info81?.architect)]:[]),
 supplement(T('İnşaat başlangıcı','Construction began'),'started',info81?.started),
 supplement(T('Tamamlanma','Completion'),'completed',historical80?.completed||info81?.completed),
 ...(!opening?[supplement(T('Açılış','Opening'),'opened',info81?.opened)]:[]),
 supplement(T('Minare sayısı','Minarets'),'minarets',info81?.minarets),
 supplement(T('Kubbe sayısı','Domes'),'domes',info81?.domes),
 supplement(T('Banisi','Patron'),'patron',patron||ke?.patron),
 [T('Yüklenici','Builder'),t.builder],[T('Sponsor','Sponsor'),t.sponsor],
 [T('Kültür','Culture'),ke?.culture||pin?.culture||(extra.site?T('Cumhuriyet','Republic era'):'')],
 [T('Arşivdeki tarih (İstanbul Camileri I)','Archive date (İstanbul Camileri I)'),extra.book?.year],
 [T('Tarihçe','History'),extra.site?T('Mihrişah Sultan’ın Taksim Topçu Kışlası’ndaki camisinin bedeliyle Reşitpaşa’da yeniden inşa edildi.','Rebuilt in Reşitpaşa using proceeds from Mihrişah Sultan’s mosque at the Taksim Artillery Barracks.'):''],
 [T('Yapım tarihi kaydı','Recorded construction date'),!year&&ke?.date||''],
 supplement(T('Yapı malzemesi','Material'),'material',w.material||t['building:material']||info81?.material),
 ...(provincial?.rows||[]),
 [T('Çatı biçimi · OSM','Roof shape · OSM'),roofLabel(t['roof:shape'])],
 [T('Çatı malzemesi · OSM','Roof material · OSM'),roofLabel(t['roof:material'])],
 [T('Kat sayısı','Floors'),t['building:levels']],
 [T('Yükseklik','Height'),t.height&&/^[0-9.]+(?: m)?$/.test(t.height)?t.height.replace(/ m$/,'')+' m':null],
 [T('Diyanet kayıt kodu','Diyanet reference'),t['ref:diyanet']],
 [T('Yerleşim','Locality'),t['addr:place']],
 [T('Kapasite','Capacity'),t.capacity],
 [T('Korunmuşluk durumu (Wikidata)','Conservation status (Wikidata)'),localized(record?.condition)],
 [T('Miras kaydı','Heritage status'),w.heritage||t.heritage],
 [T('Yapı türü','Building type'),ke?.kind||((t.building==='mosque')?T('Cami','Mosque'):'')],
 [T('Dönem','Period'),t['historic:period']||t.period||(extra.site?T('20. yüzyıl','20th century'):'')||(c?T(c+'. yüzyıl','Century '+c):'')],
 [T('Hükümdar dönemi','Reign'),t.ruler||t.dynasty||(!p.foreign&&yr>=1453&&yr<=1922?deriveOttomanRulerByYear(yr):'')],
 supplement(T('Mimari üslup','Architectural style'),'style',w.style||t.architectural_style||t['building:style']||t.style||info81?.style),
 [T('Din / mezhep','Religion / denomination'),[t.religion==='muslim'?T('İslam','Islam'):t.religion,t.denomination==='sunni'?T('Sünni','Sunni'):t.denomination].filter(Boolean).join(' · ')],
 [T('İşletici / vakıf','Operator'),w.operator||t.operator||t.owner],
 supplement(T('Restorasyon','Restoration'),'renovation',t.renovated||t.restoration_date||t['ref:restoration']),
 [T('Önceki kullanım','Former use'),p.convertedFrom?.previous],
 [T('İlçe / şehir','District / city'),[t['addr:district']||pin?.district||ke?.district||district70,t['addr:city']||ke?.city||city70||(pin?'İstanbul':'')].filter(Boolean).join(', ')],
 [T('Mahalle','Neighborhood'),t['addr:neighbourhood']||t['addr:suburb']||pin?.neighborhood||ke?.area||(extra.site?'Reşitpaşa':extra.area)],
 [T('Adres','Address'),t['addr:full']||[t['addr:street'],t['addr:housenumber'],t['addr:postcode']].filter(Boolean).join(' ')||pin?.address||directory?.address||(extra.site?'Posta Yolu Caddesi No. 12':'')],
 [T('Koordinatlar','Coordinates'),coords(p)],
 [T('Erişilebilirlik','Wheelchair access'),({yes:T('Uygun','Yes'),no:T('Uygun değil','No'),limited:T('Sınırlı','Limited'),designated:T('Özel olarak ayrılmış','Designated')})[t.wheelchair]||t.wheelchair],
 [Live67.allowed(p)?'OSM':T('Envanter','Inventory'),dbKey(p)],['Wikidata',t.wikidata]];
 const wurl=wikiLink(p),refs=references91(original,record,local,live);
 return `${UX120.facility(original)}${Plus200.inscription(original)}${dataRows(rows)}

 <div class="profile89" role="status">${notice}</div>
 ${profile100(original,state)}
 ${rows.some(([,v,ref])=>v&&ref)?'<small class="muted">'+T('Bilgi kutularından derlendi · ','Compiled from infoboxes · ')+link('https://creativecommons.org/licenses/by-sa/4.0/','CC BY-SA 4.0')+'</small>':''}
 ${provincial?'<div class="refs91">'+provincial.ref+'</div>':''}
 ${Turkey20.suggestion103(original)&&!Turkey20.update142(original.type[0]+original.id)?.peer?'<div class="refs91">'+link('https://hocaapp.com/acik-veri/',T('Ad önerisi · OSM, Hoca AI · 16.10.2026','Name suggestion · OSM, Hoca AI · 16 Oct 2026')+' ↗')+'</div>':''}
 ${refs.html}
 ${p.photos[0]||p.aux?'':drawing(p)}
 ${Profile69.sources(p,live,refs.showKE)}
 ${Selected67.status(original)}
 ${typeof streetPanel65==="function"?streetPanel65(p):""}
 ${t['name:ar']?`<p class="arabic" dir="rtl" lang="ar">${esc(t['name:ar'])}</p>`:''}
 ${directory?'<p class="muted">'+T('Rehber kaynağı','Directory source')+' · Camiler.org</p>':''}${revisions.map(id=>link('https://tr.wikipedia.org/w/index.php?oldid='+id,T('Künye kaynağı · Vikipedi','Profile source · Wikipedia'),'subaction')).join('')}${Local71.notes(extra)}<p class="muted">${T('Tarihler farklı yapım evrelerine ait olabilir. Kaynaklarda doğrulanamayan bilgiler boş bırakılır.','Dates may refer to different phases of construction. Unverified details are omitted.')}</p>
 ${wurl?`<div id="excerpt"></div>${link(wurl,T('Wikipedia’da oku','Read on Wikipedia'),'subaction')}`:''}
 ${Live67.allowed(p)?action('lookup','search',T('Ad ve kaynak ara','Look up name and sources')):Turkey20.badge(p)}<div id="resolve"></div>`
}
async function wikiRead(p){
 const target=$('#excerpt'),url=wikiLink(p);if(!target||!url)return;
 try{
 const r=await fetch(url.replace('/wiki/','/api/rest_v1/page/summary/'),{signal:AbortSignal.timeout(4200)});
 if(!r.ok)return;let j=await r.json();
 if(!target.isConnected||!j.extract||j.type==='disambiguation'||p.tags.wikidata&&j.wikibase_item&&p.tags.wikidata!==j.wikibase_item)return;
 target.innerHTML='<p>'+esc(j.extract.split(/(?<=\.)\s+/).slice(0,2).join(' '))+'</p><p class="muted">'+link(url,'Wikipedia')+' · '+link('https://creativecommons.org/licenses/by-sa/4.0/','CC BY-SA 4.0')+'</p>'
 }catch{}
}
async function lookup(p){
 const target=$('#resolve'),url='https://www.openstreetmap.org/'+p.type+'/'+p.id;
 target.innerHTML='<p class="muted">'+T('OSM kaydı okunuyor…','Reading OSM record…')+'</p>';
 try{
 const r=await fetch(`https://api.openstreetmap.org/api/0.6/${p.type}/${p.id}.json`,{signal:AbortSignal.timeout(6500)});
 const t=(await r.json()).elements[0].tags;
 target.innerHTML=dataRows([['OSM',t.name||t['name:tr']||T('Ad alanı boş','Unnamed')],['Wikidata',t.wikidata],['Wikipedia',t.wikipedia]])+link(url,T('Güncel kaydı incele','Inspect current record'),'subaction')
 }catch{target.innerHTML=link(url,T('Adı OpenStreetMap’te kontrol et','Check name on OpenStreetMap'),'subaction')}
}
function explain(p){
 const m=getManualAxisRecord(p),inside=getInteriorAxis(p),p2=n=>n==null?null:n.toFixed(2).replace('.',T(',','.'))+'°';
 return `<details class="explain"><summary>${T('Hesaplama ve veri kalitesi','Method and data quality')}</summary>${dataRows([
 [T('Yöntem','Method'),p.liveLabel?T('Ağırlıklı eksen ortalaması','Weighted axial mean'):T('Yapı geometrisi','Footprint estimate')],
 [qLabel(),p2(p.q)],[T('Ham bina ekseni','Raw building axis'),p2(p.baseAxis)],[T('Eski model · 5°','Previous model · 5°'),p2(p.legacy)],[T('Önceki iç ölçüm','Legacy reading'),p2(inside)],[T('Elle çizilen eksen','Drawn axis'),p2(m?.axis)],[T('Son eksen','Combined axis'),p2(p.axis)],[diffLabel(),p2(p.delta)],
 [T('Kanıt sayısı','Evidence count'),p.fusion.candidates],[T('Saf ölçümleri','Row measurements'),archiveFor(p).length],[T('Kaynak uyumu','Axis agreement'),p.fusion.candidates>1?Math.round(100*p.fusion.reliability)+'%':T('Tek kaynak','Single source')],
 [T('Model puanı','Model score'),p.confidence+'/100'],
 [T('Geometri karmaşıklığı','Shape complexity'),p.geomComplexity==null?'—':Math.round(p.geomComplexity*100)+'%'],
 [T('Dönüşüm ipucu','Former use clue'),p.convertedFrom?.evidence],
 [T('Çizim kontrolü','Drawing check'),m?moderationLabel(m):null],
 [T('Kontrol notları','Check notes'),m?.moderation?.reasons?.join(' · ')]
 ])}<p class="muted">${method()} ${T('Eski model, kenarları 5° aralıklarla gruplar. Model puanı veri kalitesi için sezgisel bir göstergedir. Saha doğrulaması gerekir.','The former algorithm grouped edges into 5° bins. The heuristic model score indicates data quality. Field verification is necessary.')}</p></details>`
}
const axisFacing=p=>Optics.wrap(p.q+sign(p));
function reviewLink48(p){
 return (typeof Auto56==='undefined'?'':'<div data-auto56></div>')+(typeof Photos54==='undefined'?'':Photos54.badge(p))+(typeof Review46==='undefined'||!p.type?'':Review46.badge(p))
}
// The footprint is an undirected axis. A verified prayer bearing is directed.
function directions92(p){
 const e=resultFor(p),s=Selected67.state(p);
 const turn=Number.isFinite(p.axis)&&Number.isFinite(p.q)?Optics.ax(p.q-p.axis):null;
 const outer=turn==null?null:Math.abs(turn);
 const rotation=outer==null||outer<.05||outer>=89.95?'':turn>0?T('saat yönünde','clockwise'):T('saat yönünün tersine','counterclockwise');
 const measured=Number.isFinite(e.axis);
 const row=(label,value)=>'<div><span>'+label+'</span><b>'+value+'</b></div>';
 const note=measured?T('Ölçüm aralığı','Measurement range')+' '+format(e.low)+' – '+format(e.high):
  e.kind==='conflict'?T('Kayıtlar çelişiyor. İç yön gösterilmiyor.','Readings conflict. Interior bearing hidden.'):
  e.reason==='single'?T('İkinci bir çekim günü gerekli.','A second capture day is required.'):
  e.kind==='unknown'?T('Ölçüm güvenilir bir yön için yetersiz.','Insufficient evidence for a bearing.'):
  T('İbadet yönü için saha ölçümü veya bağımsız kuzey referanslı fotoğraflar gerekli.','Use a field reading or photos with an independent north reference.');
 return '<section class="directions92"><h3>'+T('Bina ve ibadet yönü','Building and prayer direction')+'</h3>'+
  row(T('Bina ekseni ↔ kıble','Building axis vs. qibla'),outer==null?'—':format(outer))+
  (rotation?'<small class="turn93">'+T('Eksenden kıbleye','From axis to qibla')+' · '+rotation+'</small>':'')+
  row(T('Ölçülen ibadet yönü','Measured prayer bearing'),measured?format(e.axis)+' ±'+format(e.width):'—')+
  row(T('İbadet yönü ↔ kıble','Prayer bearing vs. qibla'),measured?format(e.gap):'—')+
  (measured&&outer!=null?row(T('İbadet yönü ↔ bina ekseni','Prayer bearing vs. building axis'),format(Math.abs(Optics.ax(e.axis-p.axis)))):'')+
  '<p>'+note+'</p></section><div id="auto92">'+auto92(s)+'</div>'
}
function auto92(s){
 if(!s)return '';
 const a=s.analysis;
 if(!a)return s.computing?'<p class="muted">'+T('Saf çizgileri aranıyor…','Detecting rows…')+'</p>':'';
 const frames=s.samples,stats=Multi77.coverage(frames);
 const list=frames.map((frame,i)=>{
  const date=/^\d{4}-\d\d-\d\d$/.test(frame.o.date)?frame.o.date:'';
  const info=[T('Kare ','Frame ')+(i+1),date,frame.archived?T('Arşiv çizgileri','Archived lines'):T('Otomatik','Automatic')].filter(Boolean).join(' · ');
  const content='<span><b>'+info+'</b><small>'+frame.rows.length+' '+T('çizgi','lines')+' · '+Multi77.describe(frame)+'</small></span>';
  return s.p.aux||s.p.unknown?'<li>'+content+'</li>':'<li>'+el(frame===a?'preview67':'preview67:'+i,content+ic('next',16),'inspect93')+'</li>'
 }).join('');
 return '<section class="directions92 photo92"><h3>'+T('Fotoğraf analizi','Photo analysis')+'</h3><p>'+
  Multi77.summary(frames,Locale52.current)+'</p><ol class="frames93">'+list+'</ol><p>'+
  T('Saf–duvar açısı','Row-to-wall angle')+' · '+stats.fits+'/'+frames.length+' '+T('kare','frames')+
  (stats.fits?' · '+stats.groups+' '+T('tarihli çekim grubu','dated capture groups'):'')+'</p><p>'+
  T('Fotoğraftaki çizgiler tek başına kuzeyi göstermez.','Image lines alone cannot establish north.')+'</p></section>'
}
function credit121(o){
 if(!o.bundled102||!o.by||!o.url||!o.link||!o.license)return credits(o);
 return '<figcaption class="credit121">'+link(o.url,esc(o.by)+' ↗')+link(o.link,esc(o.license))+'<small>Commons · WebP</small></figcaption>'
}
function exterior101(p){
 const items=Selected67.display(p);
 const current=card.querySelector('img.facade19');
 const src=current?.dataset.origin67||current?.getAttribute('src');
 const o=items.find(x=>x.img===src)||items[0];
 if(!o)return Selected67.photoSource(p)||'';
 const url=src===o.img&&current.dataset.origin67?current.getAttribute('src'):o.img;
 const text=o.inside121?T('İç mekân adayı','Possible interior'):o.street68?T('Sokak görüntüsü · aday','Street view · candidate'):o.candidate69?T('Dış cephe adayı','Possible exterior'):T('Dış görünüm','Exterior');
 return '<figure class="exterior101"><button data-a="zoom101" aria-expanded="false" aria-label="'+T('Fotoğraf boyutunu değiştir','Toggle photo size')+'"><img alt="'+esc(Locale52.label(p))+'" referrerpolicy="no-referrer" src="'+esc(url)+'"><span>'+text+' · ⤢</span></button>'+credit121(o)+'</figure>'
}
function refresh101(p){
 const node=dlg.querySelector('#outside101');
 if(!node||p!==selectedPlace())return;
 const state=Selected67.state(p),inside=state?.inside121;
 const ok=inside&&Selected67.national(p)?.q===inside.q;
 const ext=exterior101(p),both=ok&&ext.includes('<figure')&&!ext.includes(inside.img);
 const html=ext+(both?'<figure class="exterior101 inside121"><button data-a="zoom101" aria-expanded="false" aria-label="'+T('İç mekânı büyüt','Enlarge interior')+'"><img loading="lazy" src="'+esc(inside.img)+'" alt="'+T('İç mekân','Interior')+'"><span>'+T('İç mekân adayı','Possible interior')+' · ⤢</span></button>'+credit121(inside)+'</figure>':'');
 node.classList.toggle('pair121',!!both);
 if(node.dataset.last===html)return;
 node.dataset.last=html;node.innerHTML=html;Extend250.gallery(node,p);
 const second=node.querySelector('.inside121 img');if(second)second.onerror=()=>{second.closest('figure').remove();node.classList.remove('pair121')};
 const img=node.querySelector('img');
 if(!img)return;
 img.onerror=()=>{
  if(!img.isConnected||p!==selectedPlace())return;
  const alt=!img.dataset.tried&&Evidence9.alternate75(img.getAttribute('src'));
  if(alt){img.dataset.tried='1';img.src=alt;return}
  node.innerHTML=Selected67.photoSource(p)||'';
  const entry=Selected67.display(p).find(o=>o.img===img.getAttribute('src'));
  if(entry)Selected67.failure(p,entry.img);
 }
}
function analysisView(p){
 if(p.unknown||Live67.secondary(p))return directions92(p)+action('tab:1','building',T('Künyeyi aç','View profile'));
 if(!p.aux&&!Number.isFinite(p.axis))return directions92(p)+labAction()+sourcesView(p);
 if(p.aux)return Turkey20.badge(p)+reviewLink48(p)+drawing(p)+'<p>'+auxMessage()+'</p>'+sourcesView(p);
 return `${Turkey20.badge(p)}${drawing(p)}<div class="planlegend"><span><i></i>${qLabel()}</span><span style="color:${statusColor(p)}"><i></i>${p.liveLabel?T('Son eksen','Combined axis'):bLabel()}</span></div>
 <div class="detailgrid">${[[qLabel(),p.q],[p.liveLabel?T('Son eksen','Combined axis'):bLabel(),p.axis],[T('Bina farkı','Building gap'),p.delta]].map(([t,v],i)=>'<div><span>'+t+'</span><strong style="color:'+(i===2?statusColor(p):'inherit')+'">'+format(v)+'</strong></div>').join('')}</div>
 ${Math.abs(axisFacing(p)-p.axis)>90?`<p class="muted">${T('Çift yönlü eksenin kıbleye yakın ucu','End of the axis facing the qibla')} · ${format(axisFacing(p))}</p>`:''}
 <div class="split"><span class="inside ${valid(p)?'':'out'}">${statusName(p)} · ±${tol}°</span><span class="muted">${T('Kabe’ye','To Kaaba')} ${p.km.toLocaleString(T('tr','en'))} km</span></div>
 <p class="muted"><b>${p.delta<.05?T('Eksenler örtüşüyor.','The axes align.'):T('Kesikli eksen kıblanın '+format(p.delta)+' '+(sign(p)<0?'solunda.':'sağında.'),'The dashed axis is '+format(p.delta)+' to the '+direction(p)+' of the qibla.')}</b> ${caveat()}</p>
 ${directions92(p)}${reviewLink48(p)}${p.aux?"":labAction()}<div class="twins">${orbitUI.supported(selected)?action('cut5','layers',T('Çatıyı aç','Open roof')):action('three','layers',T('3B görünüm','3D view'))}${action('compare','compare',T('Karşılaştır','Compare'))}</div>
 ${explain(p)}`
}
function sourcesView(p){
 return `<p class="muted">${p.foreign?'OpenStreetMap':p.snapshot?T('16 Kasım 2026 · İstanbul OSM arşivi','16 Nov 2026 · Istanbul OSM archive'):T('İstanbul pilotu · OSM ve OpenFreeMap','Istanbul pilot · OSM and OpenFreeMap')}</p>
 ${dataRows([[Live67.allowed(p)?'OSM':T('Envanter','Inventory'),dbKey(p)],[T('Koordinatlar','Coordinates'),coords(p)]])}
 <div class="twins">${action('recenter','center',T('Haritada göster','Show on map'))}${action('copycoords','copy',T('Koordinatları al','Copy location'))}</div>
 ${recordLinks(p)}
 <details class="explain"><summary>${T('OSM etiketleri','OSM tags')} · ${Object.keys(p.tags).length}</summary>${dataRows(Object.entries(p.tags))}</details>
 ${action('export-one','share',T('Kaydı indir · JSON','Download record · JSON'))}
 <a class="subaction" download href="data/istanbul-mosques-20261116.json">${T('İstanbul arşivi · 487 kayıt','Istanbul archive · 487 records')}</a>
 <p class="muted">${link('https://www.openstreetmap.org/copyright','© OpenStreetMap contributors · ODbL')} · ${link('https://www.wikidata.org/','Wikidata · CC0')}</p>`
}


let section=0,guidePoints=[];
const moderationLabel=m=>({accepted:T('Hesaba katıldı','Included'),pending:T('İnceleme bekliyor','Pending'),rejected:T('Hesap dışında','Excluded')})[m.moderation.status];
function evidenceView(p){
 if(p.aux)return reviewLink48(p)+'<p>'+auxMessage()+'</p>';
 const list=getInteriorEvidenceList(p),m=getManualAxisRecord(p);
 return `${reviewLink48(p)}${labAction()}${summaryLine(p)}<div class="gallery">${p.interior.map(o=>shot(o,p)).join('')}</div>
 ${link('https://commons.wikimedia.org/wiki/Special:MediaSearch?type=image&search='+encodeURIComponent((p.wiki?.en||p.n)+' interior '+(p.foreign?p.d||p.cc||'':'Istanbul')),T('Commons’ta iç mekan görselleri','Find interior photos on Commons'),'subaction')}
 ${list.length?'<h3>'+T('Önceki gözlemler','Legacy observations')+'</h3><p class="muted">'+T('Eski modelin kayıtları yeni saf ölçümünden ayrı tutulur.','Legacy observations are kept separately.')+'</p>':''}
 ${list.map((e,i)=>`<div class="savedobs"><div><b>${format(e.axis)} · ${Math.round(100*e.confidence)}%</b> ${link(e.sourceUrl,T('Kaynak','Source'))}<p>${esc(e.note)}</p></div>${ib('removeobs:'+i,'x',T('Kaydı sil','Delete entry'))}</div>`).join('')}
 <h3>${T('Elle eksen belirleme','Manual axis')}</h3>
 ${m?`<div class="savedobs"><div>${format(m.axis)} · ${moderationLabel(m)}</div>${ib('removeman','x',T('Çizimi sil','Delete axis'))}</div>`:''}
 ${action('draw','angle',T('Planda eksen çiz','Draw axis on plan'))}`
}
function threeView(p){
 return `<div id="three"></div><div class="planlegend"><span><i></i>${qLabel()}</span><span style="color:${statusColor(p)}"><i></i>${bLabel()}</span></div>
 <label for="yaw">${T('Yapıyı döndür','Rotate model')}</label><input id="yaw" type="range" min="-180" max="180" value="0">
 <label for="pitch">${T('Bakış açısı','View angle')}</label><input id="pitch" type="range" min="15" max="86" value="37">
 <p class="muted">${T('Yapı izi üzerinden üretilen şematik hacim. Yükseklik temsilidir.','A schematic volume based on the footprint. Height is illustrative.')}</p>
 ${action('tab:0','compass',T('Analize dön','Back to analysis'))}`
}
function renderThree(p){
 const yaw=+$('#yaw').value*rad,pitch=+$('#pitch').value*rad;
 const project=([x,y,z=0])=>[x*Math.cos(yaw)-y*Math.sin(yaw),(y*Math.cos(yaw)+x*Math.sin(yaw))*Math.sin(pitch)-z*Math.cos(pitch)+9];
 const pt=v=>svgPoint(project(v)),shape=p.outline.slice(1,-1).trim().split(' ').map(a=>a.split(',').map(Number));
 if(shape.at(-1).join()!==shape[0].join())shape.push(shape[0]);
 let walls=shape.slice(1).map((v,i)=>{const u=shape[i],z=(project(v)[1]+project(u)[1])/2;
 return [z,`<path d="M${pt(v)}L${pt(u)}L${pt([...u,26])}L${pt([...v,26])}Z" fill="hsl(218,8%,${Math.round(62+16*Math.cos(Math.atan2(v[1]-u[1],v[0]-u[0])+yaw))}%)" stroke="#737887" stroke-width=".35"/>`]});
 $('#three').innerHTML=`<svg viewBox="-127 -104 254 208" role="img" aria-label="3D">
 <g transform="translate(0 9) scale(1 ${Math.sin(pitch)}) rotate(${+$('#yaw').value})"><circle r="91" fill="none" stroke="#979daa" stroke-width=".7"/><path d="M-90 0H90M0 -90V90" stroke="#9196a1" stroke-dasharray="3 3" stroke-width=".6"/></g>
 ${walls.sort((a,b)=>a[0]-b[0]).map(w=>w[1]).join('')}
 <path d="M${shape.map(v=>pt([...v,26])).join('L')}Z" fill="#f6f7f9" stroke="#777e8b" stroke-width=".85"/>
 <g transform="translate(0 ${9-26*Math.cos(pitch)}) scale(1 ${Math.sin(pitch)}) rotate(${+$('#yaw').value})">${sector(p,84,true)}<path d="M0 0V-93" transform="rotate(${p.q})" stroke="currentColor" stroke-width="2.4"/></g>
 <text x="${project([0,-99])[0]}" y="${project([0,-99])[1]}" text-anchor="middle" fill="currentColor" font-weight="700" font-size="9">${T('K','N')}</text></svg>`
}
function drawView(p){
 return `<h3>${T('Yapı izinde iki nokta seç','Select two points on the footprint')}</h3>
 <p id="guide" class="muted">${T('Kuzey yukarıda. Yapının baktığı eksen boyunca iki noktaya dokun.','North is up. Tap two points along the building axis.')}</p>
 <div class="drawmap"><svg id="trace" viewBox="-80 -80 160 160"><path d="${p.outline}" fill="currentColor" fill-opacity=".14" stroke="currentColor" stroke-width="1"/><text x="0" y="-70" text-anchor="middle" font-size="8" fill="currentColor">${T('K','N')}</text><g id="tracepts"></g></svg></div>
 <div class="twins">${action('draw','x',T('Sıfırla','Reset'))}${action('acceptdraw','check',T('Çizimi kaydet','Save axis'))}</div><p class="muted">${T('Çizim mevcut eksen ve iç mekan kanıtlarıyla karşılaştırılır. Sonuç yalnızca bu cihazda saklanır.','The axis is checked against existing data and saved on this device only.')}</p>`
}
function pickedAngle(){let [[a,b],[x,y]]=guidePoints;return toAxis180(Math.atan2(x-a,b-y)/rad)}
function traceInput(e){
 let svg=$('#trace'),pt=svg.createSVGPoint();pt.x=e.clientX;pt.y=e.clientY;pt=pt.matrixTransform(svg.getScreenCTM().inverse());
 if(guidePoints.length===2)guidePoints=[];
 if(guidePoints.length&&Math.hypot(pt.x-guidePoints[0][0],pt.y-guidePoints[0][1])<4)return;
 guidePoints.push([pt.x,pt.y]);
 $('#tracepts').innerHTML=`<path d="M${guidePoints.map(svgPoint).join(' L')}" stroke="#ff5541" stroke-width="1.8"/>`+guidePoints.map(([x,y])=>`<circle cx="${x}" cy="${y}" r="3.4" fill="#ff5541" stroke="white" stroke-width="1.2"/>`).join('');
 $('#guide').textContent=guidePoints.length===1?T('İkinci noktayı seç.','Select the second point.'):T('Çizilen eksen ','Drawn axis ')+format(pickedAngle());
 $('[data-a=acceptdraw]').disabled=guidePoints.length!==2
}
function showDetail(n=0){
 const p=selectedPlace(),simple=Live67.secondary(p)||p.unknown;if(simple&&n>1)n=1;section=n;modal='detail';hideMenus();
 dlg.classList.add('review');
 const tabs=[T('Analiz','Analysis'),T('Künye','Profile'),T('Kanıtlar','Evidence'),T('Kaynaklar','Sources')];
 dlg.innerHTML=`<div class="rev-head"><div class="split"><div class="eyebrow">${ic('location',15)}${esc(loc5(p))}</div><button type="button" class="map263" data-a="close">${ic('map',16)}${T('Haritaya dön','Back to map')}</button>${ib('close','x',T('Kapat','Close'))}</div><h2>${esc(Locale52.label(p))}</h2><nav>${tabs.map((t,i)=>simple&&i>1?'':el('tab:'+i,t,i===(n===4?0:n===5?2:n)?'on':'')).join('')}</nav></div>
 <div class="rev-main">${n===0?'<div id="outside101"></div>'+Plus200.detail(p):n===1?'<div class="profileGrid121"><button type="button" class="jump257">'+T('Künye bilgilerine geç ↓','Skip to profile ↓')+'</button><div id="outside101"></div><div><div data-local121></div><div class="profileActions128">'+el('correct120',T('Bilgi veya fotoğraf öner','Suggest information or a photo'),'manual120')+el('scan128',T('Kitabe oku','Read inscription'),'manual120')+'</div><div class="factsBody121" tabindex="-1">':''}${[analysisView,facts,evidenceView,sourcesView,threeView,drawView][n](p)}${n===1?'</div></div></div>':''}</div>`;
 if(!dlg.open)dlg.showModal();dlg.scrollTop=0;
 if(n===1)dlg.querySelector('.jump257').onclick=()=>{
  const target=dlg.querySelector('.factsBody121');
  target.focus({preventScroll:true});target.scrollIntoView({block:'start'})
 };
 if(n===0||n===1)refresh101(p);
 if(n===1){
  Enrich121.hydrate(p);
  const node=dlg.querySelector('.factsBody121');
  UX120.load().then(ok=>{if(ok&&node?.isConnected&&p===selectedPlace())node.innerHTML=facts(p)})
 }
 if(typeof Auto56!=='undefined')Auto56.detail(p,dlg.querySelector('[data-auto56]'));
 if(n===1&&Selected67.state(p)?.auto&&!Selected67.state(p)?.pending)wikiRead(Selected67.view(p));
 if(n===4){renderThree(p);$('#yaw').oninput=$('#pitch').oninput=()=>renderThree(p)}
 if(n===5){guidePoints=[];$('#trace').onclick=traceInput;$('[data-a=acceptdraw]').disabled=true}
}
function commitEvidence(p){
 write('interior-v1',interiorDB);write('manual-axis-v1',manualAxisDB);revise(p);cardUI();paint();showDetail(2);
 const m=$('.rev-main');m.scrollTop=m.scrollHeight;
}
function exportRecord(p){
 const out={name:p.n,osm:dbKey(p),lat:p.lat,lng:p.lng,source:'OpenStreetMap contributors, ODbL',tags:p.tags,geometry:p.poly,outline:p.outline,atlasAxis:p.baseAxis,legacyAxis:p.legacy,combinedAxis:p.aux?null:p.axis,qibla:p.q,deviation:p.aux?null:p.delta,tolerance:tol,interior:getInteriorEvidenceList(p),rows:archiveFor(p),rowResult:resultFor(p),manual:getManualAxisRecord(p),quality:p.confidence};
 const anchor=document.createElement('a');anchor.href=URL.createObjectURL(new Blob([JSON.stringify(out,null,2)],{type:'application/json'}));anchor.download='qible-'+p.id+'.json';anchor.click();setTimeout(()=>URL.revokeObjectURL(anchor.href),5000)
}
document.addEventListener('click',async e=>{
 const b=e.target.closest('[data-a]');if(!b)return;
 const [a,id]=b.dataset.a.split(':'),p=selectedPlace(),k=dbKey(p);
 if(a==='tab')showDetail(+id);
 if(a==='three')showDetail(4);
 if(a==='lookup')lookup(p);
 if(a==='draw')showDetail(5);
 if(a==='acceptdraw'&&guidePoints.length===2){
 const axis=pickedAngle();manualAxisDB[k]={axis,source:'map-2point',ts:Date.now(),moderation:aiModerateManualAxis(p,axis)};commitEvidence(p)
 }
 if(a==='removeobs'){interiorDB[k].splice(+id,1);commitEvidence(p)}
 if(a==='removeman'){delete manualAxisDB[k];commitEvidence(p)}
 if(a==='export-one')exportRecord(p);
 if(a==='recenter')moveTo(selected,false);
 if(a==='copycoords'){
 try{await navigator.clipboard.writeText(coords(p));b.textContent=T('Kopyalandı','Copied')}catch{b.outerHTML='<input readonly class="copy" value="'+coords(p)+'">';$('.copy').select()}
 }
});
dlg.addEventListener('close',()=>{if(!dlg.open)dlg.classList.remove('review')});
