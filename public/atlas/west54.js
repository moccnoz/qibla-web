// Source comparisons are review only. Do not add candidate coordinates to the map.
const West54=(()=>{
 const title=()=>T('Fransa, Almanya ve ABD','France, Germany & USA');
 const cases=[
  ['FR','Mosquée Arrahma','Cholet · 7 rue Jean XXIII','way/83470293','Q96574247','https://mosquee-cholet.fr/contact/','type'],
  ['DE','Nippes Yeni Camii','Köln · Neusser Straße 225–227','relation/4249080','','https://moscheeindernaehe.de/en/mosque/cologne/nippes-yeni-camii','directory'],
  ['US','Islamic Center of Union County','Union, NJ · 2372 Morris Avenue','way/833349322','Q98027712','https://www.icucnj.com/contact','pair'],
  ['US','Islamic Foundation','Villa Park, IL · 300 W Highridge Road','way/1465687111','Q6082452','https://www.islamicfoundation.org/contact','pair'],
  ['US','Arabic Jumaa Mosque','Allston, MA','way/29930238','Q4733289','','conflict']
 ];
 const source=(href,name)=>'<a href="'+href+'" rel="noopener noreferrer" target="_blank">'+esc(name)+' ↗</a>';
 function show(panel){
  const host=panel(title(),'<div class="asia53"><p>'+T('26 Aralık 2026 · Harita envanteri ve ek tarama. Adaylar toplamlara dahil edilmez.','26 Dec 2026 · Map inventory and additional scan. Candidates are excluded from totals.')+'</p><nav>'+['FR','DE','US'].map(cc=>'<button data-code="'+cc+'">'+esc((english?en5:tr5).of(cc))+'</button>').join('')+'</nav><div class="items53"></div></div>');
  const body=host.querySelector('.items53'),buttons=host.querySelectorAll('[data-code]');
  const number=n=>n.toLocaleString(Locale52.current);
  const text={
   pair:T('İki kaynaktaki ad uyumlu. Konum ve erişim kontrolü bekliyor.','Names agree. Position and access pending review.'),
   directory:T('Bina türü ile kullanım etiketi farklı. Dizin kaydı mevcut, yerel teyit gerekli.','Building type differs from use. Directory entry needs local confirmation.'),
   type:T('Bina türü ile güncel kullanım etiketi farklı. Kurumun adres kaydı var.','Building and use tags differ. An organizational address is available.'),
   conflict:T('Wikidata yapı adı Allston Congregational Church. Ortak koordinat güncel kullanımı doğrulamaz.','Wikidata lists Allston Congregational Church. Shared coordinates cannot establish current use.')
  };
  function draw(cc){
   const v=Coverage54.country[cc];
   buttons.forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.code===cc)));
   const list=[[T('Harita kayıtları','Map records'),v.total],[T('Ad alanı boş','Missing name'),v.empty],[T('Ek inceleme','Additional checks'),v.near+v.single+v.pair+v.held],[T('Mevcut noktaya yakın','Near existing record'),v.near],[T('Ayrı tutulan','On hold'),v.held],[T('Wikidata eşleşme adayı','Possible Wikidata match'),v.pair],[T('Ek kaynak bekliyor','Needs another source'),v.single]];
   body.innerHTML=list.map(([k,n])=>'<div class="item33"><span>'+k+'</span><b>'+number(n)+'</b></div>').join('')+
    '<p>'+T('Seçili örnekler · Kaynaklar arasındaki fark','Selected examples · Distance between sources')+'</p>'+
    cases.filter(r=>r[0]===cc).map(([,name,addr,id,q,org,state])=>{
     const r=Coverage54.pairs.find(v=>v[3]===q);
     return '<section><b>'+esc(name)+'</b><small>'+esc(addr)+'</small><p>'+text[state]+'</p>'+
      (r?'<small>OSM ↔ Wikidata · '+number(r[5])+' m</small>':'')+
      source('https://www.openstreetmap.org/'+id,'OSM')+(q?source('https://www.wikidata.org/wiki/'+q,'Wikidata'):'')+
      (org?source(org,state==='directory'?T('Dizin','Directory'):T('Kurum','Organization')):'')+'</section>'
    }).join('')
  }
  for(const b of buttons)b.onclick=()=>draw(b.dataset.code);
  draw('FR')
 }
 return {show,title}
})();
