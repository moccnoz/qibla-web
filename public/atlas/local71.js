// Site-specific links are separately reviewed. A photo or registry match never supplies a bearing.
const Local71=(()=>{
 const host='https://kulturenvanteri.com/asset/mihrisah-camii';
 const guide='https://uskudar.bel.tr/userfiles/files/%C4%B0STANBUL%20CAM%C4%B0LER%C4%B0%20C%C4%B0LT%201__compressed.pdf';
 const municipality='https://sariyer.bel.tr/ckuploads/ckfiles/CUMA%20NAMAZI%20KILINMAYACAK%20CAM%C4%B0LER%20L%C4%B0STES%C4%B0_55c6bb96-451b-4138-9785-9002fd00aa08%20%281%29.pdf?time=1590671719816#page=2';
 const m={"keys":["e2185357","w304049514"],"title":"Reşitpaşa Mihrişah Sultan Cami","lat":41.10336,"lng":29.046241,"url":"https://yandex.com.tr/maps/org/resitpasa_mihrisah_sultan_cami/73865000495/"};
 const byId={w304049514:m,e2185357:m};
 const alt={e39607:['way',397794442],e1854682:['way',689588138]};
 const key=p=>p.type[0]+p.id;
 const alias=k=>byId[k]?'Reşitpaşa Mihrişah Sultan Camii Reşit Paşa Camii':'';
 function match(p){
  const ref=byId[key(p)];
  if(!ref||!Live67.eligible(p)||p.tags?.wikidata||!['way','eren'].includes(p.type))return;
  const name=Profile69.normalized(p.n||p.tags?.name);
  if(name&&!['mihrisah','mihrisah sultan','resitpasa mihrisah sultan','resit pasa'].includes(name))return;
  if(Math.hypot((p.lat-ref.lat)*111200,(p.lng-ref.lng)*84000)<27)return ref
 }
 function preview(){return undefined}
 function extra(p,s){
  const h=Fast70.valid(p,s),m=match(p);
  if(!s?.auto||s.r?.mismatch||['private','no'].includes(s.r?.tags?.access))return {};
  return {area:h?.area,book:h?.book||Fast70.directory81(p,s)?.archive,site:m&&!s.r?.tags?.wikidata?m:null}
 }
 function notes(o){
  const a=[];
  if(o.site){
   a.push(link(o.site.url+'gallery/','Yandex Maps ↗'),link(host,'Kültür Envanteri · CC BY-SA 4.0 ↗'),link(municipality,T('Sarıyer Belediyesi · 39. kayıt','Sarıyer Municipality · #39')+' ↗'));
   a.push(link(guide+'#page=564',T('İstanbul Camileri I · s. 564','İstanbul Camileri I · p. 564')+' ↗'))
  }
  if(o.book)a.push(link(guide+'#page='+o.book.page,T('İ. H. Tanışık · İstanbul Camileri I · s. ','İ. H. Tanışık · İstanbul Camileri I · p. ')+o.book.page+' ↗'));
  if(o.area)a.push(link('https://huggingface.co/datasets/erenfazlioglu/turkiyecamiler50k',T('Mahalle · erenfazlioglu','Neighborhood · erenfazlioglu')+' · Apache 2.0 ↗'));
  return a.length?'<div class="refs69 references71">'+a.join('')+'</div>':''
 }
 return {alias,match,preview,extra,notes}
})();
if(typeof module==='object')module.exports=Local71;
