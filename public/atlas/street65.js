// Public building coordinates only. No GPS, local history or search text.
const Street65=(()=>{
 const rad=Math.PI/180,id=/^[a-f0-9]{8}-(?:[a-f0-9]{4}-){3}[a-f0-9]{12}$/i;
 const valid=(lat,lng)=>Number.isFinite(lat)&&Number.isFinite(lng)&&Math.abs(lat)<85.05&&Math.abs(lng)<=180;
 function ray(lat,lng,p){
  const a=lat*rad,b=p.lat*rad,t=(p.lng-lng)*rad;
  const x=Math.cos(b)*Math.sin(t),y=Math.cos(a)*Math.sin(b)-Math.sin(a)*Math.cos(b)*Math.cos(t);
  return {d:6371008.8*Math.atan2(Math.hypot(x,y),Math.sin(a)*Math.sin(b)+Math.cos(a)*Math.cos(b)*Math.cos(t)),h:(360+Math.atan2(x,y)/rad)%360}
 }
 const diff=(a,b)=>Math.abs((a-b+540)%360-180);
 function bounds(p){
  if(!valid(p.lat,p.lng))throw Error('coordinates');
  const dy=85/111195,dx=dy/Math.cos(p.lat*rad);
  return [p.lng-dx,p.lat-dy,p.lng+dx,p.lat+dy].map(x=>x.toFixed(6)).join(',')
 }
 function rank(p,features){
  if(!valid(p.lat,p.lng))return [];
  const picks=[],ring=p.ring||p.poly?.map(([y,x])=>[x,y]);
  for(const item of features){
   const prop=item?.properties,cam=prop?.['pers:interior_orientation'];
   const [lng,lat]=item?.geometry?.coordinates||[];
   if(!valid(lat,lng)||!id.test(item.id)||!id.test(item.collection)||prop?.['geovisio:status']!=='ready'||prop['geovisio:visibility']!=='anyone'||cam?.field_of_view!==360)continue;
   const license=prop.license,by=prop['geovisio:producer'],date=prop.datetime?.slice(0,10);
   if(!['CC-BY-SA-4.0','etalab-2.0'].includes(license)||!by||!/^\d{4}-\d\d-\d\d$/.test(date)||!Number.isFinite(prop['view:azimuth']))continue;
   const {d,h}=ray(lat,lng,p);
   if(d<9||d>80)continue;
   let span=0;
   if(ring?.length>=4){
    // Reject cameras inside the footprint or too close to frame the full building.
    const offsets=ring.map(([x,y])=>((ray(lat,lng,{lat:y,lng:x}).h-h+540)%360)-180);
    const lo=Math.min(...offsets),hi=Math.max(...offsets);
    if(!(hi<=72&&lo>=-72&&lo<0&&hi>0))continue;
    span=hi-lo;
    if(span<9||span>108)continue
   }
   const cost=(span?Math.abs(span-54):0)+Math.abs(d-32)*.55+(2026-Number(date.slice(0,4)))*2;
   picks.push({id:item.id,seq:item.collection,h:Math.round(h)%360,d:Math.round(d),span:Math.round(span),date,by,license,cost})
  }
  const top=[];
  for(const {cost,...r} of picks.sort((a,b)=>a.cost-b.cost)){
   if(top.every(o=>o.id!==r.id&&diff(r.h,o.h)>32))top.push(r);
   if(top.length===3)break
  }
  return top
 }
 const href=r=>r.viewer+"/#focus=pic&pic="+r.id+"&seq="+r.seq+"&xyz="+r.h+"/9/20";
 const google=p=>'https://www.google.com/maps/@?api=1&map_action=pano&viewpoint='+p.lat.toFixed(6)+'%2C'+p.lng.toFixed(6);
 return {rank,href,google,bounds,ray,valid}
})();
if(typeof module==='object')module.exports=Street65;
function streetPanel65(p){
 if(p.city||p.tags?.access==='private'||p.tags?.['tower:type']==='minaret'||!['way','relation','node'].includes(p.type)||!Street65.valid(p.lat,p.lng))return '';
 const entry=Panoramas65[p.type+':'+p.id];
 const picks=entry&&Street65.ray(p.lat,p.lng,entry).d<25?entry.picks:[];
 if(!picks.length&&p.photos?.length)return '';
 const links=picks.map((r,i)=>link(Street65.href(r),'360° · '+(i+1)+' · '+r.d+' m ↗','street65View')).join('');
 const r=picks[0];
 const credit=r?'<small>Panoramax · '+esc(r.by)+' · '+esc(r.date)+' · '+link(r.license==='etalab-2.0'?'https://alliance.numerique.gouv.fr/licence-ouverte-open-licence/':'https://creativecommons.org/licenses/by-sa/4.0/',esc(r.license))+'</small>':'';
 return '<section class="street65"><strong>'+T('Sokaktan bak','Street view')+'</strong><p>'+T('Bulunduğu sokak açılır. Görüntü tarihi ve kapsama değişebilir.','Opens nearby street imagery. Dates and coverage may vary.')+'</p><div>'+links+link(Street65.google(p),T('Street View’da ara ↗','Find on Street View ↗'),'street65View')+'</div>'+credit+'</section>'
}
