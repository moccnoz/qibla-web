// Ordinal evidence levels. A building's deviation never determines its level.
const Trust33=(()=>{
 const validPoint=p=>Number.isFinite(p.lat)&&Math.abs(p.lat)<=90&&Number.isFinite(p.lng)&&Math.abs(p.lng)<=180;
 function evaluate(p,rows,tolerance,today=new Date().toLocaleDateString('sv-SE',{timeZone:'Europe/Istanbul'})){
  const located=validPoint(p)&&!p.city&&!['point','city'].includes(p.type)&&p.tags?.['tower:type']!=='minaret';
  const building=located&&!p.aux&&Number.isFinite(p.baseAxis);
  const base={level:located?(building?2:1):0,building,located,groups:0,reason:'empty',field:false,photo:false};
  if(!located||!rows.length||!Number.isFinite(p.q))return base;
  const checked=rows.map(Optics.check22).filter(r=>!r.relative92);
  if(!checked.length)return {...base,reason:'reference'};
  const bad=checked.some(r=>{
   if(!r||!r.confirmed||r.unstable||!/^\d{4}-\d\d-\d\d$/.test(r.date)||r.date>today)return true;
   const day=new Date(r.date+'T00:00:00Z');
   if(!Number.isFinite(day.getTime())||day.toISOString().slice(0,10)!==r.date)return true;
   if(r.lines)return !r.lines.length;
   return !Number.isFinite(r.direct)||r.direct<0||r.direct>=360||Math.abs(Optics.diff(r.axis,r.direct-(r.row?90:0)+(r.flip?180:0)))>.1
  });
  if(bad)return {...base,reason:'invalid'};
  const r=Optics.combine(checked,p.q,tolerance);
  if(!Number.isFinite(r.axis))return {...base,groups:r.groups,reason:r.reason};
  const groups=Optics.groups(checked);
  const field=checked.some(x=>!x.lines),photo=checked.some(x=>x.lines);
  const cross=groups.some((g,i)=>g.some(x=>!x.lines)&&groups.some((h,j)=>i!==j&&h.some(x=>x.lines)));
  return {...base,level:cross?4:3,groups:r.groups,field,photo,reason:r.reason,reading:r}
 }
 const grade=p=>evaluate(p,archiveFor(p),tol);
 const label=g=>g.reason==='conflict'?T('Ölçümler çelişiyor','Conflicting readings'):
  [T('Harita noktası','Map point'),T('Konum','Location'),T('Bina ekseni','Building axis'),g.field?T('Saha kaydı','Field record'):T('Saf ölçümleri','Row readings'),T('Saha ve fotoğraf','Field and photo')][g.level];
 const bars=g=>'<span class="bars33" aria-hidden="true">'+[1,2,3,4].map(i=>'<i class="'+(i<=g.level?'on':'')+'"></i>').join('')+'</span>';
 function badge(p){
  const g=grade(p);
  if(!g.located)return '';
  return '<button data-a="v33:trust" class="trust33'+(g.reason==='conflict'?' warn33':'')+'">'+bars(g)+'<b>'+T('Kanıt','Evidence')+' '+g.level+'/4</b><span>'+label(g)+'</span>'+ic('next',14)+'</button>'
 }
 return {evaluate,grade,badge,bars,label,validPoint}
})();
