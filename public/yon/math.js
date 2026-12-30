'use strict';
// WGS84 coordinates, great-circle initial bearings, clockwise from true north.
const Direction120=(()=>{
 const d=Math.PI/180,{sin,cos,atan2,hypot}=Math;
 const wrap=x=>(x%360+360)%360,turn=(a,b)=>wrap(a-b+180)-180;
 function vector([y,x],[v,u]){
  const a=y*d,b=v*d,l=(u-x)*d;
  const e=sin(l)*cos(b),n=cos(a)*sin(b)-sin(a)*cos(b)*cos(l);
  return {bearing:hypot(e,n)<1e-10?null:wrap(atan2(e,n)/d),meters:6371000*atan2(hypot(e,n),sin(a)*sin(b)+cos(a)*cos(b)*cos(l))}
 }
 // NOAA General Solar Position Calculations. UTC throughout.
 function sun([lat,lng],time){
  const year=time.getUTCFullYear(),jan=Date.UTC(year,0,1);
  const g=2*Math.PI*(time-jan-43200000)/(Date.UTC(year+1,0,1)-jan);
  const eq=229.18*(.000075+.001868*cos(g)-.032077*sin(g)-.014615*cos(2*g)-.040849*sin(2*g));
  const dec=.006918-.399912*cos(g)+.070257*sin(g)-.006758*cos(2*g)+.000907*sin(2*g)-.002697*cos(3*g)+.00148*sin(3*g);
  const h=((time.getUTCHours()*60+time.getUTCMinutes()+time.getUTCSeconds()/60+eq)/4+lng-180)*d,a=lat*d;
  const elevation=Math.asin(sin(a)*sin(dec)+cos(a)*cos(dec)*cos(h))/d;
  return {elevation,shadow:wrap(atan2(sin(h),cos(h)*sin(a)-Math.tan(dec)*cos(a))/d)}
 }
 return {vector,turn,sun}
})();
if(typeof module==='object')module.exports=Direction120;
