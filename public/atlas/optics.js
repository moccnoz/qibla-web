
// Angles in degrees, clockwise from geographic north. Image coordinates in pixels.
// Intrinsics: rectilinear, centred, square pixels. No assumption that carpet follows wall.
const Optics=(()=>{
 const R=Math.PI/180,wrap=a=>(a%360+360)%360,diff=(a,b)=>wrap(a-b+180)-180,ax=a=>wrap(a+90)%180-90;
 const cross=([x,y,z],[a,b,c])=>[y*c-z*b,z*a-x*c,x*b-y*a];
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),unit=a=>{let n=Math.hypot(...a);if(n<1e-7)throw Error('geometry');return a.map(x=>x/n)};
 const med=a=>{const b=[...a].sort((x,y)=>x-y);return (b[Math.floor((b.length-1)/2)]+b[Math.floor(b.length/2)])/2};
 function project({lines,w,h,f,side=false},dx=0,dy=0){
  const px=f*Math.hypot(w,h)/Math.hypot(36,24);
  const ray=(x,y)=>[(x-w/2-dx)/px,(y-h/2-dy)/px,1];
  const normals=lines.map(([x,y,X,Y])=>unit(cross(ray(x,y),ray(X,Y))));
  if(Math.hypot(...cross(normals[0],normals[1]))<.09)throw Error('vertical');
  let down=unit(cross(normals[0],normals[1]));
  if(down[1]<0)down=down.map(x=>-x);
  if(down[1]<.55)throw Error('vertical');
  const vec=normals.slice(2).map(n=>{const d=cross(n,down);if(Math.hypot(...d)<.045)throw Error('horizon');return unit(d)});
  // Horizontal right axis of the camera. The wall normal has the same
  // signed rotation from camera forward as the wall tangent has from right.
  const right=unit(cross(down,[0,0,1]));
  const wallYaw=ax(Math.atan2(dot(down,cross(right,vec[0])),dot(right,vec[0]))/R);
  const values=vec.slice(1).map(v=>ax(Math.atan2(dot(down,cross(vec[0],v)),dot(vec[0],v))/R+(side?90:0)));
  if(values.length<1)throw Error('missing');
  const pivot=values.reduce((a,b)=>values.reduce((s,v)=>s+Math.abs(ax(v-a))-Math.abs(ax(v-b)),0)>0?b:a);
  const center=ax(pivot+med(values.map(a=>ax(a-pivot))));
  return {delta:center,wallYaw,values,spread:Math.max(...values.map(x=>Math.abs(ax(x-center))))};
 }
 function solve(o){
  const {w,h,f,lines,ref,err}=o;
  if(![w,h,f,ref,err].every(Number.isFinite)||!w||!h||f<12||f>250||ref<0||ref>=360||err<.1||err>90)throw Error('input');
  if(lines.length<4||lines.some(l=>l.length!==4||l.some((x,i)=>!Number.isFinite(x)||x<0||x>(i%2?h:w))))throw Error('missing');
  const sz=Math.max(w,h);
  if(lines.some(([x,y,a,b],i)=>Math.hypot(x-a,y-b)<sz*(i<2?.125:.09)))throw Error('length');
  for(let i=0;i<2;i++)if(Math.abs(lines[i][0]-lines[i][2])>Math.abs(lines[i][1]-lines[i][3]))throw Error('vertical');
  const base=project(o);
  // Deterministic stress tests. This is a sensitivity band, not a confidence interval.
  let seed=1729;const noise=()=>((seed=Math.imul(seed,1664525)+1013904223>>>0)/2147483648-1);
  let worst=0,yawWorst=0,fail=0;
  for(let i=0;i<480;i++){
   try{
    const r=project({...o,lines:lines.map(l=>l.map(v=>v+noise()*Math.max(1.5,.003*sz))),f:f*(1+.05*noise())},sz*.01*noise(),sz*.01*noise());
    yawWorst=Math.max(yawWorst,Math.abs(ax(r.wallYaw-base.wallYaw)));
    worst=Math.max(worst,Math.abs(ax(r.delta-base.delta)));
   }catch{fail++}
  }
  const uncertainty=Math.min(180,err+worst+base.spread);
  return {...base,worst,yawWorst,fail,axis:wrap(ref+base.delta+(o.flip?180:0)),uncertainty,unstable:!!fail||worst>20||base.spread>6||Math.abs(base.delta)>75};
 }
 // The combined range retains the full envelope of separate sources. Duplicates never narrow it.
 function evaluate(items,q,tol){
  if(!items.length)return {kind:'empty'};
  const a=items[0].axis,d=items.map(r=>diff(r.axis,a)),lo=Math.min(...items.map((r,i)=>d[i]-r.uncertainty)),hi=Math.max(...items.map((r,i)=>d[i]+r.uncertainty));
  const conflict=items.some((r,i)=>items.some((t,j)=>Math.abs(d[i]-d[j])>r.uncertainty+t.uncertainty));
  const axis=wrap(a+med(d)),gap=Math.abs(diff(axis,q)),low=Math.min(...items.map(r=>Math.max(0,Math.abs(diff(r.axis,q))-r.uncertainty))),high=Math.max(...items.map(r=>Math.min(180,Math.abs(diff(r.axis,q))+r.uncertainty)));
  const kind=conflict||hi-lo>=180?'conflict':items.some(r=>r.unstable||!r.confirmed)?'unknown':high<=tol?'inside':low>tol?'outside':'boundary';
  return {axis,gap,low,high,kind}
 }
 return {wrap,diff,ax,solve,evaluate,project,med}
})();
