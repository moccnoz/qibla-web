
// Angles in degrees, clockwise from geographic north. Image coordinates in pixels.
// Intrinsics: rectilinear, centred, square pixels. No assumption that carpet follows wall.
const Optics=(()=>{
 const R=Math.PI/180,wrap=a=>(a%360+360)%360,diff=(a,b)=>wrap(a-b+180)-180,ax=a=>wrap(a+90)%180-90;
 const cross=([x,y,z],[a,b,c])=>[y*c-z*b,z*a-x*c,x*b-y*a];
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),unit=a=>{let n=Math.hypot(...a);if(n<1e-7)throw Error('geometry');return a.map(x=>x/n)};
 const med=a=>{const b=[...a].sort((x,y)=>x-y);return (b[Math.floor((b.length-1)/2)]+b[Math.floor(b.length/2)])/2};
 function project({lines,w,h,f,side=false},dx=0,dy=0,plan=false){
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
  if(plan){
   const forward=unit(cross(right,down));
   const floor=(x,y)=>{
    const p=ray(x,y),distance=dot(p,down);
    if(distance<.04)return null;
    return [dot(p,right)/distance,-dot(p,forward)/distance]
   };
   const segments=lines.slice(2).map(([a,b,c,d])=>[floor(a,b),floor(c,d)]);
   if(segments.flat().some(p=>!p))return null;
   // Inverse warp. X and Y are in units of camera height.
   const back=(X,Y)=>{
    const z=down[2]+X*right[2]-Y*forward[2];
    if(z<=.01)return null;
    return [w/2+px*(down[0]+X*right[0]-Y*forward[0])/z,h/2+px*(down[1]+X*right[1]-Y*forward[1])/z]
   };
   return {segments,back}
  }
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
// Connected components: a series, repeated image, or shared capture date gets one vote.
 function groups(items){
  const parent=items.map((_,i)=>i),keys=new Map();
  function root(i){while(parent[i]!==i){parent[i]=parent[parent[i]];i=parent[i]}return i}
  items.forEach((r,i)=>{
   const day=/^\d{4}-\d\d-\d\d$/.test(r.date)?r.date:'undated';
   const ids=['date:'+day,r.hash&&'hash:'+r.hash,r.video&&'video:'+r.video,...[r.source,r.original,r.url].filter(Boolean).map(v=>'url:'+String(v).split('#')[0])];
   for(const key of ids.filter(Boolean)){
    if(keys.has(key))parent[root(i)]=root(keys.get(key));else keys.set(key,i)
   }
  });
  const result=new Map();
  items.forEach((r,i)=>{const j=root(i);if(!result.has(j))result.set(j,[]);result.get(j).push(r)});
  return [...result.values()]
 }
 function combine(items,q,tol){
  const stop=(kind,reason,n=0,score=0)=>({kind,reason,groups:n,score,axis:null});
  if(!items.length)return stop('empty','empty');
  if(!Number.isFinite(q)||!Number.isFinite(tol)||tol<0||tol>180)return stop('unknown','invalid');
  if(items.some(r=>!r||!Number.isFinite(r.axis)||!Number.isFinite(r.uncertainty)||r.uncertainty<=0||r.uncertainty>180))return stop('unknown','invalid');
  const anchored=items.filter(r=>!r.relative92);
  if(!anchored.length)return stop('unknown','reference');
  if(anchored.length!==items.length)return {...combine(anchored,q,tol),excluded92:items.length-anchored.length};
  const sets=groups(items),n=sets.length;
  const base=evaluate(items,q,tol);
  if(base.kind==='conflict')return stop('conflict','conflict',n);
  if(base.kind==='unknown'||items.some(r=>!/^\d{4}-\d\d-\d\d$/.test(r.date)))return stop('unknown','unverified',n);
  const field=items.some(r=>!r.lines&&Number.isFinite(r.direct));
  // Shortest containing envelope, one centre per group, including north crossings.
  const origin=items[0].axis;
  const bounds=sets.map(set=>{
   const lo=Math.min(...set.map(r=>diff(r.axis,origin)-r.uncertainty));
   const hi=Math.max(...set.map(r=>diff(r.axis,origin)+r.uncertainty));
   return {lo,hi,mid:(lo+hi)/2}
  });
  const mid=med(bounds.map(b=>b.mid)),width=Math.max(...bounds.map(b=>Math.max(mid-b.lo,b.hi-mid)));
  const spread=Math.max(...bounds.map(b=>b.mid))-Math.min(...bounds.map(b=>b.mid));
  // Maximum change of the aggregate if any one capture group is removed.
  const centres=bounds.map(b=>b.mid).sort((a,b)=>a-b),m=centres.length>>1;
  let drift=null;
  if(n>1){
   const low=n%2?(centres[m-1]+centres[m])/2:centres[m-1];
   const high=n%2?(centres[m]+centres[m+1])/2:centres[m];
   drift=Math.max(mid-low,high-mid)
  }
  const support=field?40:Math.min(40,n*20);
  const score=Math.round(support+35*Math.max(0,1-width/25)+25*Math.max(0,1-spread/12));
  if(n<2&&!field)return stop('unknown','single',n,Math.min(49,score));
  if(width>15||spread>8||score<60)return {...stop('unknown','wide',n,Math.min(59,score)),spread,drift};
  const axis=wrap(origin+mid);
  return {...base,axis,gap:Math.abs(diff(axis,q)),groups:n,score,reason:field?'field':'agreement',width,spread,drift}
 }
 // A marked front wall has a directed normal only after external confirmation.
 // The building footprint is axial. Never pick its facing using the target bearing.
 // Conservative absolute angular bounds, including intervals crossing north.
 function range28(axis,width,reference,limit){
  if(![axis,width,reference,limit].every(Number.isFinite)||width<0||limit<0||limit>180)return null;
  const centre=Math.abs(diff(axis,reference)),min=Math.max(0,centre-width),max=Math.min(180,centre+width);
  return {min,max,status:max<=limit?'inside':min>limit?'outside':'overlap'}
 }
 function compare16(items,outer){
  const photos=items.filter(o=>o?.niche16&&o.lines?.length>=4&&!o.side);
  const count=groups(photos).length;
  const stop=reason=>({groups:count,reason});
  if(!Number.isFinite(outer)||photos.some(r=>!r.confirmed||r.unstable||!(r.hash||r.original||r.video||r.source)||
   !Number.isFinite(r.ref)||!Number.isFinite(r.err)||r.err<=0||!Number.isFinite(r.delta)||
   Math.abs(diff(r.axis,r.ref+(r.flip?180:0)+r.delta))>.001))return stop('invalid');
  if(count<2)return stop('single');
  const rows=combine(photos,0,90);
  const wall=combine(photos.map(r=>({...r,axis:wrap(r.ref+(r.flip?180:0)),uncertainty:r.err})),0,90);
  if([rows,wall].some(o=>o.kind==='conflict'))return stop('conflict');
  if(rows.axis==null||wall.axis==null)return stop('wide');
  return {groups:count,reason:'compared',wall:wall.axis,wallWidth:wall.width,rows:rows.axis,rowWidth:rows.width,
   rowWall:diff(rows.axis,wall.axis),rowOuter:ax(rows.axis-outer),wallOuter:ax(wall.axis-outer)}
 }
 const projections22=new WeakMap();
 function check22(o){
  const date=o?.date,stamp=Date.parse(date+'T00:00:00Z');
  if(!Number.isFinite(stamp)||new Date(stamp).toISOString().slice(0,10)!==date||date>new Date().toLocaleDateString('sv-SE',{timeZone:'Europe/Istanbul'}))
   return {...o,unstable:true,confirmed:false,rejected22:true};
  if(!o.lines){
   const expected=o.direct-(o.row?90:0)+(o.flip?180:0);
   if(!Number.isFinite(o.direct)||o.direct<0||o.direct>=360||!Number.isFinite(o.axis)||Math.abs(diff(o.axis,expected))>.1||o.uncertainty>90)
    return {...o,unstable:true,confirmed:false,rejected22:true};
   return o
  }
  if(!o.north92&&!(o.niche16&&!o.side))return {...o,relative92:true,confirmed:false};
  const key=JSON.stringify([o.lines,o.w,o.h,o.f,o.ref,o.err,o.side,o.flip]);
  let r=projections22.get(o);
  if(r?.key!==key){
   try{
    if(o.lines.length>40)throw Error('size');
    const estimate=solve(o),ground=project(o,0,0,true);
    if(!ground)throw Error('horizon');
    const slope=([[x,y],[u,v]])=>Math.atan2(v-y,u-x)/R;
    const [wall,...rows]=ground.segments.map(slope);
    const residual=Math.max(...rows.map((a,i)=>Math.abs(ax(a-wall+(o.side?90:0)-estimate.values[i]))));
    if(!Number.isFinite(residual)||residual>.01)throw Error('plane');
    r={key,estimate}
   }catch{r={key}}
   projections22.set(o,r)
  }
  const e=r.estimate;
  const day=Date.parse(o.date+'T00:00:00Z');
  if(!e||e.unstable||!o.confirmed||!(o.hash||o.original||o.source||o.video)||!Number.isFinite(day)||new Date(day).toISOString().slice(0,10)!==o.date||
    !Number.isFinite(o.axis)||Math.abs(diff(e.axis,o.axis))>.1||!Number.isFinite(o.uncertainty)||o.uncertainty<=0)
   return {...o,unstable:true,confirmed:false,rejected22:true};
  return {...o,...e,unstable:!!o.unstable,uncertainty:Math.max(e.uncertainty,o.uncertainty)}
 }
 function series22(items,q,tol){
  const photos=items.filter(o=>o?.lines).map(check22).filter(o=>!o.relative92),rejected=photos.filter(o=>o.rejected22).length;
  const result=combine(photos,q,tol);
  if(rejected)return {kind:'unknown',reason:'projection',axis:null,groups:groups(photos).length,count:photos.length,rejected};
  return {...result,count:photos.length,rejected}
 }
 return {range28,check22,series22,compare16,wrap,diff,ax,solve,evaluate,project,med,groups,combine,plan:o=>project(o,0,0,true)}
})();
