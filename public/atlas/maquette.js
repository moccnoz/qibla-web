if(typeof importScripts==='function')importScripts('camera9.js','building22.js');
const cameraFor9=typeof module==='undefined'?camera9:require('./camera9.js');

// Architectural miniatures. Dimensions are illustration units, not survey data.
// World coordinates x east across facade, y towards prayer hall, z up.
function maquette(id,offset=0){
 const C=Math.cos,S=Math.sin,pi=Math.PI,tau=2*pi;
 const stone=0xe7dfcf,edge=0xf8f4e8,roof=0x7b8797,lead=0x45556a,gilt=0xeeb76c,glass=0x394251,gray=0xb8b6ae,red=0xb1664e;
 const verts=[],faces=[],point=(x,y,z)=>{verts.push(x,y,z);return verts.length/3-1};
 function tri(a,b,c,col){faces.push(a,b,c,col)}
 function quad(a,b,c,d,col){tri(a,b,c,col);tri(a,c,d,col)}
 function lathe(x,y,profile,n=16){
  let prev;
  for(const [z,r,col] of profile){
   const row=[];for(let i=0;i<n;i++)row.push(point(x+r*C(i*tau/n),y+r*S(i*tau/n),z));
   if(prev)for(let i=0;i<n;i++){const j=(i+1)%n;quad(prev[i],prev[j],row[j],row[i],col)}
   prev=row
  }
 }
 function box(x,y,z,w,d,h,col,top=col){
  let j=verts.length/3;
  for(const t of [z,z+h])for(const [u,v] of [[-1,-1],[1,-1],[1,1],[-1,1]])point(x+u*w/2,y+v*d/2,t);
  for(let i=0;i<4;i++){const k=(i+1)%4;quad(j+i,j+k,j+4+k,j+4+i,col)}
  quad(j+4,j+5,j+6,j+7,top)
 }
 function arch(x,y,z,w,h,a,col=glass){
  const p=(u,v)=>point(x+u*C(a),y+u*S(a),z+v);
  let l=p(-w/2,0),r=p(w/2,0),t=p(0,h);
  const u=p(-w/2,h*.73),v=p(w/2,h*.73),l1=p(-w*.34,h*.9),r1=p(w*.34,h*.9);
  quad(l,r,v,u,col);quad(u,v,r1,l1,col);tri(l1,r1,t,col)
 }
 function dome(x,y,z,r,h,major=0){
  const n=major===2?56:major?28:14,k=major===2?15:major?9:5;
  const p=[[z-.16,r],[z,r,lead],[z+.1,r*1.025,edge],[z+h*.2,r,stone],[z+h*.21,r*1.045,lead],[z+h*.24,r,roof]];
  for(let i=1;i<=k;i++)p.push([z+h*(.24+.76*S(i*pi/(2*k))),Math.max(.018,r*C(i*pi/(2*k))),roof]);
  lathe(x,y,p,n);
  // Thin lead seams follow the ellipsoidal shell.
  if(major){
   for(let j=0;j<n;j+=2){
    let a,b;
    for(let i=0;i<=k;i++){
     const q=i*pi/(2*k),rr=r*C(q)+.014,zz=z+h*(.24+.76*S(q))+.018;
     const side=l=>point(x+rr*C(l*tau/n),y+rr*S(l*tau/n),zz);
     const u=side(j-.047),v=side(j+.047);
     if(i)quad(a,b,v,u,0x667486);
     a=u;b=v
    }
   }
  }
  if(major)for(let i=0;i<n;i++){
   const a=tau*(i+.5)/n;arch(x+C(a)*r*1.005,y+S(a)*r*1.005,z+h*.035,r*(major===2?.064:.114),h*.139,a+pi/2)
  }
  if(major){
   const d=major===2?1:.55;
   lathe(x,y,[[z+h-.08,.26*d],[z+h+.27*d,.13*d,gilt],[z+h+.46*d,.21*d,gilt],[z+h+.6*d,.1*d,gilt],[z+h+1.32*d,.01,gilt]],8)
  }
 }
 // Semidome cut through its springing axis. The diameter meets the central bay.
 function half(x,y,z,r,h,angle){
  const n=24,k=10;
  const at=(j,radius,height)=>point(x+radius*C(angle+j*pi/n),y+radius*S(angle+j*pi/n),height);
  const profile=[[z-.2,r],[z,r,lead],[z+.09,r*1.02,edge],[z+.19*h,r,stone],[z+.22*h,r*1.035,lead],[z+.24*h,r,roof]];
  for(let i=1;i<=k;i++){
   const a=i*pi/(2*k);
   profile.push([z+h*(.24+.76*S(a)),r*C(a),roof])
  }
  let last;
  for(const [height,radius,col] of profile){
   const row=Array.from({length:n+1},(_,i)=>at(i-n/2,radius,height));
   if(last){
    for(let i=0;i<n;i++)quad(last[i],last[i+1],row[i+1],row[i],col);
    quad(last[n],last[0],row[0],row[n],stone)
   }
   last=row
  }
  for(let j=-11;j<=11;j+=2){
   let u,v;
   for(const [height,radius] of profile.slice(5)){
    const a=at(j-.075,radius+.012,height+.022),b=at(j+.075,radius+.012,height+.022);
    if(u!=null)quad(u,v,b,a,0x5e6a7a);
    u=a;v=b
   }
   const a=angle+j*pi/n;
   arch(x+1.017*r*C(a),y+1.017*r*S(a),z+.035*h,.094*r,.134*h,a+pi/2)
  }
 }
 const fixed=[];function tower(x,y,h,r,b,brick=false){
  const first=verts.length;
  const c=brick?red:stone;
  box(x,y,0,r*3,r*3,h*.21,c);
  let list=[[h*.2,r*1.55],[h*.24,r*1.46,c],[h*.28,r,c]];
  for(let j=0;j<b;j++){
   const z=h*(.745-(b-1-j)*.116);
   list.push([z-.86*r,.85*r,c],[z-.65*r,1.13*r,gray],[z-.23*r,r*1.49,stone],[z,r*1.72,edge],[z+.15*r,r*1.72,lead],[z+.22*r,r*1.52,gray],[z+.78*r,r*1.52,edge],[z+.78*r,r*.78,stone])
  }
  list.push([h*.821,r*.77,c],[h*.826,r*.98,edge],[h*.835,r*1.08,lead],[h*.974,.09*r,lead],[h*.983,.17*r,gilt],[h+.1,.01,gilt]);
  lathe(x,y,list,16);
  for(let i=0;i<8;i++){let a=i*pi/4;arch(x+C(a)*.78*r,y+S(a)*.78*r,h*.785,.22*r,.7*r,a+pi/2)}
  fixed.push([first,verts.length]);
 }
 function pavilion(x,y,z,w,d,h,col=stone,n=7,rows=2){
  box(x,y,z,w,d,h,col,roof);
  box(x,y,z+h-.26,w+.39,d+.39,.22,edge,lead);
  for(let side=0;side<4;side++){
   const a=side*pi/2,b=(side%2?d:w),space=b/n,dist=(side%2?w:d)/2+.025;
   for(let i=0;i<n;i++){
    const u=(i+.5-n/2)*space,xx=x+C(a)*u+S(a)*dist,yy=y+S(a)*u-C(a)*dist;
    for(let j=0;j<rows;j++){
     const hh=(h-.3)/rows,l=z+hh*(j+.2);
     arch(xx,yy,l,Math.min(space*.4,hh*.47),hh*.62,a)
    }
   }
  }
 }
 // Stepped stone plinth, aligned with the base of the structure.
 lathe(0,0,[[-1.35,19.25],[-1.18,19.65,gray],[-.94,19.65,lead],[-.89,19.88,gray],[-.19,19.88,stone],[0,19.69,edge],[0,.001,0xdad9d4]],112);
 const aya=id===2,blue=id===1,sule=id===0,prince=id===6,Y=aya?0:4;
 box(0,0,.01,aya?20:19.2,aya?24:27,.32,gray,edge);
 box(0,0,.33,aya?19.6:18.7,aya?23.5:26.6,.21,stone,0xd2ccc0);

 // Clipped inlaid carpet. Its crosswise borders are perpendicular to the facing bearing.
 const X=aya?8.7:8.425,D=aya?10.8:8.225,w=X-.54,h=D-.54;
 const alpha=(offset||0)*pi/180,co=C(alpha),si=S(alpha);
 const carpet=aya?0x346c87:blue?0x994742:prince?0x963d41:0xaa453d;
 box(0,Y,.55,2*X,2*D,.11,stone,carpet);
 function motif(u,v,shape,z,col){
  let poly=shape.map(([x,y])=>[(x+u)*co+(y+v)*si,(y+v)*co-(x+u)*si]);
  for(const [k,b,g] of [[0,w,1],[0,-w,-1],[1,h,1],[1,-h,-1]]){
   const out=[];
   for(let j=0;j<poly.length;j++){
    const a=poly[j],d=poly[(j+1)%poly.length],aok=g*(a[k]-b)<=0;
    if(aok)out.push(a);
    if(aok!==(g*(d[k]-b)<=0)){const t=(b-a[k])/(d[k]-a[k]);out.push([a[0]+t*(d[0]-a[0]),a[1]+t*(d[1]-a[1])])}
   }
   poly=out;if(poly.length<3)return
  }
  const pts=poly.map(([x,y])=>point(x,Y+y,z));
  for(let j=1;j<pts.length-1;j++)tri(pts[0],pts[j],pts[j+1],col)
 }
 const band=r=>[[-16,-r],[16,-r],[16,r],[-16,r]];
 if(offset!=null)for(let j=-9;j<=9;j++){
  const y=j*1.64;
  motif(0,y,band(.098),.69,aya?0x225e69:0x733936);
  motif(0,y,band(.039),.71,0xedc587);
  motif(0,y+.14,band(.017),.72,0xf5dba6);
  for(let i=-15;i<=15;i++){
   const x=i*1.04;
   motif(x,y+.33,[[-.42,0],[0,.22],[.42,0],[0,.30]],.73,0xd69d6f);
   motif(x,y+1.11,[[-.14,0],[0,-.21],[.14,0],[0,.21]],.73,0xe9ba83);
   motif(x,y+1.11,[[-.08,0],[0,-.126],[.08,0],[0,.126]],.741,carpet);
   for(const k of [-1,1]){
    motif(x+k*.407,y+.44,[[-.022,0],[.022,0],[.022,.87],[-.022,.87]],.732,aya?0x234964:0x742531)
   }
  }
 }
 if(offset!=null){
  for(const sign of [-1,1]){
   box(sign*(X-.63),Y,.745,.12,2*D-1.03,.025,lead,0xf1c18a);
   box(0,Y+sign*(D-.63),.745,2*X-1.03,.12,.025,lead,0xf1c18a)
  }
 }
 const wall=aya?0xd69677:stone;
 for(let k=0;k<2;k++)for(const sign of [-1,1]){
  const d=k?D:X;
  box(k?sign*(X-.23):0,k?Y:Y+sign*(D-.23),.55,k?.46:2*X,k?2*D:.46,5.86,wall,edge);
  const count=aya?10:9;
  for(let j=0;j<count;j++){
   const u=(j+.5-count/2)*d*2/count;
   for(let t of [0,1])arch(k?sign*(X+.016):u,k?Y+u:Y+sign*(D+.016),1.04+2.78*t,.76,1.76,k*pi/2,glass);
   arch(k?sign*(X-.49):u,k?Y+u:Y+sign*(D-.49),.72,1.06,3.06,k*pi/2,0x646061);
  }
 }
 for(let t of [-1,1])for(let j of [-1,1]){
  const x=t*5.86,y=Y+j*5.36;
  lathe(x,y,[[.65,.65],[.98,.65,edge],[1.19,.48,gray],[4.85,.43,stone],[5.2,.66,edge],[5.31,.01,gilt]],12)
 }
 box(0,Y+D-.7,.66,2.2,.63,4.04,0xcab284,gilt);
 arch(0,Y+D-1.04,.67,1.58,3.6,0,0x645350);
 for(const sign of [-1,1]){
  lathe(sign*1.1,Y+D-.99,[[.69,.25],[.96,.24,gilt],[1.12,.15,edge],[3.74,.15,stone],[3.95,.24,gilt],[4.14,.14,stone],[4.65,.01,gilt]],12)
 }
 let cutEnd;const cutStart=verts.length;
 box(0,Y,6.36,2*X+.32,2*D+.32,.31,edge,lead);
 if(aya){

  pavilion(0,0,5.97,12.3,13.1,4.25,0xcf9277,8,2);
  for(const t of [-1,1]){
   pavilion(0,7.2*t,4.9,10.6,6.9,3.03,0xcc927a,7,1);
   half(0,t*5.7,7.84,4.94,3.35,t*pi/2);
   for(const u of [-1,1]){
    box(6.1*u,5.1*t,.6,2.4,2.1,11.36,0xbb8369,lead);
    box(6.1*u,5.1*t,11.96,1.7,1.5,.52,gray,roof);
    dome(3.1*u,t*8.7,6.1,2.2,2,0);
    tower(9.1*u,10.85*t,21.6,.64,1,u===1&&t===1)
   }
   for(let i=-2;i<=2;i++)box(8.63*t,i*3.96,.55,1.86,1.3,7.68,0xbf896e,roof);
   for(let i=-4;i<=4;i++)arch(t*6.19,i*.95,7.08,.55,2.15,pi/2);
   box(t*5.64,0,10.1,1.23,11,1.4,0xc99170,lead)
  }
  dome(0,0,10.35,5.65,5.5,2);
 }else{
  const radius=sule?4.35:blue?3.98:3.83;

  pavilion(0,Y,6.55,9.1,9.1,4.28,stone,7,2);
  for(let t of [-1,1]){
   for(let u of [-1,1]){
    const x=t*5.85,y=Y+u*5.6;
    dome(x,y,6.65,2.32,2.35,1);
    box(t*4.17,Y+4.04*u,7.4,1.23,1.26,3.6,stone);
    dome(t*4.17,Y+4.04*u,10.97,.85,1.22);
    if(u===-1||blue)tower(8.42*t,Y+8.02*u,prince?20.8:blue?23.5:24.7,.53,prince?2:3)
   }
   for(let j=-2;j<=2;j++){
    const l=j*3.1;
    box(8.53*t,Y+l,.56,.85,.91,6.34,stone,lead);
    box(l,Y+8.27*t,.56,.78,.87,5.61,stone,roof);
   }
   for(let a of (sule?[0]:[0,pi/2])){
    const x=4.25*t*S(a),y=Y+4.25*t*C(a);
    lathe(x,y,[[6.38,3.97],[7.55,3.97,stone],[7.62,.01,edge]],24);
    half(x,y,7.55,3.93,3.37,Math.atan2(t*C(a),t*S(a)))
   }
   if(sule)for(let j=-1;j<=1;j++)dome(6.51*t,Y+j*2.49,6.76,j?1.12:1.35,j?1.2:1.53)
  }
  dome(0,Y,10.65,radius,4.82,2);
  cutEnd=verts.length;
  // Marble courses and an open fountain canopy stay on the ground during the cut.
  for(let i=-7;i<=7;i++)for(let j=-2;j<=2;j++){
   const x=i*.88,y=-8.4+j*.78;
   quad(point(x-.43,y-.38,.553),point(x+.43,y-.38,.553),point(x+.43,y+.38,.553),point(x-.43,y+.38,.553),(i+j)%2?0xe9e4d9:0xf7f4eb)
  }
  function pillar(x,y){
   lathe(x,y,[[.55,.2],[.82,.2,gray],[.93,.126,edge],[2.65,.113,stone],[2.82,.21,gray],[3.51,.22,edge]],8)
  }
  for(const sign of [-1,1]){
   for(let j=-2.5;j<=2.5;j++)pillar(j*2.55,-8.41+1.93*sign);
   for(let j=-1;j<=1;j++)pillar(6.62*sign,-8.4+1.85*j)
  }
  // Perimeter arcade, entrance and ablution fountain
  for(let i=-3;i<=3;i++)for(const y of [-11.55,-5.27]){
   const x=i*2.55;
   box(x,y,.55,2.55,2.25,3.03,stone,lead);
   for(let sign of [-1,1])arch(x,y+sign*1.142,.58,1.75,2.56,0,0x6d6965);
   dome(x,y,3.58,1.15,1.03)
  }
  for(let t of [-1,1]){
   if(!prince)tower(t*8.4,-11.9,blue?19.6:18.3,.48,2);
   for(let j=0;j<2;j++){
    const x=7.8*t,y=-7.36-j*2.09;
    box(x,y,.55,2.22,2.13,3.03,stone,lead);
    for(const sign of [-1,1])arch(x+sign*1.13,y,.58,1.58,2.55,pi/2,0x6d6965);
    dome(x,y,3.58,1,1.02)
   }
  }
  box(0,-12.15,.57,3.2,1.89,4.05,edge,roof);
  arch(0,-13.115,.56,1.75,3.45,0,glass);
  lathe(0,-8.4,[[.55,1.24],[.69,1.24,edge],[.7,.85,gray],[1.17,.84,stone],[1.24,.94,edge],[1.28,.81,gray],[1.28,.01,0x739aa8]],12);
  for(let j=0;j<8;j++){
   const a=j*pi/4;
   lathe(.92*C(a),-8.4+.92*S(a),[[.69,.09],[.88,.08,gray],[2.29,.058,edge],[2.4,.12,gray]],6)
  }
  lathe(0,-8.4,[[2.32,.01],[2.39,1.38,edge],[2.46,1.43,lead],[2.67,.91,roof],[3.12,.24,roof],[3.25,.13,lead],[3.66,.01,gilt]],16)
 }
 const lifted=new Uint8Array(verts.length/3);
 lifted.fill(1,cutStart/3,(cutEnd||verts.length)/3);
 for(const [a,b] of fixed)lifted.fill(0,a/3,b/3);
 return {v:new Float32Array(verts),f:new Uint32Array(faces),lifted,Y}
}


// Orthographic projection. A depth buffer resolves the buildings, a second one projects sunlight.
function atelier(model,N){
 const {v,f,lifted,Y}=model,scale=N/44,screen=new Float32Array(v.length),sun=new Float32Array(v.length),colors=new Uint32Array(f.length/4*2);
 const shadow=new Float32Array(N*N),depth=new Float32Array(N*N),rgba=new Uint32Array(N*N);
 function view(out,yaw,tilt,cy,t=0,zoom=1,shift=0){
  const c=Math.cos(yaw),s=Math.sin(yaw),p=Math.sin(tilt),r=Math.cos(tilt);
  // Opening and closing use the same continuous path for the geometry and its shadow.
  const ease=x=>x<=0?0:x>=1?1:x*x*(3-2*x);
  const lifts=model.auto?[0,ease((t-.22)/.78),ease((t-.08)/.72),ease(t/.62)]:[0,t,t,t];
  for(let i=0;i<v.length;i+=3){
   const phase=lifts[lifted[i/3]],x=v[i],y=v[i+1]-Y*shift,z=v[i+2]+phase*20,u=x*s-y*c;
   out[i]=N/2+(x*c+y*s)*scale*zoom;out[i+1]=N*cy+(u*p-z*r-40*phase*phase)*scale*zoom;out[i+2]=(u*r+z*p)*scale*zoom
  }
 }
 const az=-.82,el=.95,lx=Math.sin(az)*Math.cos(el),ly=-Math.cos(az)*Math.cos(el),lz=Math.sin(el);
 view(sun,az,el,.64);
 function pack(col,k,shade){
  return (255<<24)|(Math.min(255,(col&255)*k+(shade?9:0))<<16)|(Math.min(255,((col>>8)&255)*k+(shade?3:0))<<8)|Math.min(255,(col>>16)*k)
 }
 for(let i=0;i<f.length;i+=4){
  const a=f[i]*3,b=f[i+1]*3,c=f[i+2]*3;
  let X=v[b]-v[a],Y=v[b+1]-v[a+1],Z=v[b+2]-v[a+2],U=v[c]-v[a],V=v[c+1]-v[a+1],W=v[c+2]-v[a+2];
  let x=Y*W-Z*V,y=Z*U-X*W,z=X*V-Y*U,len=Math.hypot(x,y,z)||1;
  const lum=(x*lx+y*ly+z*lz)/len,zv=Math.max(0,z/len),amb=.668+zv*.137+.065*Math.min(1,Math.max(0,v[a+2])/3.8),direct=.35*Math.max(0,lum);
  colors[i/2]=pack(f[i+3],amb+direct,false);colors[i/2+1]=pack(f[i+3],amb-.029,true)
 }
 function raster(P,buf,isSun,t=0){
  buf.fill(-1e5);
  for(let i=0;i<f.length;i+=4){
   if(t>.89&&lifted[f[i]])continue;
   const a=f[i]*3,b=f[i+1]*3,c=f[i+2]*3,ax=P[a],ay=P[a+1],bx=P[b],by=P[b+1],cx=P[c],cy=P[c+1];
   const du=bx-ax,dv=by-ay,eu=cx-ax,ev=cy-ay,det=du*ev-dv*eu;
   if(det>=-.00001)continue;
   const L=Math.max(0,Math.ceil(Math.min(ax,bx,cx))),R=Math.min(N-1,Math.floor(Math.max(ax,bx,cx))),T=Math.max(0,Math.ceil(Math.min(ay,by,cy))),B=Math.min(N-1,Math.floor(Math.max(ay,by,cy)));
   const ux=ev/det,vx=-dv/det,uy=-eu/det,vy=du/det,az=P[a+2],bz=P[b+2]-az,cz=P[c+2]-az;
   const sx=sun[a],sy=sun[a+1],sz=sun[a+2],bu=sun[b]-sx,bv=sun[b+1]-sy,bt=sun[b+2]-sz,cu=sun[c]-sx,cv=sun[c+1]-sy,ct=sun[c+2]-sz;
   if(T>B||L>R)continue;
   // Intersect the three barycentric half-planes per row for long, thin triangles.
   const scan=R-L>14,ixu=1/ux,ixg=1/vx,ixw=1/(ux+vx);
   for(let y=T;y<=B;y++){
    let left=L,right=R;
    if(scan){
     const d=(y-ay),pu=d*uy,pg=d*vy;
     const x0=ax+(-.000016-pu)*ixu,x1=ax+(-.000016-pg)*ixg,x2=ax+(1.000016-pu-pg)*ixw;
     if(ux>0)left=Math.max(left,Math.ceil(x0));else if(ux<0)right=Math.min(right,Math.floor(x0));
     if(vx>0)left=Math.max(left,Math.ceil(x1));else if(vx<0)right=Math.min(right,Math.floor(x1));
     if(ux+vx>0)right=Math.min(right,Math.floor(x2));else if(ux+vx<0)left=Math.max(left,Math.ceil(x2));
     if(left>right)continue
    }
    let u=(left-ax)*ux+(y-ay)*uy,g=(left-ax)*vx+(y-ay)*vy,ix=y*N+left;
    for(let x=left;x<=right;x++,ix++,u+=ux,g+=vx){
     if(u<-.000015||g<-.000015||u+g>1.000015)continue;
     const z=az+u*bz+g*cz;if(z<=buf[ix])continue;
     buf[ix]=z;
     if(!isSun){
      const iy=Math.round(sy+u*bv+g*cv),ixs=Math.round(sx+u*bu+g*cu);
      const idx=iy*N+ixs,zs=sz+u*bt+g*ct+Math.max(1.35,N*.002);
      const inShade=ixs>=0&&ixs<N&&shadow[idx]>zs;
      if((N>=900||model.auto)&&ixs>1&&ixs<N-2&&iy>0&&iy<N-1){
       const occ=+inShade+(shadow[idx-1]>zs)+(shadow[idx+1]>zs)+(shadow[idx-N]>zs)+(shadow[idx+N]>zs);
       const bright=colors[i/2],dim=colors[i/2+1];
       const mix=(bright&0xff00ff)*(5-occ)+(dim&0xff00ff)*occ;
       rgba[ix]=0xff000000|(((mix&0xfff)/5)&255)|(((((mix>>>16)/5)|0)&255)<<16)|((((bright&0xff00)*(5-occ)+(dim&0xff00)*occ)/5)&0xff00)
      }else rgba[ix]=colors[i/2+(inShade?1:0)]
     }
    }
   }
  }
 }
 raster(sun,shadow,true);
 let last=0;
 return (yaw,t=0,detail=true)=>{
  const cam=cameraFor9(t,detail,model.auto);
  if(t!==last){view(sun,az,el,.64,t);raster(sun,shadow,true,t);last=t}
  rgba.fill(0);view(screen,yaw,cam.tilt,cam.cy,t,cam.zoom,cam.shift);raster(screen,depth,false,t);return new Uint8ClampedArray(rgba.buffer)
 }
}
if(typeof module!=='undefined')module.exports={maquette,atelier}


if(typeof self!=='undefined'&&typeof document==='undefined'){
 let mesh,draw,still;
 self.onmessage=({data:{id,n,yaw,t,offset,detail,high,plan}})=>{
  if(n){still=null;mesh=plan?Building22.mesh(plan,offset):maquette(id,offset);draw=atelier(mesh,n)}
  if(high&&!still)still=atelier(mesh,high);
  const pixels=(high?still:draw)(yaw,t,detail).slice();
  self.postMessage({pixels,t,yaw,detail},[pixels.buffer])
 }
}
