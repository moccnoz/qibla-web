const Speed28=(()=>{
 // A posting is only a candidate. The full string is always checked after lookup.
 function index(){
  const pairs=new Map(),empty=[];
  const code=(s,i)=>s.charCodeAt(i)*65536+s.charCodeAt(i+1);
  function add(s,id){
   for(let i=0;i+1<s.length;i++){
    const key=code(s,i),list=pairs.get(key);
    if(!list)pairs.set(key,[id]);else if(list[list.length-1]!==id)list.push(id)
   }
  }
  function shortlist(parts){
   let best=null;
   for(const s of parts)for(let i=0;i+1<s.length;i++){
    const list=pairs.get(code(s,i));if(!list)return empty;
    if(!best||list.length<best.length)best=list
   }
   return best
  }
  return {add,shortlist}
 }
 // 8 Mercator units per cell. Retain source order for stable marker collisions.
 function spatial(){
  const bins=new Map(),slots=[];
  let source;
  function put(p,i){
   const id=Math.floor(p.x/8)*4096+Math.floor(p.y/8);
   if(slots[i]===id)return;
   if(slots[i]!=null)bins.get(slots[i]).delete(i);
   if(!bins.has(id))bins.set(id,new Set());
   bins.get(id).add(i);slots[i]=id
  }
  function each(rows,x,y,w,h,visit){
   if(source!==rows||slots.length>rows.length){bins.clear();slots.length=0;source=rows}
   while(slots.length<rows.length)put(rows[slots.length],slots.length);
   const accept=i=>{
    const p=rows[i];
    if(Math.abs(p.x-x)<=w&&Math.abs(p.y-y)<=h)visit(p,i)
   };
   if((w+8)*(h+8)>32000){for(let i=0;i<rows.length;i++)accept(i);return}
   const ids=[];
   for(let u=Math.floor((x-w)/8);u<=Math.floor((x+w)/8);u++)
    for(let v=Math.floor((y-h)/8);v<=Math.floor((y+h)/8);v++){
     const bucket=bins.get(u*4096+v);if(bucket)for(const i of bucket)ids.push(i)
    }
   ids.sort((a,b)=>a-b).forEach(accept)
  }
  return {each,update:(row,i)=>{if(i<slots.length)put(row,i)}}
 }
 function viewport({x,y,scale,w,h}){
  if(![x,y,scale,w,h].every(Number.isFinite)||scale<115||w<=0||h<=0)return null;
  // Round to a public map cell. Do not send a search string, GPS fix or place ID.
  const lat=Math.round(Math.atan(Math.sinh(Math.PI*(1-(y+6138)/8192)))*180/Math.PI*50)/50;
  const lng=Math.round(((x+9506)*360/16384-180)*50)/50;
  if(Math.abs(lat)>85||Math.abs(lng)>180)return null;
  const radius=Math.min(4800,Math.ceil((Math.hypot(w,h)*1225*Math.cos(lat*Math.PI/180)/scale+1600)/800)*800);
  return {lat,lng,radius,key:[lat,lng,radius].join('/')}
 }
 // One pending or active viewport. Superseded responses can never reach the map.
 function roaming(request,commit,{clock=Date.now,delay=setTimeout,clear=clearTimeout}={}){
  const seen=new Map();
  let timer,active,goal='',after=0,serial=0,budget=24;
  function cancel(){
   serial++;clear(timer);active?.abort();active=null;goal=''
  }
  function move(cell){
   if(!cell){if(goal)cancel();return}
   const {key}=cell;
   if(goal===key)return;
   cancel();if(!budget||(seen.get(key)||0)>clock())return;
   goal=key;const tag=serial;
   timer=delay(async()=>{
    if(tag!==serial)return;
    const ctrl=active=new AbortController();budget--;after=clock()+12000;
    try{
     const result=await request(cell,ctrl.signal);
     if(tag!==serial||ctrl.signal.aborted)return;
     commit(cell,result);seen.set(key,clock()+(result.partial?120000:1800000))
    }catch(e){
     if(tag!==serial)return;
     after=clock()+(e.message==='429'?300000:30000);seen.set(key,after)
    }finally{if(tag===serial){active=null;goal=''}}
   },Math.max(420,after-clock()))
  }
  return {move,cancel}
 }
 return {index,spatial,viewport,roaming}
})();
if(typeof module==='object')module.exports=Speed28;
