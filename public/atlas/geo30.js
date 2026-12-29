// Adaptive cells share the zoom-14 Mercator coordinates of the original map.
const Geo30=(()=>{
 function wanted(pack,base,x,y,w,h,international=false){
  if(![x,y,w,h].every(Number.isFinite)||w<=0||h<=0||w>200||h>200)return [];
  const found=[],size=base.size,tree=international?pack.world:pack.nodes;
  function visit(node,u,v,n){
   if(!node||x+w<u||x-w>=u+n||y+h<v||y-h>=v+n)return;
   if(typeof node==='string'){found.push([node,Math.hypot((x-u)/n-.5,(y-v)/n-.5)]);return}
   for(let k=0;k<4;k++)visit(node[k],u+(k%2)*n/2,v+(k>>1)*n/2,n/2)
  }
  for(let i=Math.floor((x-w)/size);i<=Math.floor((x+w)/size);i++)
   for(let j=Math.floor((y-h)/size);j<=Math.floor((y+h)/size);j++){
    const id=i+'_'+j;
    visit(tree[id]||(!international&&base.cells[id]?id:null),i*size,j*size,size)
   }
  return found.sort((a,b)=>a[1]-b[1]).map(row=>row[0])
 }
 const retries=new Map(),jobs=new Map(),done=new Set();
 let targets=[];
 const refresh=()=>queuePaint(true);
 async function read(id,signal){
  if(id[0]==='g')return Atlas45.load(id,signal);
  const entry=Packs30.cells[id];
  if(!entry)throw Error('missing cell');
  const chunk=await Region29.demand('regions30/'+entry[0],signal,8200);
  if(chunk.id!==id||chunk.records.length!==entry[2]||!chunk.records.every(([o])=>Places18.valid(o)))throw Error('invalid region');
  return chunk
 }
 function add(row){
  const [o,d,cc,stamp,flags]=row;
  const candidate=parse5(o,d,cc);
  if(flags!=null)candidate.flags45=flags;
  const i=add5(candidate);
  if(i>=0){const p=places[i];p.date18=stamp;p.atlasCity=d;
   if(flags!=null){
    p.flags45=flags;
    if(p.unknown&&o.tags.name)p.n=o.tags.name;
    if(!p.d&&d)p.d=d;
    if(!p.cc&&cc)p.cc=cc;
    if(!o.tags.name&&(flags&1)&&(!p.n||/^(İsimsiz cami|Unnamed mosque)$/.test(p.n)))p.n=T('İsimsiz mescit','Unnamed prayer room')
   }
   p.search6=null;bundled8.add(dbKey(p))}
  return i
 }
 // Keep the original order within both sets. Do not change cached cells.
 function visibleFirst(rows,x,y,w,h,project){
  if(rows.length<=40)return rows;
  const visible=[],later=[];
  for(const row of rows){
   const [a,b]=project(row[0].lat,row[0].lon);
   (Math.abs(a-x)<=w&&Math.abs(b-y)<=h?visible:later).push(row)
  }
  return visible.length&&later.length?visible.concat(later):rows
 }
 function pump(){
  for(const id of targets){
   if(jobs.size>=3)break;
   if(done.has(id)||jobs.has(id)||Date.now()<retries.get(id))continue;
   const ctrl=new AbortController();jobs.set(id,ctrl);
   read(id,ctrl.signal).then(async chunk=>{
    if(ctrl.signal.aborted)return;
    // Decode small groups without blocking interaction on a slow phone.
    const records=visibleFirst(chunk.records,cx,cy,W/(2*S),H/(2*S),xy5);
    let first=true;
    for(let i=0;i<records.length;){
     const start=performance.now(),end=Math.min(i+40,records.length);
     while(i<end){
      add(records[i++]);
      if(!(i%4)&&performance.now()-start>=4)break
     }
     if(i<records.length){
      if(first){first=false;refresh()}
      await (globalThis.scheduler?.yield?.()??new Promise(r=>setTimeout(r,0)));
      if(ctrl.signal.aborted)return
     }
    }
    done.add(id);retries.delete(id);
    if(!results.hidden&&!querying5&&near6)nearList5(near6)
   }).catch(()=>{
    if(!ctrl.signal.aborted){
     const next=Date.now()+20000;retries.set(id,next);
     setTimeout(()=>{if(retries.get(id)===next&&targets.includes(id)&&!document.hidden)refresh()},20050)
    }
   }).finally(()=>{
    if(jobs.get(id)===ctrl)jobs.delete(id);
    pump();refresh()
   })
  }
 }
 // Require two successive, aligned pan steps. A zoom or jump resets history.
 function motion(prev,x,y,scale,w,h,at){
  const start={x,y,scale,at};
  if(!prev||prev.scale!==scale||at-prev.at>320||at<prev.at)return start;
  const dx=(x-prev.x)*scale,dy=(y-prev.y)*scale,d=Math.hypot(dx,dy);
  if(d<3)return prev;
  if(d>Math.min(w,h)*.42)return start;
  const u=dx/d,v=dy/d;
  return {...start,u,v,heading:prev.u*u+prev.v*v>.85}
 }
 let last37,token37='',time37=-Infinity;
 function anticipate(busy){
  const connection=globalThis.navigator?.connection,at=performance.now();
  if(!layers.pins||document.hidden||S<20||connection?.saveData||/2g/.test(connection?.effectiveType||'')){
   last37=undefined;token37='';Region29.ahead();return
  }
  const step=motion(last37,cx,cy,S,W,H,at);
  if(step===last37)return;
  last37=step;
  if(!step.heading){token37='';Region29.ahead();return}
  if(busy||at-time37<220)return;
  const distance=Math.min(W,H)*.55/S,x=cx+step.u*distance,y=cy+step.v*distance;
  for(const intl of [false,true]){
   const next=wanted(Packs30,Packs29,x,y,W/(2*S),H/(2*S),intl);
   for(const id of next){
    if(intl?targets.includes(id)||done.has(id)||jobs.has(id)||Date.now()<retries.get(id):Turkey20.has37(id))continue;
    const entry=Packs30.cells[id]||Packs29.cells[id];
    if(!entry||entry[1]>96000)continue;
    if(token37!==id||at-time37>5200){
     token37=id;time37=at;
     Region29.ahead((Packs30.cells[id]?'regions30/':'regions29/')+entry[0])
    }
    return
   }
  }
  // Only speculate against an already loaded index, never request a new one.
  if(typeof Atlas45!=='undefined'&&Atlas45.predict){
   for(const [id,url] of Atlas45.predict(x,y,W/(2*S),H/(2*S),wanted)){
    if(targets.includes(id)||jobs.has(id)||done.has(id)||Date.now()<retries.get(id))continue;
    if(token37!==id||at-time37>5200){
     token37=id;time37=at;Region29.ahead(url)
    }
    return
   }
  }
 }
 function follow(){
  const visible=layers.pins&&!document.hidden&&S>=20;
  const wantedNow=visible?wanted(Packs30,Packs29,cx,cy,W/(2*S),H/(2*S),true):[];
  if(visible&&typeof Atlas45!=='undefined'){
   const added=Atlas45.view(cx,cy,W/(2*S),H/(2*S),wanted);
   // Both catalogues share a single, bounded 3-request queue.
   if(added.length)wantedNow.splice(Math.min(1,wantedNow.length),0,...added)
  }
  targets=wantedNow;
  for(const [id,ctrl] of jobs)if(!targets.includes(id)){ctrl.abort();jobs.delete(id)}
  pump();
  return visible&&typeof Atlas45!=='undefined'&&Atlas45.pending()||targets.some(id=>jobs.has(id)||!done.has(id)&&!retries.has(id))
 }
 let names,loading=false,failed=false,searchID=0;
 function words(r){return normalize6([r[1],r[2],r[3],r[5],tr5.of(r[3]),en5.of(r[3])].join(' '))}
 function loadNames(){
  if(loading||names||failed)return;
  loading=true;
  fetch('regions30/'+Packs30.names[0],{signal:AbortSignal.timeout(18000),priority:'low'}).then(r=>{
   if(!r.ok)throw Error('index');return r.json()
  }).then(async rows=>{
   const ix=Speed28.index();
   for(let i=0;i<rows.length;i++){
    const r=rows[i];r[6]=words(r);ix.add(r[6],i);
    if(i%450===449)await (globalThis.scheduler?.yield?.()??new Promise(done=>setTimeout(done,0)))
   }
   names={rows,ix}
  }).catch(()=>{failed=true}).finally(()=>{
   loading=false;
   if(!results.hidden&&!near6&&!querying5&&$('#query').value)showResults()
  })
 }
 function search(q){
  const raw=normalize6(q).slice(0,120),parts=raw.split(' ').filter(k=>k&&!Places18.words.test(k));
  if(raw.length<3||!parts.length||/^[-\d., ]+$/.test(q))return '';
  if(!names){
   if(failed)return el('again30',T('Küresel dizini yeniden dene','Retry global index'),'more6');
   loadNames();return '<div class="sectiontitle" role="status">'+T('Yeni bölgeler taranıyor…','Searching more areas…')+'</div>'
  }
  const ids=names.ix.shortlist(parts),out=[];
  for(let j=0;j<(ids||names.rows).length;j++){
   const i=ids?ids[j]:j,r=names.rows[i];if(idx5.has(r[0])||!parts.every(k=>r[6].includes(k)))continue;
   out.push([i,normalize6(r[1])===raw?2:normalize6(r[1]).startsWith(raw)?1:0])
  }
  if(!out.length)return '';
  out.sort((a,b)=>b[1]-a[1]);
  return '<div class="sectiontitle">'+T('Küresel kayıtlar','Global records')+' · '+out.length+'</div>'+out.slice(0,15).map(([i])=>{
   const r=names.rows[i];return el('region30:'+i,'<i>'+ic('mosque',18)+'</i><span>'+esc(r[1])+'<small>'+esc(loc5({foreign:true,d:r[2],cc:r[3]}))+'</small></span>','searchrow')
  }).join('')+(out.length>15?'<div class="sectiontitle">'+T('İlk 15 sonuç · Aramayı daraltın','Top 15 · Refine search')+'</div>':'')
 }
 async function open(i){
  const r=names?.rows[i];if(!r)return;
  const tag=++searchID,q=$('#query').value;
  try{
   const data=await read(r[4]);
   if(tag!==searchID||results.hidden||$('#query').value!==q)return;
   const row=data.records.find(([o])=>dbKey(o)===r[0]);if(!row)throw Error('missing');
   if(orbitUI.active)orbitUI.flip(false);moveTo(add(row))
  }catch{if(tag===searchID&&!results.hidden)toast(T('Bölge yüklenemedi. Tekrar deneyin.','Could not load area. Please retry.'))}
 }
 async function locate37(id,key){
  if(!/^w[0-9q_-]+$/.test(id))throw Error('world cell');
  const cell=await read(id),row=cell.records.find(([o])=>dbKey(o)===key);
  if(!row)throw Error('missing');
  const i=add(row);if(i<0)throw Error('invalid');
  return i
 }
 return {loaded:id=>done.has(id),read,wanted,motion,visibleFirst,anticipate,locate37,follow,search,open,add45:add,retry:()=>{failed=false;showResults()}}
})();
if(typeof module==='object')module.exports=Geo30;
