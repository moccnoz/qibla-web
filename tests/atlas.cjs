const fs=require("node:fs"),assert=require("node:assert/strict"),load=n=>fs.readFileSync("public/atlas/"+n+".js","utf8");
const storage6=new Map(),localStorage={getItem:key=>storage6.get(key)??null,setItem:(k,v)=>storage6.set(k,v)};
const mock={},el5=()=>({style:{},classList:{toggle(){}},addEventListener(){},value:0,prepend(){},after(){}});
const orbitUI={supported:i=>[0,1,2,6].includes(i)};
const document={querySelector:s=>mock[s]??=el5(),createElement:el5,body:el5(),addEventListener(){}},innerWidth=1300,innerHeight=850,window=el5();
eval(['atlas-data','app','model','optics','interiors','review','lab','identity','world','map14','map9','evidence9','features','explore','compare','years','insights','compass','rank','report','feed9','inspection10','discovery12','radar12'].map(load).join(';\n')+`
W=1200;H=740;places=atlasData;
places.forEach((p,i)=>{calc(p);inputModel(p);idx5.set(dbKey(p),i)});
const globalRecords=JSON.parse(fs.readFileSync('public/atlas/global.json'));
importGlobal8(globalRecords);
console.log('records',places.length,'old',places.filter(a=>a.legacy!=null&&!a.foreign).length,'global footprints',places.filter(a=>a.foreign&&!a.unknown).length);
for(const [i,p] of places.entries()){
 selected=i;cardUI();
 const html=card.innerHTML+heading(p,76,140,.8,.6)+(p.unknown?'':analysisView(p)+facts(p)+evidenceView(p)+sourcesView(p)+threeView(p)+drawView(p));
 if(/NaN|undefined|Infinity/.test(html))throw Error(p.n+html.match(/.{0,60}(?:NaN|undefined|Infinity).{0,60}/)?.[0]);
 if(!p.aux)assert(Math.abs(Math.abs(sign(p))-p.delta)<.001);
 if(p.unknown)assert.equal(p.axis,null)
}
assert.equal(shape5([[1,1],[1,2],[1,3]],10),null);
assert.equal(shape5([[0,0],[0,.0002],[.0002,.0002],[.0002,0],[0,0]],1).axis,0);
assert.equal(coord5(NaN,2),false);assert.equal(coord5(1,200),false);
const cityData=JSON.parse(fs.readFileSync('public/atlas/cities.json'));assert(cityData.length>=34000);console.log(cityData.length,new Set(cityData.map(r=>r[1])).size);
for(const a of cityData){tr5.of(a[1]);assert(coord5(a[2],a[3]))}
for(const i of [0,1,2,6]){
 const {maquette,atelier}=require('../public/atlas/maquette.js'),frame=atelier(maquette(i,7),230);
 const closed=frame(0,0).slice(),mid=frame(0,.46).slice(),opened=frame(0,1).slice();assert.notDeepEqual(closed,mid);assert.notDeepEqual(mid,opened);assert.deepEqual(closed,frame(0,0));
}
const codes6={};cities5=cityData.map(r=>city6(r,codes6));
indexCities9(cities5);
for(const place of [cities5[0],cities5[155],cities5[23000],ids6.get(745044),ids6.get(360630)]){
 const near=p=>Math.abs(p.x-place.x)<55&&Math.abs(p.y-place.y)<90;
 assert.deepEqual(visibleCities9(place.x,place.y,55,90).filter(near),cities5.filter(near))
}
const snapshot12=JSON.parse(fs.readFileSync('public/atlas/evidence12.json'));
assert(radar12.apply(snapshot12));
assert.equal(new Set(places.filter(p=>radar12.eligible(p)).map(p=>p.atlasCity||'İstanbul')).size,14);
for(const s of snapshot12.sites){
 const p=places[idx5.get(s.key)],w={p,photos:[]};
 assert(radar12.eligible(p));feed9.merge(w);feed9.merge(w);
 assert.equal(w.photos.length,s.rows.length);assert.equal(archiveFor(p).length,0)
}
assert(!radar12.apply({...snapshot12,updated:'2100-01-01'}));
assert(!radar12.apply({...snapshot12,sites:[...snapshot12.sites,snapshot12.sites[0]]}));
const snapshot9=JSON.parse(fs.readFileSync('public/atlas/evidence9.json'));
assert(feed9.apply(snapshot9));assert.equal(feed9.data.count,snapshot9.items.length);
assert.equal(feed9.apply({...snapshot9,items:[]}),false);
for(const [id,key] of Evidence9.sites){
 const w={p:places[id-1],photos:[]};assert.equal(dbKey(w.p),key);
 feed9.merge(w);feed9.merge(w);assert.equal(w.photos.length,feed9.rows(w.p).length);
 assert.equal(archiveFor(w.p).length,0)
}
for(const [query,id] of Object.entries({'istanbul':745044,'İSTANBUL':745044,'istanubl':745044,'Londra':2643743,'London UK':2643743,'Mecca':104515,'Medina':109223,'Mekke':104515,'مَكّة':104515,'Kahire':360630}))assert.equal(match6(query)[0]?.id,id,query);
assert.equal(match6('Blue Mosque',false)[0],places[1]);
assert.equal(match6('Hagia Sophia',false)[0],places[2]);
assert.match(local5('41.1, 28.9'),/remote:0/);
assert.match(local5('istanbul'),/page6:m/);
assert.deepEqual(stats6([3,4,8,9,null].map(deg=>({deg})),4),{inside:2,unknown:1,median:6,n:4,rate:50});
assert.equal(stats6([],5).rate,null);
assert.equal(stats6([{deg:0}],5).median,0);
assert(Math.abs(metric6({lat:0,lng:179.99},{lat:0,lng:-179.99}).m-2223.9)<1);
view6={r:3000,t:15,tasks:[],notes:[]};
for(const id of [745044,323786,360630,2643743,304797,306571,747712,3191281,311046,750269,2950159,2988507,5128581,1850147]){
 const center=ids6.get(id),rows=area6(center,3000);
 assert(rows.every((x,k)=>x.m<=3000&&(!k||rows[k-1].m<=x.m)));
 assert(!/undefined|NaN|Infinity/.test(panel6(center,0)));
 console.log(center.n,stats6(rows,15).n);
}
assert.equal(historic6(places[6]).axis.toFixed(1),"137.0");assert.match(mosque6(places[6]),/2008/);assert.equal(historic6(places[1]),null);
for(const p of places)if(!p.aux)assert(!/undefined|NaN|Infinity/.test(mosque6(p)));
assert.equal(year7('537'),537);
assert.equal(year7('28.05.2021'),2021);
assert.equal(year7('C15'),null);assert.equal(year7('2099'),null);
assert.equal(time7(places[2]).group,7);
assert.equal(time7(places[0]).year,1550);
assert.equal(time7(places[1]).open,'1616');
assert.equal(time7({tags:{start_date:'537'}}).group,0);
assert.equal(time7({tags:{start_date:'1923'}}).group,4);
const sample=sample7('all');console.log('sample',sample.length,eraLabel7().map((t,i)=>[t,sample.filter(s=>s.date.group===i).length]));
assert.equal(sample.length,742);assert.equal(sample.filter(o=>o.sector<0).length,0);
assert.equal(heading7({alpha:90,absolute:true}).angle,270);
assert.equal(heading7({alpha:90,absolute:false}),null);
assert.equal(heading7({webkitCompassHeading:70}).angle,70);
assert.equal(heading7({webkitCompassHeading:70,webkitCompassAccuracy:-1}).error,'weak');
assert.equal(heading7({alpha:15,absolute:true,beta:40}).error,'tilt');
assert.equal(heading7({alpha:30,absolute:true},90).angle,60);
assert.equal(smooth7(359,1,.5),360);
assert.equal(smooth7(1,359,.5),0);
const ranked8=rankings8(core8.map(id=>ids6.get(id)),5000,15,10,'rate');
assert.equal(ranked8.ranked.length+ranked8.small.length,14);
assert(ranked8.ranked.length&&ranked8.small.length);
assert(ranked8.ranked.every((x,i)=>x.n>=10&&(!i||ranked8.ranked[i-1].rate>=x.rate)));
assert(ranked8.small.every(x=>x.n<10&&!x.rank));
assert.equal(summary8([],15).avg,null);
const req8={scope:'one',t:15,when:'2026-12-25T11:00:00Z'};
selected=6;
const one8=buildReport8(req8);
assert.equal(one8.rows.length,1);assert.equal(one8.summary.n,1);
assert.equal(one8.rows[0].axis.toFixed(1),baseBearing(places[6]).toFixed(1));
const all8=buildReport8({...req8,scope:'all'});
assert.equal(all8.rows.length,742);
assert.equal(all8.summary.packaged,742);assert.equal(all8.summary.extra,0);
const extra8=reportRow8({n:'Test',lat:0,lng:0,type:'way',id:-10,aux:true,q:100},15);
assert.equal(extra8.within,null);assert.equal(extra8.deg,null);
const mix8=summary8([...all8.rows,extra8],15);
assert.equal(mix8.extra,1);assert.equal(mix8.unknown,1);assert.equal(mix8.rate,all8.summary.rate);
const probe8=places.length;
add5({type:'point',id:0,n:'GPS',lat:40,lng:29});
assert.equal(buildReport8({...req8,scope:'all'}).rows.length,742);
idx5.delete('point:0');places.length=probe8;
assert.equal(all8.summary.n+all8.summary.unknown,742);
assert(!all8.rows.some(r=>r.id.startsWith('point:')));
assert.equal(buildReport8({...req8,scope:'city',r:5000,center:ranked8.ranked[0].city}).summary.n,ranked8.ranked[0].n);
assert.equal(csvCell8(' =2+3')[1],"'");
assert.match(htmlReport8({...one8,title:'<script>'},''),/&lt;script&gt;/);
console.log('Ranked',ranked8.ranked.length,'below threshold',ranked8.small.length,'report',all8.summary);
const records6=globalRecords.filter(x=>x[0]==='Ankara').map(x=>x[2]),center6=ids6.get(323786);
keep6({...center6,type:'point'},3000,records6);
assert.equal(snapshot6().length,0);
keep6(center6,3000,records6);
assert.equal(snapshot6().length,1);
assert.equal(snapshot6(Date.now()+time6).length,0);
const total6=places.length;restore6();assert.equal(places.length,total6);
assert(cacheNote6(center6,3000));assert(!cacheNote6(center6,1000));
assert(!query6(center6,3000).includes('nwr'));
assert(query6({...center6,type:'point'},3000).includes('nwr'));
(async()=>{
 const sent=[];
 const fetch6=globalThis.fetch;
 globalThis.fetch=async url=>{
  sent.push(url);
  if(sent.length===1)return {ok:false,status:503};
  return {ok:true,json:async()=>({elements:records6,remark:'limited'})}
 };
 try{
  const rows=await osm5(query6(center6,3000),new AbortController().signal);
  assert.equal(rows.length,22);assert(rows.partial);assert.equal(sent.length,2);
  assert(decodeURIComponent(sent[1]).includes('around:3000,39.91987,32.85427'));
  const controller=new AbortController();controller.abort();
  await assert.rejects(osm5('',controller.signal));assert.equal(sent.length,2);
  console.log("pass · cache expiry, area selection, provider fallback and cancellation");
 }finally{globalThis.fetch=fetch6}
})().catch(e=>{console.error(e);process.exitCode=1});
`);
