'use strict';
const fs=require('fs'),path=require('path'),assert=require('assert/strict');
const root=fs.existsSync('dist/head15.json')?'dist':'public/atlas';
const read=name=>JSON.parse(fs.readFileSync(path.join(root,name+'.json')));
const write=(name,data)=>fs.writeFileSync(path.join(root,name+'.json'),JSON.stringify(data)+'\n');
const head=read('head15'),archive=read('results14'),samples=read('samples10'),audit=require('./audit15.json');
const labels=require('./labels10.json').mihrab,labelSets={...require('./labels15.json'),blind:require('./labels14.json')};
const old=[...require('./audit14.json'),...require('./baseline15.json')];
const lists={blind:require('./extra14.json'),extra:require('./extra13.json'),fresh:require('./extra15.json')};
const match=(x,t)=>x!=null&&t!=null&&Math.abs(x-t)<=.12000001;
const pick=([x,y,s])=>s>=head.threshold?x:null;
const report={items:[],scores:{},catalogue:{},cases:[]};
const buckets={};
for(const [i,d] of audit.entries()){
 assert.equal(d.hash,old[i].hash);
 const group=d.group,key=group==='archive'?samples[i].city:group;
 const list=buckets[key]??=[],id=list.length;
 const [peakX,peakY,score]=d.held||d.live,x=pick(d.held||d.live);
 if(group==='archive'){
  const r=archive.items[i];assert.equal(r.hash,d.hash);
  const t=labels[r.id],front=match(x,t);
  report.items.push({...r,x14:r.x,x,front,score15:score,peakY,features11:r.features11.filter(f=>f.type!=='m')});
  list.push({t,x,x14:r.x,x13:r.x13})
 }else{
  report.catalogue[d.hash]=[x,peakY,score];
  if(group==='asset')continue;
  const l=labelSets[group],o=lists[group][id];assert.equal(o.hash,d.hash);
  const t=l.centres[id],{x13,x14}=old[i];
  list.push({t,x,x13,x14,skip:l.unsure.includes(id)});
  if(group==='blind'&&t!=null){
   report.cases.push({id,name:o.name,img:o.img,url:o.url,by:o.by,license:o.license,link:o.link,t,x,x13,x14,peakY,score})
  }
 }
}
function stats(list,k){
 const rows=list.filter(r=>!r.skip),n=f=>rows.filter(f).length;
 return {total:list.length,unscored:list.length-rows.length,visible:n(r=>r.t!=null),match:n(r=>match(r[k],r.t)),proposed:n(r=>r[k]!=null),falseOnEmpty:n(r=>r.t==null&&r[k]!=null)}
}
for(const [key,rows] of Object.entries(buckets)){
 if(key==='asset')continue;
 const scores=['x13','x14','x'].map(k=>stats(rows,k));
 report.scores[key]=scores;
 if(archive[key])report[key]=[archive[key][0],scores[2]];
 console.log(key,scores.map(s=>[s.match,s.visible,s.proposed,s.falseOnEmpty,s.unscored]))
}
if(process.argv.includes('--write'))write('results15',report);
else assert.deepEqual(read('results15'),report);
if(process.argv.includes('--feed')){
 const feed=read('evidence12'),map=new Map(audit.map(o=>[o.hash,pick(o.live)]));
 for(const r of feed.sites.flatMap(s=>s.rows)){
  assert(map.has(r.hash)&&Number.isInteger(r.pixels));
  r.pixels=(r.pixels&1)+(map.get(r.hash)!=null?2:0);r.detector=15;r.niche15=map.get(r.hash)
 }
 write('evidence12',feed)
}
