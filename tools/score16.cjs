'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const root=path.resolve(fs.existsSync('dist/head15.json')?'dist':'public/atlas'),at=n=>require(path.join(root,n));
const P=at('probe16.js'),old=at('results15.json'),samples=at('samples10.json');
const a=require('./audit15.json'),v=require('./audit16.json'),geo=require('./geometry16.json');
const prev=[...require('./audit14.json'),...require('./baseline15.json')];
const l=require('./labels10.json'),sets={...require('./labels15.json'),blind:require('./labels14.json')};
const out={items:[],catalogue:{},scores:{},cases:[],review:[],carpet:[]},groups={},presence=[],map=new Map();
const match=(x,t)=>x!=null&&t!=null&&Math.abs(x-t)<=.12000001;
function measure(rows,ratio,id){
 const s=rows[0];if(!s)return {angle:null,row:false};
 const [x,y,u,w]=s,slope=Math.atan2((w-y)*ratio,u-x)*180/Math.PI;
 const mid=(1-y-(.5-x)*(w-y)/(u-x))*420*ratio;
 return {angle:+slope.toFixed(2),row:!!l.rows[id]?.some(([d,h])=>Math.abs(d-slope)<=3&&Math.abs(h-mid)<=.04*420*ratio)}
}
for(const [i,d] of a.entries()){
 const {group:g,hash}=d,rec=v[i],p=prev[i];
 for(const o of [p,rec,geo[i]])assert.equal(o.hash,hash);
 assert.equal(p.rows,rec.live.support.length);
 const live=P.decide(d.live,rec.live,p.x14);
 live.lines=geo[i].rows.filter((_,j)=>live.keep[j]);
 map.set(hash,live);
 if(!d.held)out.catalogue[hash]=live;
 if(g==='asset')continue;
 const k=g==='archive'?samples[i].city:g,group=groups[k]??=[],id=group.length;
 if(d.held){
  const r=old.items[i],t=l.mihrab[r.id],q=P.decide(d.held,rec.held,r.x14);
  assert.deepEqual(measure(r.rows,geo[i].ratio,r.id),{angle:r.angle,row:r.row});
  const rows=r.rows.filter((_,j)=>q.keep[j]);
  out.items.push({...r,...q,x15:r.x,rows,front:match(q.x,t),...measure(rows,geo[i].ratio,r.id)});
  group.push({x:q.x,t})
 }else{
  const t=sets[k].centres[id];
  group.push({x:live.x,t,skip:sets[k].unsure.includes(id)});
  if(live.reviewX!=null&&!sets[k].unsure.includes(id)){
   const o=require('./extra'+({extra:13,blind:14,fresh:15}[k])+'.json')[id];
   out.review.push({id:k+' '+id,name:o.name||o.title||decodeURIComponent(o.img.split("/").at(-2)).replaceAll("_"," "),img:o.img,url:o.url||"https://commons.wikimedia.org/wiki/File:"+o.img.split("/").at(-2),by:o.by||null,license:o.license||null,link:o.link||null,t:t??null,x15:live.reviewX,x:null})
  }
  if(g==='blind'){
   const c=old.cases.find(o=>o.id===id);
   if(c)out.cases.push({...c,x15:c.x,x:live.x,reviewX:live.reviewX});
   if(!sets.blind.rowUnsure.includes(id))presence.push({yes:sets.blind.rows.includes(id),prior:p.rows>0,now:live.keep.some(Boolean)})
  }
 }
}
for(const [key,list] of Object.entries(groups)){
 const n=f=>list.filter(o=>!o.skip&&f(o)).length;
 const result={total:list.length,visible:n(o=>o.t!=null),unscored:list.filter(o=>o.skip).length,match:n(o=>match(o.x,o.t)),proposed:n(o=>o.x!=null),falseOnEmpty:n(o=>o.x!=null&&o.t==null)};
 out.scores[key]=[...old.scores[key],result];
 if(old[key]){
  const city=out.items.filter((r,i)=>samples[i].city===key),count=f=>city.filter(f).length;
  out[key]=[{match:count(r=>r.row),proposed:count(r=>r.rows.length),visible:count(r=>r.hasRow),falseOnEmpty:count(r=>!r.hasRow&&r.rows.length),total:city.length},result]
 }
 console.log(key,out[key]?.[0],result)
}
out.carpet=['prior','now'].map(k=>({match:presence.filter(o=>o.yes&&o[k]).length,falseOnEmpty:presence.filter(o=>!o.yes&&o[k]).length,visible:presence.filter(o=>o.yes).length,total:presence.length}));
console.log(out.carpet);
if(process.argv.includes('--write'))fs.writeFileSync(path.join(root,'results16.json'),JSON.stringify(out)+'\n');
else assert.deepEqual(at('results16.json'),out);
if(process.argv.includes('--feed')){
 const feed=at('evidence12.json');
 for(const r of feed.sites.flatMap(s=>s.rows)){
  const q=map.get(r.hash);
  assert(q);r.detector=16;r.probe16=q;
  r.pixels=Number(q.keep.some(Boolean))+2*Number(q.x!=null)
 }
 fs.writeFileSync(path.join(root,'evidence12.json'),JSON.stringify(feed)+'\n')
}
