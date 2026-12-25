const fs=require('fs'),assert=require('assert/strict'),l=require('./labels14.json'),a=require('./audit14.json').filter(o=>o.group==='blind'),m=require('./extra14.json');
assert.equal(a.length,200);assert.deepEqual(a.map(o=>o.hash),m.map(o=>o.hash));
const trial={total:a.length,categories:new Set(m.map(o=>o.name)).size};
for(const k of ['x13','x14','rows']){
 const isRow=k==='rows',skip=isRow?l.rowUnsure:l.unsure;
 const s=trial[k]={unscored:skip.length,visible:0,match:0,proposed:0,falseOnEmpty:0,allProposals:0};
 a.forEach((p,i)=>{
  const yes=isRow?p.rows>0:p[k]!=null;
  if(yes)s.allProposals++;
  if(skip.includes(i))return;
  const visible=isRow?l.rows.includes(i):l.centres[i]!=null;
  if(visible)s.visible++;
  if(!yes)return;
  s.proposed++;
  if(!visible)s.falseOnEmpty++;
  else if(isRow||Math.abs(p[k]-l.centres[i])<=.12000001)s.match++
 })
}
console.log(trial);
const target=fs.existsSync('dist/results14.json')?'dist/results14.json':'public/atlas/results14.json',j=JSON.parse(fs.readFileSync(target));
if(process.argv.includes('--write'))fs.writeFileSync(target,JSON.stringify({...j,trial})+'\n');
else assert.deepEqual(j.trial,trial)
