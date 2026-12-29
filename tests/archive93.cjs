// Replay existing candidate annotations. No pixel inference or tuning here.
const assert=require('node:assert/strict'),fs=require('node:fs'),vm=require('node:vm');
const read=n=>fs.readFileSync('public/atlas/'+n,'utf8');
const M=vm.runInNewContext(read('optics.js')+read('process68.js')+';Multi77');
const sites=new Map(JSON.parse(read('samples10.json')).map(o=>[o.hash,o]));
const items=JSON.parse(read('results23.json')).items;
assert.equal(items.length,89);
assert.equal(new Set(items.map(o=>sites.get(o.hash).key)).size,8);
function replay(group,ratio){
 const accepted=group.filter(o=>M.repeated(o.rows,ratio,1));
 const count=(a,f)=>a.filter(f).length;
 return {total:group.length,visible:count(group,x=>x.hasRow),match:count(accepted,x=>x.row),
  wrong:count(accepted,x=>x.hasRow&&!x.row),falseAlarm:count(accepted,x=>!x.hasRow),noPair:group.length-accepted.length}
}
// Source aspect ratios are absent. Show dependence on the assumed ratio.
for(const ratio of [.5,2/3,1,1.5,2]){
 const r=replay(items,ratio);console.log(ratio,r);
 assert.equal(r.visible,36);assert.equal(r.falseAlarm,2);assert.equal(r.wrong,2);
 assert.equal(r.match,ratio===.5?28:29)
}
for(const site of new Set([...sites.values()].map(o=>o.key)))
 console.log(site,replay(items.filter(x=>sites.get(x.hash).key===site),1));
const a={date:'2020-01-01',hash:'a'},b={date:'2020-01-02',hash:'b'};
const frame=(o,fit=true)=>({o,fit});
assert.equal(M.coverage([frame(a),frame(b)]).groups,2);
assert.equal(M.coverage([frame(a),frame(b),frame({...a,date:b.date},false)]).groups,1);
assert.equal(M.coverage([frame(a),frame({...b,date:a.date})]).groups,1);
assert.equal(M.coverage([frame({...a,date:'2022-02-30'}),frame({hash:'c'}),frame({date:a.date})]).groups,0);
assert.equal(M.coverage([frame(a,false),frame(b)]).fits,1);
