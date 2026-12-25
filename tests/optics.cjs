const assert=require('node:assert/strict'),fs=require('fs'),vm=require('vm');
const engine=vm.runInNewContext(fs.readFileSync('public/atlas/optics.js','utf8')+';Optics');
const {solve,project,wrap,diff,evaluate}=engine;
const R=Math.PI/180;
function synth(theta,tilt,roll,f){
 const w=1200,h=800,F=f*Math.hypot(w,h)/Math.hypot(36,24);
 function point(x,y,z){
  const a=tilt*R,b=roll*R,k=F/(z*Math.cos(a)+y*Math.sin(a)),u=x*k,v=k*(y*Math.cos(a)-z*Math.sin(a));
  return [w/2+u*Math.cos(b)-v*Math.sin(b),h/2+v*Math.cos(b)+u*Math.sin(b)]
 }
 const row=(angle,z)=>[-1,1].flatMap(i=>point(i*1.5*Math.cos(angle*R),1.35,z-i*1.5*Math.sin(angle*R)));
 const lines=[...[-1.4,1.4].map(x=>[...point(x,-.3,5),...point(x,1.35,5)]),row(0,5.5),row(theta,4.3),row(theta,4.9)];
 return {w,h,f,lines,ref:148,err:2}
}
let count=0;
for(const theta of [-36,-20,-9,0,8,22,35])for(const tilt of [0,3,7,11])for(const roll of [-9,0,6])for(const f of [17,23,26]){
 const o=synth(theta,tilt,roll,f);
 const {segments,back}=engine.plan(o);
 for(const [i,segment] of segments.entries())for(const [j,p] of segment.entries()){
  const [x,y]=back(...p);
  assert.ok(Math.hypot(x-o.lines[i+2][2*j],y-o.lines[i+2][2*j+1])<1e-6)
 }
 for(const [[x,y],[u,v]] of segments.slice(1))assert.ok(Math.abs(Math.atan2(v-y,u-x)/R-theta)<1e-6);
 const tiltWall=project({...o,lines:[...o.lines.slice(0,2),o.lines[3],o.lines[2]]});assert.ok(Math.abs(tiltWall.wallYaw-theta)<1e-6);
 const r=project(o);assert.ok(Math.abs(r.delta-theta)<1e-6);count++;
}
let example=synth(8,7,0,23);assert.ok(Math.abs(solve(example).axis-156)<1e-5);assert.ok(Math.abs(solve({...example,flip:true}).axis-336)<1e-5);
assert.throws(()=>solve({...example,f:''}));
assert.throws(()=>solve({...example,lines:[example.lines[0],...example.lines.slice(0,3)]}));
const obs=(axis,uncertainty=2,confirmed=true)=>({axis,uncertainty,confirmed});
assert.equal(evaluate([obs(358),obs(2)],0,15).kind,'inside');
assert.equal(evaluate([obs(148),obs(164)],151,15).kind,'conflict');
assert.equal(evaluate([obs(140,5)],151,15).kind,'boundary');
assert.equal(evaluate([obs(331)],151,15).kind,'outside');
assert.equal(evaluate([obs(151,1,false)],151,15).kind,'unknown');
assert.equal(evaluate([obs(151,1)],151,15).kind,'inside');
assert.equal(evaluate([],151,15).kind,'empty');
console.log(count,'ideal camera projections + ambiguity, uncertainty, disagreement and missing-data tests passed');
