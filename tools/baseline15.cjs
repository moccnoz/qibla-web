const fs=require('node:fs'),path=require('node:path'),{execFileSync}=require('node:child_process'),{createHash}=require('node:crypto');
const root=path.resolve(fs.existsSync('dist/rows13.js')?'dist':'public/atlas'),at=n=>path.join(root,n);
const V=require(at('vision10.js')),R=require(at('rows13.js')),A=require(at('structure11.js'));
const labels=require('./labels10.json'),digests=require('./frames10.json'),extra=require('./extra13.json');
const samples=require(at('samples10.json')),old=require(at('results13.json')),assert=require('node:assert/strict');
const weights=n=>JSON.parse(fs.readFileSync(at('weights'+n+'.js'),'utf8').trim().split('=')[1].slice(0,-1));
const W=weights(10),B=weights(11),[dir,more,blind]=process.argv.slice(2);
function frame(file,check,size=480){
 const buf=fs.readFileSync(file);
 if(check)assert.equal(createHash('sha256').update(buf).digest('hex'),check,file);
 const pixels=execFileSync('magick',['-limit','memory','96MiB','-limit','disk','0',file,'-auto-orient','-resize',size+'x'+size+'>','-depth','8','-colorspace','sRGB','ppm:-']);
 const [head,w,h]=pixels.subarray(0,64).toString('latin1').match(/^P6\s+(\d+)\s+(\d+)\s+255\s/);
 return V.frame(pixels.subarray(head.length),+w,+h)
}
const m=require('./extra15.json'),N=require(at('niche14.js'));
const result=m.map(o=>{
 const im=frame(path.join(process.argv[2],o.hash+'.jpg'),o.sha256)
 const r=N.refine(A,im,R.predict(V,im,W,A.infer(im,V.predict(im,W),B)))
 return {hash:o.hash,group:'fresh',rows:r.rows.length,x13:r.x13,x14:r.x,cue:r.cue14}
})
fs.writeFileSync(path.join(__dirname,'baseline15.json'),JSON.stringify(result)+'\n')
