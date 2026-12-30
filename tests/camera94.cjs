const assert=require('node:assert/strict'),fs=require('node:fs'),vm=require('node:vm');
const {camera94}=require('../public/atlas/discovery12.js'),live=require('../public/atlas/live67.js');
const metadata=values=>Object.entries(values).map(([name,value])=>({name,value}));
const example={FocalLength:'28/1',FocalPlaneXResolution:'3456000/907',FocalPlaneYResolution:'2304000/595',FocalPlaneResolutionUnit:2,DateTimeOriginal:'2011:09:15 06:05:02'};
const info={width:2304,height:3456,metadata:metadata(example)};
assert.deepEqual(camera94(info),{date:'2011-09-15',f:null,focusHint94:44.2});
assert.equal(camera94({...info,extmetadata:{DateTimeOriginal:{value:'2010-01-01'}}}).date,'');
for(const day of ['2025-02-29','2039-12-31','2024-10','2010-01-01 / 2011-02-01']){
 assert.equal(camera94({metadata:metadata({DateTimeOriginal:day})}).date,'')
}
for(const value of ['28.5junk','28/0','28 mm fake',11,255,0,''])assert.equal(camera94({metadata:metadata({FocalLengthIn35mmFilm:value})}).f,null);
const s=require('../public/atlas/samples10.json')[0];
const page={title:'File:'+s.title,ns:6,imageinfo:[{...info,metadata:metadata({...example,FocalLengthIn35mmFilm:'27/1'}),thumburl:s.img,sha1:s.hash,descriptionurl:s.url,extmetadata:{Artist:{value:s.by},LicenseShortName:{value:s.license},LicenseUrl:{value:s.link}}}]};
const o=live.classify({key:s.key,name:'Suleymaniye Mosque'},page,'interior');
assert.equal(o.date,'2011-09-15');assert.equal(o.f,27);assert.equal(o.focusHint94,null);
// Exercise the same binary parser that runs before local image decode.
const lab=fs.readFileSync('public/atlas/lab.js','utf8');
const parse=vm.runInNewContext(lab.slice(lab.indexOf('function localFocus94'),lab.indexOf('async function loadLocal'))+';localFocus94');
function fixture(le,f){
 const buf=Buffer.alloc(44),u=(p,x)=>buf[le?'writeUInt16LE':'writeUInt16BE'](x,p),b=(p,x)=>buf[le?'writeUInt32LE':'writeUInt32BE'](x,p);
 u(0,le?0x4949:0x4d4d);u(2,42);b(4,8);u(8,1);u(10,0x8769);u(12,4);b(14,1);b(18,26);
 u(26,1);u(28,0xa405);u(30,3);b(32,1);u(36,f);
 return buf
}
for(const le of [true,false])for(const f of [0,11,12,35,250,251]){
 const t=fixture(le,f),x=t.toString('hex');
 for(const hex of ['ffd8ffe10034457869660000'+x+'ffd9','89504e470d0a1a0a0000002c65584966'+x+'00000000','524946463800000057454250455849462c000000'+x]){
  const bytes=Uint8Array.from(Buffer.from(hex,'hex'));
  assert.equal(parse(bytes.buffer),f>=12&&f<=250?f:null);
  assert.equal(parse(bytes.slice(0,-10).buffer),null)
 }
}
assert.equal(parse(Uint8Array.from(Buffer.from('ffd8ffe1000a457869660000'+fixture(true,35).toString('hex'),'hex')).buffer),null);
console.log('camera94 OK');
