const {review}=require('../tools/review127.cjs'),assert=require('node:assert/strict');
const a={version:127,record:'way:1564691715',category:'Künye',text:'Örnek',source:''};
assert.equal(review(a).status,'Kaynak iste');
assert.equal(review(a).id,review({...a,text:'Örnek '}).id);
assert.equal(review({...a,source:'https://example.org',category:'Fotoğraf'}).status,'Lisans ve bina kontrolü');
assert.throws(()=>review({...a,source:'javascript:alert(1)'}));
assert.throws(()=>review({...a,text:' '}));
assert.throws(()=>review({...a,record:'way:0'}));
assert.equal(review({...a,record:'way:999999999999'}).status,'Kimliği araştır');
