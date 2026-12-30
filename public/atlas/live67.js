// Resolve one public building at a time. Source coordinates are never device coordinates.
const Live67=(()=>{
 const E=typeof Evidence9==='undefined'?require('./evidence9.js'):Evidence9;
 const D=typeof Discovery12==='undefined'?require('./discovery12.js'):Discovery12;
 const P=typeof Places18==='undefined'?require('./places18.js'):Places18;
 const profile=typeof Profile69==='undefined'?require('./profile69.js'):Profile69;
 const photos=typeof Photo73==='undefined'?require('./photo73.js'):Photo73;
 // Back off only the host that signaled a limit. Other sources remain usable.
 const cooldown=new Map();
 const rules=typeof Holds67==='undefined'?require('./holds67.js'):Holds67;
 // Rejected V66 covers: indoor view, hidden facade, unclear building and name conflict.
 const rejectedCovers=new Set([
  // V73 rejected as covers only. Interior evidence is independent.
  'c9c47fe4dc61f4e8cc5a2917aaf7c196618debee',
  'b5af505ec807b704805f7a34d0af1e06389442bc',
  '380e5e3ef137fca150789822644a9914897ed97d',
  'e3fead5ff7bc85e1638d5ea4a4f123b087cbc45f',
  'c0911f60c9bfac4dabe792ba4c878a9f0e6a19fd',
  'be7510de9df96fc7c9e88cc82d3f152f43ff42bc',
  'ced1626bd2ca56828780af8c9848283849c6cd57',
  'e1da793f70da99157f8eeb14769f896622859535',
  'c7bdf0bd7abb3f6a63ae914a0289dabc9f28ceaf',
  '025682105dbde038614276cd041ff50fc699b423',
  'c919a59a8de55417d416fb773a39be218ac0d380',
  '9f6d0dac564e38dc54a00b3737828c53c9825b4e',
  '6641b11fb8796cdb2ed70d6865a114942e4fcb41',
  '3ba8979347cdb9c8206ee8a6182f53e48d327064',
  '394a2ae2db8d42a663e2728829599852bc9699cf',
  'f349cd94641b9ed5557a768e94421f3fd45aa58b',
  'c190e57416e254eb3efaeb171095104a6644b4e0',
  'f3c5c1fbf1a496685d47d08da5e3b817971b0edd',
  '376c1bcc6a82e1a2bea8a6fb4e76d0d6b2f48cdc',
  '0564dee63b7522fec9f0016e37f50d84cff5a9fc',
  'c9fd5a50688c23af21843b142d4de1df99512004',
  'af27012cf96f637f4218827f6a193244f90dfcf8',
  'c911329eb96a97a0448c7b2c23f2100b2208d281',
  '2551949a9a58bd8d10582c259990827ba11e75df',
  '67641f6702c7c01c298f954eb2c8c92a00e60e00',
  '1f7243e5b4e24cd9d8e46f54354fb53d34131325',
  '33a1c8ca7a5ba5e9ecc120a85523d93a463e2074',
  '6fb9d28d144cdfa4d30b500ef53f8c9d08f0852d',
  '63b2ec3e07361dacf23637457174a8b84cc0f050',
  'e00dff7e5b16ced6122b2ef1fdf42dc899cbe7d7',
  '10e5aaede00e207133ddaea07b6a88f7d3bbb51b',
  '0c48fa712f6862dd0d2f236f4d0d340cae557e28',
  '082f2ba93182eba9c4ccaf4b3f8392c76127a51e',
  '84ba15a3861c9fbfff1736bee104a59c26a257fc',
  'c1da54b37a765732f7ebf9700c47a6470a7d4b08',
  '65164be8c8efb1d46b2683ed2649422acc9c6579',
  '4697678523d4211686d013345138e0db94440a2d',
  '2f0943d1fac4d0362772c1d6e0f514ae660d2490',
  '8c5a44b78d6c8ae42ac57db2616155a71293016f',
  '9c0ee67b1dc6741311e867d82a7f0f60284637c0',
  '0b326b5a2a76d6bfc464f5e0e6cfba4463989f24',
  '59d47c61175c7b2ab4d99a246789fd84475e50e6',
  'f8c96cdc2db754b98714ad8a8c7555e09a17b5dc',
  '640ca66c40d83624e06cd0bc32b41c042950a4c1',
  '08117ce2370a277c12c3fc1e22f2f9ebb9be8562',
  '72ce123fd25f80ca3a70940614b7a06545ab581d',
  'f6132cb7f0c0a0159252a97254eeec59285b2d41',
  'e3990e9523c40921a771053a65db808fdb2b411b',
  'f62682a0ddced7f1e515febc815a1a8c9d633baa',
  'c319340160c0a00ee8fc72d66fa768f163266222',
  '08aef4bd4d65675ae3503b1c85b0a94fd8a3a3f4',
  '170fc918b5fa8232652ff58484431a14d4641180',
  '8f89ef2154deffdc696b8e688244c93e8b71ab77',
  '0c7285bfd0b81c22c0bddc52d1d4c25051478c7e',
  '1fdfa2b44d2b600ec65a7728bf7ab09f638cdb03',
  '51ce8f6462893a3fac9e22e4d1aacdc33f64354f',
  '167f55e4c42041aa481c859c5952208ed62cd12f',
  '8c829dc74b0980553819619eb0664fc2c4b03721',
  '00c880b1c79eda1040f9ab1a6ece7b8356ba1b6b',
  '683104e4367799801e78bc7466d062b6a98ac447',
  '11eab3aaadf02546d91d48bf7638ddae8b316e3b',
  'f36027ba5820d518b1fc8d1064c0a3c1553c3487',
  '078c61196ac37b515a14f2e3266a17cb5bf84d16',
  '85cf09aeb07cbb0e88283dbd03a46730ed5c86c2',
  'defdc8fd3643364c3aeeec688519aef867dc464b',
  '3bdbb2732116c1d689a1aa0970e32fac9a02853c',
  '6534df7141fd95d631dbc1e6e14db29b12b9b353',
  '629977595d60b4a045b5feae9f10fc72ea1058e3',
  'aa9ef9bf6f0082485d66d01f60d06f6c0900dde5',
  'c459bac7fdd403cd985e7560a95bf7b40a1ae8f5',
  '05ae3f05f2547aba2c9fde271d38b49c02cc5e90',
  '3e9139f4a12774932c4d61da42f46b48de9a8155',
  '9089047d7fc3591713f7717f08e225c94a66d90a',
  'c9a5ec301654e116f23d258bec06791fb4b85208',
  'a2dd46aa4e5b33682ece4573f361f41699a05473',
  '1c2f014dc1934ba7357f5e67c233a99be43ebadd',
  '38de4c08a5ff50b5c54565310ae756543e83b8a9',
  '29d390b9e202a45ef8d61760439961f730b5f74c',
  '065e664778ca10fa29852aacd042753e3e72c9f6',
  'bb6234c76cfe4e5b6d3c670a021b0ea1606ab16a',
  '727c84a3e771ec2572a39abb1eeba3798ffaf48e',
  'a42d7793d4199a1698a5b67c6dc20bdc82f88139',
  '53137e016a9cd56e975438ee1aad297208fc944d',
  '1279f859a0041d72b5de19e23001811755b0c247',
  '6aefd2806ecab1a911f8489d8c997569160c2114',
  '3f39f4dd32f6297e391b5322c7b1170c3b7b8f9e',
  '32611eb3c39ad7aecdd0f6bf53eb54e8d4f13bba',
  '96f1e86f710e97c563aa09783105ddc1309f5032',
  '141c8a26c7e2160e7e255b9d7c8ce46d6d3f0006',
  '89f5ccba54c93b09176f4825a77ae325059f5db8',
  'bc23aa4dd92f9285c4c355823b7ec8328bf50dcd',
  '1ecc0f44414628246ed8be2fa7b081f04cd47931',
  '185ed271c9cd49cc8c6a3f88531268ebf5380dcb',
  '0486d7e86cbca743223332dfd9eb107bac407269',
  '38a798c603891374887ae75d2e8a488fac1d0227',
  'a0fb3feb7663c6a106eb082d73bfc71209bc5559',
  'e18668234a71dc8084c1042919a398161f25cdc4',
  '9e91472a22d6af56cbbeb053a439d5b00433ce78',
  '2bdc2d446f21582fb1138b1100b9d82fae072485',
  '3d53f71000d42413113cc34638e04067bcead054',
  // V72 reviewed detail and interior photos. Only block use as covers.
  '531d15c7bd98105aaa8af993a6e1af32f61b65cd',
  '822e96a20df93dfc24fb8c7259e448f15caaf158',
  'c1289e415304bb2255bcfbf0c59480300eacb21a',
  '588fb525c9900a0ea96f4d1eb84e7855ad24c296',
  'd2690f3667a648527dfe7eb59f35c5d8b3ed31fe',
  '2c749bcbca2b6038f18149c60ccde353c25e956f',
  '9affd829f1d9dea3c73d2b58fe10d365328da877',
  '5f1190e41a3d42dfb1ef39c7f26f18023063dc00',
  '06a85e5d929d3270335befd1b69385876493809f',
  '4fadbd2564b1714b9674c06bc2b72dc8b7244af6',
  '3f4cd1c2ee2d086c4f20e38cfaa991325fe46504',
  '01b9d90c0aaa82f68962e675998e66c2e4ed152f',
  'ce613ca28aaf05d21d0e347cc1a8c2c2ac9144f3',
  '5e69610310af04caf74748d6169b39c6961db17f',
  'afaf922799dd399b5cb289933e9cd66b686b2225',
  '7b1f2000853ab60effdd076b0abc3dd5838839f1',
  'c8cc41cb0ca67e71a215e26f890410f30d84fbe1',
  'f9082007316915ec302c4ce4466d93da4876babd',
  '6daf829ca6bd41323bb25030596a6fad44b90069',
  '7bfcfd71619efda19ca7d49f9eaaf66bf9c95443',
  '423fb1d6dbd89fd517fc67cbbd3096b87773a3fb',
  'd75877769d999767f49829ad38be11236e07ba88',
  'd628b238381b481cc2fd6bb5acb0e96153aaea3a',
  'fa972131d7b827b872f686110b312b3640cb302f',
  '6cab8318ea57ca5f60c20b4597d36e6de4b7821f',
  '90cb4041978048f48a1334be6822e4e0caeedc61',
  '10c933834462a5d6c026fb1f0f5f8211aad60ad6',
  'b4f5e0404269f74cea014fb250e37999bf1d42ab',
  '028f4e44b679e5486d98b1e3e5d0fd923a4de8cc',
  '06d8d88fb41546ccbb6249947a6602d060c15845',
  '1d3b8e2eefac52fb945810cc49bd0afc4d64356d',
  '97da282865bca0c4a5fc8b402dfaf0a676a8ce40',
  '36a80d8b3ee90fbb9226d005a2ffccdf65f90ef5',
  'a660ad236f299142327219695cbf8fb342967474',
  '15c71e9806a043081fce123507bcf6fe58231663',
  '27f9704f70a5ecaf3ef056bd2fc5543b5933c75e',
  'f98ddfb125ad42589e59636edbb19561ed529529',
  '8c85a3ca2ae06286b7d10f7716acc24a1b5d0bf9',
  '5069809e83d8f6f3ecaac00136cf2eac9131db60',
  'd7915ed2ee79ba8a6744e3bed494ea377fbcf541',
  '835b6807f45f2dc16c4e82c0170434814818deca',
  '83719db2f721600feacc50df3e8052de1c329697',
  'f4eea504758f05d5dbbe8fdac45a6ba748a60c40',
  'e29a296978a7d6dd20bb24999402a4974bbacf16',
  'e2c083c8ec731985ffcb1fba60e93a38302428f0',
  'ab4774224c06d4551cc1f0fc70fffe067a7ab92d',
  '1e96202541759554c92edb21f39c41fd616d41d1',
  'a44db5b723752dfa27c9029e3a080f19e136f7ca',
  '3f3632a47fdd34db4cfb44877c36ee27b1011d31',
  '1e6b658200c47b000a2a948cdc7b549d8e0fd75e',
  'acb4be3e9108f1f6e671f8b2c9f610095b791210',
  '01c7a0d5dcf69949196a5993eee5dc815c236488',
  'e105646b3510b3f9d74754172f1572b4a0e013e9',
  'c953c0bd6d607ffda44cfc11501727bc8b34aafe',
  '85b7f10f744e44b3c268e269f79c4543b239581d',
  '4d44fc15e984c314d910488eb0fb189bb75c4454',
  'b34c6d6f92f56d3801fa4c33f36a21688ca06bf3',
  'e1e0eadf77945757e77b1fda6fae95f33807044a',
  'd8d881bbb8fe4a8c18dc999d747da6b14e560471',
  '3037e7f8ccd4ce2ecb61f78ce2b066b3d0524994',
  'e0027d7e9bf883d5f6c3bb58560cebb6f7955c91',
  '371f99fb9d281da2b7aef5878afa6d1ac5d07983',
  // V72 inspected images: carpet hall and entrances, not facade photographs.
  '9e752399f3b841460ce9253867e294b530ed2207','0a9cac3e21b9d2378c5551c1ff186cc439a2c0d5','096b19e802a1a5e35a60030bf4b39e811e0c9c98',
  // Sample review: obscured, interior, distant, night detail or gateway.
  '7e710b262ababda0a41cdc33bd728567be059fd1','d91409be85402204d45a9dc82b17312e8b50b02f',
  '9db8bce225d8070ad879c72f41044fac85a4f2d5','d95b5eee5fbe3594eba27c865a41a53e07e9e439',
  'dd4d87b57a8ec362158a09cef63b4036cd649702','fda22be7c83dd72fae8a5c55dbecec51948d98ce',
  '961d6d0c071179860dc52e898abd02fd505f85e1','5c29a87dbb76ef8c1f7fc0459362a57ec8218886','51c1925209c1b088c869a0c88cf66d8a76888713','5c47eda2a4e8dd37fa3634b9727aa9dd6be41167']);
 const held=new Set(rules.held),sites=new Set(rules.sites),decisions=new Map(rules.allow.map(([hash,key,kind])=>[hash,{key,kind}]));
 function permitted(key,o,kind){
  const d=decisions.get(o.hash);
  return !(kind==='exterior'&&rejectedCovers.has(o.hash))&&!held.has(o.hash)&&(!d||d.key===key&&d.kind===kind)&&!(kind==='interior'&&sites.has(key))
 }
 const rear=o=>/entrance side|towards (the )?(entrance|back)|rear wall|back wall|exit side|giris tarafi|giris yonu|arka duvar|entree principale/.test(P.fold(o.title||''));
 // Manual rejection masks for this batch only. They add no positive evidence.
 const falseRows77=new Set([
  '67bb8f5211e91cc4362ddaee44e23bfde9db6947',
  '5234361f6626316f4dc768d4e6cb4013705f52e7',
  '6501dc85fdf06a651182b0fa8329487a5551e55f',
  '77a349e4d1f6f83619c921ce456fec85f69f55d5',
  '2433cfbeb8d99e8a2d51869305bfb0299613a309'
 ]);
 const falseNiche77=new Set([
  '67bb8f5211e91cc4362ddaee44e23bfde9db6947',
  '340601848ec45cc72e0ee378f8b599dbd25d9763',
  '6501dc85fdf06a651182b0fa8329487a5551e55f',
  '4fcda10c8abc67b7fbaffcd2ee8d1d8af0aa2195',
  '9b050bd07e1609cebc36e26304e44e6c2beb8ddb',
  '3648261c1592a5e5722a0b9d0cecc421fa4d9862',
  '02a82ae69aafd31b871e0c60f37ac3cebaaa4f60',
  '16cc7d58eb9071a75d8277d136c9ce8961917460'
 ]);
 function screen(o,pred){
  if(falseRows77.has(o.hash)||falseNiche77.has(o.hash)){
   pred={...pred,refs:[],features11:[],features25:[]};
   if(falseRows77.has(o.hash))Object.assign(pred,{rows:[],angle:null});
   if(falseNiche77.has(o.hash))pred.x=null
  }
  // A pulpit and a niche can coexist. Suppress only a pulpit detail or
  // a point inside a detected pulpit, never infer a direction from either.
  const title=P.fold(o.title||o.file||'');
  const detail=/\b(?:minber\w*|minbar\w*|mimber\w*|pulpit|kanzel|chaire)\b|منبر/.test(title)&&
   !/mihr[ae][bp]|prayer hall|general view|genel gorunum|محراب/.test(title);
  const overlap=Number.isFinite(pred.x)&&[...(pred.features25||[]),...(pred.features11||[])].some(f=>{
   const [x,,w]=f.box||[];
   return f.type==='b'&&w>0&&Math.abs(pred.x-x)<w*.44
  });
  const drop=rear(o)||detail||overlap,steps=detail||o.hash==='1e454dad10a5f87c7c96838ecc0a99a2c43127fa';
  if(!drop&&!steps)return pred;
  const out={...pred,refs:[]};
  if(drop){
   out.x=null;out.x13=null;
   for(const k of ['features11','features25'])if(pred[k])out[k]=pred[k].filter(f=>f.type!=='m')
  }
  if(steps){out.rows=[];out.angle=null}
  return out
 }
 const Q=/^Q[1-9]\d{0,12}$/;
 const wiki=(params,host='www.wikidata.org')=>'https://'+host+'/w/api.php?'+new URLSearchParams({format:'json',origin:'*',maxlag:5,...params});
 const wd=params=>wiki({action:'wbgetentities',...params});
 const val=(entity,k)=>{
  const a=(entity?.claims?.[k]||[]).filter(o=>o.rank!=='deprecated'&&o.mainsnak?.datavalue);
  return (a.some(o=>o.rank==='preferred')?a.filter(o=>o.rank==='preferred'):a).map(o=>o.mainsnak.datavalue.value)
 };
 const gap=(p,lat,lng)=>Math.hypot(lat-p.lat,(lng-p.lng)*Math.cos(p.lat*Math.PI/180))*111200;
 function years(e,k){
  return [...new Set(val(e,k).filter(o=>o.precision>=9&&/^\+\d{4,}-/.test(o.time)).map(o=>+o.time.slice(1).split('-')[0]).filter(y=>y>=1&&y<=new Date().getFullYear()))].join(' / ')
 }
 function label(e,lang){
  for(const l of [lang,lang.split('-')[0],'en','tr'])if(e?.labels?.[l]?.value)return E.text(e.labels[l].value);
  return ''
 }
 const file=s=>typeof s==='string'&&s.length<230&&!/[|#<>]/.test(s)&&/\.(jpe?g|png|webp)$/i.test(s)?s.replace(/^File:/i,'').replaceAll('_',' ').normalize('NFC'):'';
 const reject=/detail|aerial|drawing|engraving|inscription|panorama|window|ceiling|clock|tomb|grave|minaret|chandelier|plaque|plan |map |postcard|fountain|courtyard|avlu|garden|calligraphy|vitray|sarcophag|ruins|graveyard|turbesi|kubbe|cenaze/;
 const detail72=/\b(?:inneres|innenraum|interior|interieur|abdest|ku(yusu|yu)|haziresi|hazire|muvakkithanesi|kitapligi|kitabe|tabela|levha|pandantif|mihrap|minber|detay|sadirvan|cesme|sokak|tavan|foutain|fountain|door|sign|entrance|cemetery|kulesi|tramvay|name and date|ic gorunum|ic mekan|kapi|kapisi)\b/;
 const inside=/interior|interieur|innen|salle de priere|inside|prayer hall|mihrab|mihrap|minbar|carpet|ic mekan|camii? ici|unutrasnjost|محراب|内部|礼拝/;
 function classify(m,page,direct='',category=false,reviewTall=false){
  const f=page.imageinfo?.[0],title=file(page.title),g=page.coordinates?.[0];
  if(page.ns!==6||!f||!title||!f.thumburl||!f.extmetadata||!(f.width>=460&&f.height>=320))return;
  const meta=k=>E.text(f.extmetadata[k]?.value),text=P.fold(title+' '+meta('ImageDescription'));
  if(g&&(!Number.isFinite(g.lat)||!Number.isFinite(g.lon)||gap(m,g.lat,g.lon)>300))return;
  if(!direct&&!D.match(m,title+' '+meta('ImageDescription')))return;
  if(!category&&!direct&&(!g||gap(m,g.lat,g.lon)>100))return;
  if(direct==='interior'||inside.test(text)){
   const o=D.fromPage(m,page,'room',typeof dateOf==='function'?dateOf:undefined);
   if(o&&!D.hold27(m,o))return {...o,kind:'interior',live67:true};
   return
  }
  if(detail72.test(P.fold(title))||reject.test(P.fold(title))||f.width/f.height<(reviewTall ? .40 : .55)||f.width/f.height>2.65)return;
  if(!direct&&!/mosque|camii?|mesci[dt]|mosquee|masjid|moschee|清真寺|مسجد/.test(text))return;
  const o={key:m.key,title,by:meta('Artist'),license:meta('LicenseShortName'),link:meta('LicenseUrl'),url:f.descriptionurl,hash:f.sha1,img:f.thumburl.split('?')[0],kind:'exterior',method:'category',date:'',floor:false,front:false,review:'candidate',live67:true,meta:{w:f.width,h:f.height,x:.5,y:.49,quality:1},contain66:f.width/f.height<1.48};
  if(!E.credit(o.link))o.link=({'CC0':'https://creativecommons.org/publicdomain/zero/1.0/','Public domain':'https://creativecommons.org/publicdomain/mark/1.0/'})[o.license]||'';
  if(!o.link||!D.safe(o))return;
  return o
 }
 const api=options=>wiki({action:'query',prop:'imageinfo|coordinates',colimit:'max',iiprop:'url|sha1|size|extmetadata|metadata',iiurlwidth:960,iiextmetadatafilter:'Artist|LicenseShortName|LicenseUrl|DateTimeOriginal|ImageDescription',...options},'commons.wikimedia.org');
 const clean=s=>typeof s==='string'?E.text(s):'';
 const allowed=p=>p&&!p.city&&p.tags?.['tower:type']!=='minaret'&&!['private','no'].includes(p.tags?.access)&&/^(node|way|relation):[1-9]\d{0,14}$/.test(p.type+':'+p.id)&&Number.isFinite(p.lat)&&Number.isFinite(p.lng)&&Math.abs(p.lat)<86&&Math.abs(p.lng)<=180;
 // Only named inventory records with their original coordinates can use secondary lookup.
 function secondary(p){
  if(!p||p.city||!['eren','geonames','konya'].includes(p.type)||p.cc!=='TR'||!Number.isSafeInteger(+p.id)||!(+p.id>0)||
     !(p.lat>35&&p.lat<43&&p.lng>25&&p.lng<45)||p.tags?.['tower:type']==='minaret'||['private','no'].includes(p.tags?.access))return false;
  const row=typeof Turkey20!=='undefined'&&Turkey20.region70(p);
  return !!row&&row.key===p.type[0]+p.id&&!!row.name&&row.name===p.n&&P.fold(p.n).length>=4
 }
 const eligible=p=>!!(allowed(p)||secondary(p));
 const specific72=name=>{
  const n=profile.normalized(name);
  return n.length>=4&&!/^(merkez|carsi|central|yeni|buyuk|fatih|ulu|isimsiz|unnamed|unknown|mosque|grand)$/.test(n)&&!/^isimsiz /.test(n)?n:''
 };
 function nearPhoto72(m,page){
  const n=specific72(m.name),g=page.coordinates?.[0];
  if(!n||!g||!Number.isFinite(g.lat)||!Number.isFinite(g.lon)||gap(m,g.lat,g.lon)>85)return;
  const t=' '+P.fold(file(page.title))+' ';
  if(!t.includes(' '+n+' ')||!/(?:^| )(?:camii?|camisi|mesci[dt]i?|mosque) /.test(t))return;
  const o=classify(m,page);
  if(o?.kind==='exterior'&&permitted(m.key,o,'exterior'))return {...o,candidate69:true}
 }
 async function get(url,signal){
  const res=await fetch(url,{credentials:'omit',referrerPolicy:'no-referrer',redirect:'error',signal:AbortSignal.any([signal,AbortSignal.timeout(7500)])});
  if([429,503].includes(res.status))throw Error('rate');
  if(!res.ok||Number(res.headers.get('content-length'))>5500000)throw Error('offline');
  const raw=await res.text();if(raw.length>5500000)throw Error('size');
  const data=JSON.parse(raw);if(data.error)throw Error(['maxlag','ratelimited','cirrussearch-too-busy-error'].includes(data.error.code)?'rate':'response');
  return data
 }
 async function resolve(p,language,signal,request=get,emit=()=>{},deep=()=>false,hasCover=()=>!!p.photos?.length){
  const other=secondary(p);if(!other&&!allowed(p))throw Error('site');
  const lang=language.toLowerCase(),langs=[...new Set([lang,lang.split('-')[0],'en','tr'])].join('|');
  const r={wiki:{},tags:{},interior:[],exterior:[],errors:0,sources:[]};
  const paused=new Set();let limited=false;
  async function ask(url){
   signal.throwIfAborted();const host=new URL(url).hostname;
   if(paused.has(host))return;
   if(request===get&&cooldown.get(host)>Date.now()){
    paused.add(host);r.errors++;(r.missing69??=[]).push(host);if(host==='commons.wikimedia.org')limited=true;
    return
   }
   try{const j=await request(url,signal);signal.throwIfAborted();return j}
   catch(e){signal.throwIfAborted();r.errors++;(r.missing69??=[]).push(host===globalThis.location?.hostname?'Kültür Envanteri':host);if(e.message==='rate'){if(request===get)cooldown.set(host,Date.now()+90000);paused.add(host);if(host==='commons.wikimedia.org')r.rate=limited=true}}
  }
  const key=p.type+':'+p.id;
  let tags=other?{name:p.n,wikidata:p.tags?.wikidata}:{...p.tags};
  async function osm(){
   const o=(await ask('https://api.openstreetmap.org/api/0.6/'+p.type+'/'+p.id+'.json'))?.elements?.find(o=>o.type===p.type&&String(o.id)===String(p.id));
   if(o?.tags&&['private','no'].includes(o.tags.access)){
    r.tags.access=o.tags.access;tags={...tags,access:o.tags.access};return
   }
   if(o?.tags&&P.kind(o.tags)&&!(p.type==='node'&&!(gap(p,o.lat,o.lon)<70))){
    if(Q.test(tags.wikidata)&&Q.test(o.tags.wikidata)&&tags.wikidata!==o.tags.wikidata){r.mismatch=true;return}
    for(const k of ['wikidata','wikipedia','wikimedia_commons','start_date','building:start_date','architect','building:architect','architectural_style','building:style','operator','patron','renovated','access','name','name:en','name:tr','image','alt_name','official_name','name:ar','name:fr','name:de','old_name',
     'addr:city','addr:district','addr:suburb','addr:neighbourhood','addr:street','addr:housenumber','addr:postcode','addr:full',
     'building:material','building:levels','capacity','heritage','historic:period','denomination','religion','wheelchair','restoration_date','founder','owner','building','opening_date','construction_date','sponsor','architect:tr','architect:en'])if(clean(o.tags[k]))r.tags[k]=clean(o.tags[k]);
    tags={...tags,...r.tags};r.sources.push('OSM');
    if(!eligible({...p,tags}))return r
   }
  }
  const osmJob=other?Promise.resolve():osm().catch(()=>{r.errors++});
  if(!Q.test(tags.wikidata))await osmJob;
  if(!eligible({...p,tags})||r.mismatch)return r;
  if(r.sources.includes('OSM'))emit(r);
  const row=typeof Turkey20!=='undefined'&&Turkey20.region70(p);
  if(!tags.name&&p.n)tags.name=p.n;
  const m=other?{key,lat:p.lat,lng:p.lng,aliases:[p.n],name:p.n,city:row.area[0],cat:'',wd:''}:D.site({...p,aux:false,tags}),wp=tags.wikipedia?.match(/^([a-z]{2,3}):([^|]{1,190})$/);
  const preset=profile.known({...p,tags});
  let id=m.wd||(other&&Q.test(tags.wikidata)?tags.wikidata:'')||preset?.qid,entity,matched69;
  const props69={props:'claims|sitelinks|labels|aliases',languages:langs,sitefilter:'trwiki|enwiki|commonswiki|frwiki|dewiki|zhwiki|arwiki'};
  if(row)m.aliases.push(...row.aliases.filter(x=>typeof x==='string'&&x.length<110));
  m.aliases.push(...[tags.alt_name,tags.official_name,tags.old_name,tags['name:fr'],tags['name:de'],preset?.alias].filter(Boolean));
  // Overlap geotag lookup with entity discovery. Do not emit until all identity
  // and access checks have passed. One request supplies both media paths.
  const geo={generator:'geosearch',ggscoord:m.lat+'|'+m.lng,ggsradius:other?85:100,ggsnamespace:6,ggslimit:other?12:18};
  if(other)geo.iiprop='url|sha1|size|extmetadata';
  const startGeo=()=>ask(api(geo));
  const earlyGeo=!id&&!wp&&!m.cat&&!preset&&!hasCover()&&specific72(m.name)?startGeo():null;
  // When a selection is cancelled while resolving its entity, this request may
  // reject before the consumer below has started awaiting it.
  earlyGeo?.catch(()=>{});
  if(!id&&!wp&&!limited){
   const langFor={TR:'tr',FR:'fr',DE:'de',CN:'zh',HK:'zh',AT:'de',EG:'ar',SA:'ar',ID:'id',MY:'ms'};
   const language=(!p.foreign?'tr':langFor[p.cc])||'en';
   const names=new Set(m.aliases.map(P.fold).filter(n=>n.length>=6&&D.match(m,n)&&!(/isimsiz|unnamed|unknown/.test(n))));
   if(names.size){
    const title=tags.name||tags.official_name;
    const term=title&&profile.normalized(title).length>=4&&title.length<110?title:'';
    const [nearby,search]=await Promise.all([
     ask(wiki({action:'query',generator:'geosearch',ggscoord:m.lat+'|'+m.lng,ggsradius:100,ggslimit:8,ggsnamespace:0,prop:'pageprops',ppprop:'wikibase_item'},language+'.wikipedia.org')),
     term?ask(wiki({action:'wbsearchentities',search:term,language,limit:4,type:'item'})):null
    ]);
    const hits=Object.values(nearby?.query?.pages||{}).filter(a=>names.has(P.fold(a.title))&&Q.test(a.pageprops?.wikibase_item));
    const options=new Set([...hits.map(v=>v.pageprops.wikibase_item),...(search?.search||[]).map(v=>v.id).filter(x=>Q.test(x))]);
    if(options.size){
     const wdHits=await ask(wd({ids:[...options].slice(0,6).join('|'),...props69}));
     matched69=profile.nearby(m,wdHits?.entities,val);
     if(matched69){id=matched69.id;r.nearby=true}
    }
   }
  }
  if(Q.test(id)||wp){
   const match=Q.test(id)?{ids:id}:{sites:wp[1]+'wiki',titles:wp[2].replaceAll('_',' ')};
   const j=matched69?null:await ask(wd({...match,...props69}));
   await osmJob;
   if(!eligible({...p,tags})||r.mismatch)return r;
   const e=matched69||(id?j?.entities?.[id]:Object.values(j?.entities||{})[0]);
   if(e&&Q.test(e.id)&&(!id||id===e.id)){
    const pt=val(e,'P625')[0];
    if(pt&&Number.isFinite(pt.latitude)&&Number.isFinite(pt.longitude)&&gap(m,pt.latitude,pt.longitude)<=(r.nearby?45:100)){
     if(p.type==='way'&&val(e,'P10689').length&&!val(e,'P10689').some(n=>String(n)===String(p.id))){r.entityMismatch73=true;r.mismatch=true;return r}
     entity=e;id=e.id;r.tags.wikidata=id;r.sources.push('Wikidata');
     r.wiki.year=years(e,'P571');r.wiki.open=years(e,'P1619');
     for(const l of ['tr','en','de','fr','zh','ar'])r.wiki[l]=clean(e.sitelinks?.[l+'wiki']?.title);
     m.cat=clean(val(e,'P373')[0]||e.sitelinks?.commonswiki?.title||m.cat).replace(/^Category:/i,'');
     r.wiki.commons=m.cat;m.aliases.push(...[m.cat,r.wiki.tr,r.wiki.en,label(e,lang)].filter(Boolean));
    }else {r.entityMismatch73=true;r.mismatch=true}
   }
  }
  if(r.mismatch||!eligible({...p,tags}))return r;
  // Secondary records have no OSM endpoint. A failed entity search must not end
  // the photo lookup. Keep geotagged candidates separate from indoor evidence.
  async function nearbyCover(){
   if(limited||hasCover()||r.exterior.length||!specific72(m.name))return;
   const result=await (earlyGeo||startGeo());
   const options=Object.values(result?.query?.pages||{}).map(page=>photos.rank(m,page,classify))
    .filter(o=>o&&permitted(m.key,o.value,'exterior')).sort((a,b)=>b.score-a.score);
   r.exterior=options.slice(0,2).map(o=>o.value)
  }
  if(other&&!entity){await nearbyCover();r.mediaDone69=true;emit(r);return r}
  emit(r);
  const inventory=async()=>{
   const ref=val(entity,'P11729')[0];
   if(typeof ref!=='string'||!/^\d{1,8}$/.test(ref))return;
   r.keId69=ref;

  };
  const refs={architect:'P84',style:'P149',patron:'P88',operator:'P137',material:'P186',heritage:'P1435'};
  const ids=[...new Set(Object.values(refs).flatMap(k=>val(entity,k).map(o=>o.id).filter(v=>Q.test(v))))].slice(0,24);
  const labels=async()=>{
   if(!ids.length)return;
   const j=await ask(wd({ids:ids.join('|'),props:'labels',languages:langs}));
   for(const [field,k] of Object.entries(refs))r.wiki[field]=[...new Set(val(entity,k).map(o=>label(j?.entities?.[o.id],lang)).filter(Boolean))].join(' · ');
   emit(r)
  };
  const extra=async()=>{
   if(r.mismatch||hasCover()||r.exterior.length||!eligible({...p,tags}))return;
   const name=[r.wiki.en,tags['name:en'],tags.name,r.wiki.tr].find(n=>n&&n.length>=8&&n.length<=100&&D.match(m,n)&&!/unnamed|isimsiz|unknown/.test(P.fold(n)));
   if(!name)return;
   const q=P.fold(name);
   const result=await ask('https://api.openverse.org/v1/images/?q='+encodeURIComponent(name)+'&license=by,by-sa,cc0&category=photograph&page_size=6');
   const matches=result?.results?.filter(v=>v.source==='flickr'&&['by','by-sa','cc0'].includes(v.license)&&v.creator&&!v.mature&&P.fold(clean(v.title))===q&&/^https:\/\/www\.flickr\.com\/photos\/[A-Za-z0-9@_.-]+\/\d+\/?$/.test(v.foreign_landing_url));
   // A title-only hit is a link. Prefer an image with a matching locality and usable dimensions.
   const ready=matches?.map(v=>profile.flickr(v,m)).find(Boolean);
   if(ready||matches?.length){r.open68={url:ready?.url||matches[0].foreign_landing_url};r.flickr69=ready;emit(r)}
  };
  const media=async()=>{
   const titles=new Map(),seen=new Set();
   for(const [k,kind] of [['P18','exterior'],['P5775','interior']])for(const a of val(entity,k).slice(0,2))if(file(a))titles.set(file(a),kind);
   if(!r.mismatch)for(const a of [p.wiki?.file,/^File:/i.test(tags.image)?tags.image:''])if(file(a)&&!titles.has(file(a)))titles.set(file(a),'exterior');
   async function load(options,category=false){
    const result=await (options===geo&&earlyGeo?earlyGeo:ask(api(options))),pages=Object.values(result?.query?.pages||{}),sub=[],batch=[];
    for(const page of pages){
     if(page.ns===14&&/interior|inside|prayer hall|innen|interieur|ic mekan/.test(P.fold(page.title)))sub.push(page.title);
     let o=classify(m,page,titles.get(file(page.title)),category);
     if(options===geo&&o?.kind!=='interior'){
      const hit=photos.rank(m,page,classify);
      if(hit)o=hit.value;
      else if(p.cc==='TR'&&o?.kind==='exterior')continue
     }
     if(!o||!permitted(m.key,o,o.kind))continue;
     const label=P.fold(o.title);
     if(o.kind==='exterior'&&category&&/\b(?:mezar\w*|hazire\w*|cesme\w*|minare\w*|praying|mimber|pulpit|library|kitabe\w*|cini\w*|gravestones?|museum)\b/.test(label))continue;
     const priority=titles.get(o.title)===o.kind?1000:o.kind==='interior'?(o.floor?4:0)+(o.front?2:0)-(rear(o)?5:0):
      (/\b(exterior|facade|dis cephe|disaridan)\b/.test(label)?10:0)+
      (photos.score(m,page)>0?5:0)-Math.abs(Math.log(o.meta.w/o.meta.h/1.8));
     batch.push({o,priority})
    }
    for(const {o} of batch.sort((a,b)=>b.priority-a.priority)){
     if(seen.has(o.hash)||r[o.kind].length>=(o.kind==='interior'&&deep()?4:3))continue;
     seen.add(o.hash);if(titles.get(o.title)===o.kind)r[o.kind].unshift(o);else r[o.kind].push(o)
    }
    if(seen.size)emit(r);return sub[0]
   }
   const category=name=>load({generator:'categorymembers',gcmtitle:name,gcmtype:'file|subcat',gcmlimit:24},true);
   async function wikiImage(){
    if(!entity||r.mismatch||limited||hasCover()||r.exterior.length)return;
    const editions=[...new Set([lang.split('-')[0],'en','tr','fr','de','zh','ar'])].filter(l=>r.wiki[l]&&['en','tr','fr','de','zh','ar'].includes(l));
    const limit=globalThis.navigator?.connection?.saveData?1:2;
    for(const l of editions.slice(0,limit)){
     if(limited||hasCover()||r.exterior.length)return;
     const j=await ask(wiki({action:'query',titles:r.wiki[l],prop:'pageimages|pageprops',piprop:'name',pilicense:'free',ppprop:'wikibase_item'},l+'.wikipedia.org'));
     const page=Object.values(j?.query?.pages||{}).find(v=>v.pageprops?.wikibase_item===id);
     const title=file(page?.pageimage);
     if(!title||titles.has(title))continue;
     if(limited||hasCover()||r.exterior.length)return;
     titles.set(title,'exterior');await load({titles:'File:'+title})
    }
   }
   const direct=titles.size?load({titles:[...titles.keys()].map(s=>'File:'+s).join('|')}):null;
   if(r.mismatch||limited){await direct;return}
   const cat=m.cat&&!m.cat.includes('|')&&(![...titles.values()].includes('interior')||!titles.size)?category('Category:'+m.cat):null;
   // A P18 image may fail the licence, quality or exterior checks.
   // Keep the free article illustration as a second independent choice.
   const hasP18=val(entity,'P18').length;
   const [,insideName]=await Promise.all([direct,cat,hasP18?null:wikiImage()]);
   if(hasP18&&!r.exterior.length)await wikiImage();
   if(insideName&&!r.interior.length)await category(insideName);
   if(!cat&&m.cat&&!m.cat.includes('|')&&(!r.exterior.length||!r.interior.length)){
    const alt=await category('Category:'+m.cat);
    if(alt&&!r.interior.length)await category(alt)
   }
   if(!limited&&!hasCover()&&entity&&!r.exterior.length&&!preset){
    await load({generator:'search',gsrsearch:'haswbstatement:P180='+id,gsrnamespace:6,gsrlimit:10},true)
   }
   if(deep()&&!limited&&r.interior.length<4&&entity&&m.cat&&m.cat.length<150&&!/[|"\\]/.test(m.cat)){
    await load({generator:'search',gsrsearch:'incategory:"'+m.cat+'" (interior OR mihrab OR carpet OR intérieur OR mihrap)',gsrnamespace:6,gsrlimit:12},true)
   }
   if((!r.exterior.length&&!hasCover()||!r.interior.length&&!p.interior?.length)&&!limited){
    await load(geo)
   }
  };
  async function primaryPhoto(){
   const title=file(val(entity,'P18')[0]);
   if(!title)return;
   const result=await ask(api({titles:'File:'+title}));
   for(const page of Object.values(result?.query?.pages||{})){
    if(file(page.title)!==title)continue;
    const photo=classify(m,page,'exterior');
    if(photo?.kind==='exterior'&&permitted(key,photo,'exterior')){
     r.exterior.push({...photo,candidate69:true});break
    }
   }
  }
  const mediaTask=(other?primaryPhoto().then(nearbyCover):media()).finally(()=>{if(!signal.aborted){r.mediaDone69=true;emit(r)}});
  await Promise.all([labels(),mediaTask,other?null:extra(),inventory()]);signal.throwIfAborted();return r
 }
 return {allowed,secondary,eligible,resolve,classify,nearPhoto72,years,val,permitted,rear,screen}
})();
if(typeof module==='object')module.exports=Live67;
