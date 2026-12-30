// Nationwide points stay outside the per-frame places array until selected.
const Turkey20=(()=>{
const types={w:'way',n:'node',r:'relation',k:'konya',e:'eren',g:'geonames'};
 const source={w:'OpenStreetMap',r:'OpenStreetMap',n:'OpenStreetMap',k:'Konya BŞB',e:'erenfazlioglu',g:'GeoNames'};
 const licenses={w:'© OpenStreetMap contributors ODbL',e:'erenfazlioglu Apache 2.0',g:'GeoNames CC BY 4.0',k:'Konya BŞB CC BY 4.0'};
 const refs=r=>[r[0],...(r[6]?r[6].split(','):[])];
 const credit=r=>[...new Set(refs(r).map(k=>licenses[k[0]]||licenses.w))].join(' · ');
 const id=p=>p&&types[p.type[0]]===p.type?p.type[0]+p.id:'';
 const get=async file=>{const response=await fetch('tr20/'+file+'.json');if(!response.ok)throw Error(file);return response.json()};
 const tick=()=>globalThis.scheduler?.yield?.()??new Promise(resolve=>setTimeout(resolve,0));
 let indexing28=false,search28=null,rows=[],axes=[],districts,stats,areas,ready,grid,words,coords,lookup=new Map(),bound=new Map();
 const shapes=new Map(),number=p=>lookup.get(id(p));
 const provenance=p=>rows[number(p)]?credit(rows[number(p)]):licenses.w;
 const cell=(x,y)=>x*10000+y;
 // OSM names matched by object ID and coordinates when building the inventory.
 const tagged102={"w380034658": "Önder Merkez Camii", "w601490839": "Yolçatı Köyü Cami", "w1252219340": "Yeşiltepe Köyü Cami", "w1258514580": "Tavak Köü Cami", "w600763924": "Mustafa Emine Durna Cami", "w960057635": "Bakacak Köyü Cami", "w506395383": "Ahmediye Cami", "w461296115": "İpekyolu Hatuniye Camii", "w1592186111": "Doğtaş Camii", "w1564754180": "Molla Gürani Cami"};
 // Unique nearby OSM snapshot candidates only. Do not use as verified identity.
 const hints103={w496659626:'Kaleyolu Mahallesi Camii',e2795429:'Asri Mezarlık Cami',e974969:'Asfalt Cami ve Kuran Kursu'};
 const suggestion103=p=>{
  const r=rows[number(p)];
  const item=r&&update142(r[0]);
  if(item?.hint&&id(p)===r[0]&&(!item.peer||decision99(p,{type:'eren',id:+item.peer.slice(1)})!=='different'))return item.hint;
  return r&&id(p)===r[0]&&!name50(r)&&Math.hypot(p.lat-r[2]/1e6,(p.lng-r[3]/1e6)*.78)*111200<10?hints103[r[0]]:''
 };
 const changes142={"e3186188":{"axis":154.16,"way":"w672666920","poly":[[38784243,30472703],[38784028,30472836],[38784090,30472999],[38784305,30472866],[38784243,30472703]]},"e4090556":{"axis":150.51,"way":"w699902926","poly":[[38689075,30738441],[38688935,30738543],[38688988,30738664],[38689128,30738562],[38689075,30738441]]},"e2259176":{"axis":161.19,"way":"w1240727899","poly":[[38643143,30352214],[38642949,30352299],[38642987,30352443],[38643181,30352358],[38643143,30352214]]},"e465756":{"axis":153.05,"way":"w223555864","poly":[[38368393,34015872],[38368099,34016063],[38368199,34016313],[38368493,34016123],[38368393,34015872]]},"e2744062":{"axis":166.39,"way":"w334661649","poly":[[40870879,35450774],[40870712,35450827],[40870765,35451042],[40870903,35450994],[40870879,35450774]]},"e492802":{"axis":168.57,"way":"w546687058","poly":[[40850822,35476375],[40850683,35476412],[40850704,35476546],[40850842,35476509],[40850822,35476375]]},"n14131958488":{"axis":165.86,"way":"w523181914","poly":[[40833984,35644425],[40834091,35644987],[40833529,35645175],[40833422,35644612],[40833984,35644425]],"hint":"Yeni Şeker Cami"},"w380034658":{"name":"Önder Merkez Camii"},"g11963747":{"axis":159.85,"way":"w357452722","poly":[[39950799,32859495],[39950634,32859574],[39950709,32859850],[39950874,32859766],[39950799,32859495]]},"w1415299608":{"axis":157.63,"way":"w1415299626","poly":[[40098855,31933259],[40098892,31933375],[40099042,31933294],[40099006,31933178],[40098855,31933259]]},"e3223856":{"axis":6.03,"way":"w402590959","poly":[[39262132,32761179],[39261944,32761153],[39261932,32761303],[39262120,32761329],[39262132,32761179]]},"n14021730376":{"axis":162.83,"way":"w303443427","poly":[[40051254,32842855],[40050869,32843010],[40050939,32843303],[40051323,32843148],[40051254,32842855]]},"e3573393":{"axis":168.45,"way":"w386235060","poly":[[39995699,32813217],[39995381,32813302],[39995421,32813561],[39995740,32813476],[39995699,32813217]]},"e3755304":{"axis":177.43,"way":"w367313233","poly":[[39916218,32942153],[39916093,32942163],[39916100,32942368],[39916225,32942363],[39916218,32942153]]},"g11963842":{"axis":158.62,"way":"w287494091","poly":[[39950773,32893748],[39950586,32893844],[39950632,32894008],[39950823,32893909],[39950773,32893748]]},"e1944513":{"axis":158.8,"way":"w244015638","poly":[[39966353,32806360],[39966182,32806450],[39966255,32806731],[39966383,32806661],[39966436,32806632],[39966353,32806360]]},"e1414745":{"axis":159.26,"way":"w425367773","poly":[[39981110,32795756],[39981188,32796027],[39981031,32796105],[39980952,32795834],[39981110,32795756]]},"e1660823":{"axis":163.05,"way":"w304490504","poly":[[39981681,32802526],[39981492,32802602],[39981536,32802791],[39981725,32802716],[39981681,32802526]]},"e990094":{"axis":164.82,"way":"w427485104","poly":[[39886510,32696961],[39886366,32697012],[39886419,32697267],[39886563,32697216],[39886510,32696961]]},"e4164237":{"axis":157.37,"way":"w305673493","poly":[[39814964,32891860],[39814774,32891963],[39814825,32892122],[39815015,32892019],[39814964,32891860]]},"e3512181":{"axis":163.51,"way":"w337782912","poly":[[38938664,33541410],[38938465,33541486],[38938512,33541691],[38938711,33541615],[38938664,33541410]]},"e452356":{"axis":171.6,"way":"w74016743","poly":[[36539177,31997956],[36539158,31997790],[36539279,31997768],[36539299,31997933],[36539177,31997956]]},"e1993481":{"axis":156.56,"way":"w398714059","poly":[[36528128,32054439],[36527996,32054510],[36528054,32054676],[36528186,32054605],[36528128,32054439]],"hint":"Tosmur Mah. Merkez Camii"},"e2755473":{"axis":149.98,"way":"w653962811","poly":[[37065510,30196456],[37065233,30196656],[37065344,30196897],[37065621,30196696],[37065510,30196456]]},"e316850":{"axis":116.61,"way":"w154761774","poly":[[36886721,30704380],[36886616,30704642],[36886578,30704618],[36886562,30704608],[36886501,30704570],[36886606,30704308],[36886721,30704380]]},"e4305528":{"axis":163.23,"way":"w368454346","poly":[[36889909,30742897],[36889795,30742940],[36889834,30743102],[36889948,30743059],[36889909,30742897]]},"e2494842":{"axis":150.41,"way":"w465735959","poly":[[36855096,31163562],[36854956,31163662],[36855008,31163778],[36855149,31163678],[36855096,31163562]]},"e1568365":{"axis":136.24,"way":"w1371602010","poly":[[37733156,27294453],[37733049,27294583],[37733138,27294701],[37733245,27294571],[37733156,27294453]]},"w154075827":{"axis":158.98,"way":"w848943500","poly":[[37859760,27257863],[37859826,27258079],[37860037,27257976],[37859972,27257760],[37859888,27257797],[37859852,27257818],[37859760,27257863]]},"w910370757":{"axis":140.51,"way":"w302568907","poly":[[39645630,27861165],[39645434,27861374],[39645566,27861581],[39645761,27861372],[39645630,27861165]],"hint":"Sami Gökdeniz Cami"},"w553901910":{"axis":149.15,"way":"w647161136","poly":[[39645912,27900514],[39645770,27900625],[39645834,27900776],[39645970,27900665],[39645955,27900634],[39645982,27900613],[39645943,27900529],[39645925,27900542],[39645912,27900514]]},"e1866324":{"axis":153.55,"way":"w1089302844","poly":[[40147023,28106676],[40147077,28106819],[40146946,28106904],[40146892,28106762],[40147023,28106676]]},"e2729060":{"axis":177.5,"way":"w1101529007","poly":[[40129320,28068165],[40129216,28068171],[40129220,28068278],[40129323,28068272],[40129320,28068165]]},"w1158838964":{"axis":148.95,"way":"w1158838963","poly":[[40427582,27963914],[40427691,27963828],[40427737,27963928],[40427628,27964014],[40427582,27963914]],"hint":"Dalyan Camii"},"e2728529":{"axis":144.93,"way":"w379699401","poly":[[40044412,27951592],[40044298,27951702],[40044412,27951886],[40044523,27951791],[40044504,27951762],[40044550,27951709],[40044496,27951596],[40044431,27951632],[40044412,27951592]]},"e2113601":{"axis":153.24,"way":"w1311241215","poly":[[41487584,32336317],[41487432,32336420],[41487493,32336582],[41487646,32336480],[41487584,32336317]]},"e529602":{"axis":3.54,"way":"w301747884","poly":[[40265743,40224708],[40265530,40224691],[40265522,40224856],[40265735,40224873],[40265740,40224762],[40265743,40224708]]},"e4149297":{"axis":4.2,"way":"w231900512","poly":[[38903250,40492387],[38902864,40492355],[38902822,40492446],[38902794,40493016],[38903214,40493050],[38903218,40492968],[38903285,40492973],[38903294,40492793],[38903357,40492798],[38903365,40492631],[38903318,40492627],[38903326,40492465],[38903246,40492458],[38903250,40492387]],"hint":"Selahattin Eyyübi Camii"},"w601490839":{"name":"Yolçatı Köyü Cami"},"e700716":{"axis":151.67,"way":"w858796481","poly":[[40376381,28883910],[40376218,28884026],[40376269,28884152],[40376433,28884036],[40376381,28883910]]},"e4104206":{"axis":152.12,"way":"w393319683","poly":[[40257867,29043201],[40257688,29043325],[40257763,29043510],[40257941,29043386],[40257867,29043201]]},"e27821":{"axis":3.56,"way":"w749355732","poly":[[40111769,29475380],[40111585,29475365],[40111596,29475133],[40111780,29475148],[40111769,29475380]]},"e3812890":{"axis":156.34,"way":"w1220436020","poly":[[37410252,29485774],[37410076,29485871],[37410138,29486049],[37410314,29485952],[37410252,29485774]]},"e2795429":{"axis":154.66,"way":"w304766417","poly":[[37781224,29117279],[37780959,29117438],[37781035,29117640],[37781300,29117482],[37781224,29117279]],"hint":"Asri Mezarlık Cami"},"e250709":{"axis":1.21,"way":"w477303682","poly":[[37911393,40137298],[37911097,40137290],[37911092,40137593],[37911388,40137601],[37911393,40137298]]},"e223611":{"axis":8.92,"way":"w590736051","poly":[[38253197,39786970],[38252974,39786925],[38252946,39787155],[38253169,39787200],[38253197,39786970]]},"e3373042":{"axis":16.68,"way":"w717459990","poly":[[38257270,40082444],[38257114,40082385],[38257068,40082580],[38257224,40082640],[38257270,40082444]]},"w1252219340":{"name":"Yeşiltepe Köyü Cami"},"w1258514580":{"name":"Tavak Köü Cami"},"w600763924":{"name":"Mustafa Emine Durna Cami"},"w960057635":{"name":"Bakacak Köyü Cami"},"w460218632":{"axis":153.22,"way":"w1186111138","poly":[[41502999,26900444],[41502885,26900520],[41502843,26900408],[41502956,26900331],[41502999,26900444]]},"e2254326":{"axis":176.78,"way":"w301887801","poly":[[38680470,39222963],[38680197,39222983],[38680206,39223193],[38680479,39223173],[38680470,39222963]]},"e1124573":{"axis":175.52,"way":"w726966414","poly":[[38667199,39164206],[38666984,39164227],[38666997,39164425],[38667211,39164404],[38667199,39164206]]},"e937809":{"axis":177.69,"way":"w973480467","poly":[[38655855,39207903],[38655539,39207919],[38655547,39208181],[38655864,39208165],[38655855,39207903]]},"e1917216":{"axis":157.68,"way":"w305519604","poly":[[39768238,30529132],[39768088,30529212],[39768137,30529367],[39768287,30529287],[39768238,30529132]]},"e835258":{"axis":153.11,"way":"w1071598423","poly":[[39743124,30641111],[39743233,30641392],[39742764,30641701],[39742654,30641421],[39743124,30641111]]},"e3704523":{"axis":154.76,"way":"w718618164","poly":[[39791061,30501320],[39790898,30501420],[39790823,30501213],[39790986,30501113],[39791061,30501320]]},"e757945":{"axis":11.96,"way":"w255793479","poly":[[37091420,37384141],[37091204,37384083],[37091160,37384341],[37091377,37384398],[37091420,37384141]]},"e2619398":{"axis":166.51,"way":"w360839594","poly":[[40914126,38333620],[40913951,38333676],[40913992,38333906],[40914168,38333850],[40914126,38333620]]},"e2535670":{"axis":178.38,"way":"w360839588","poly":[[40911275,38388322],[40911093,38388329],[40911096,38388475],[40911278,38388468],[40911275,38388322]]},"e3758846":{"axis":177.88,"way":"w1190305057","poly":[[40232607,39687228],[40232432,39687236],[40232437,39687413],[40232612,39687404],[40232607,39687228]]},"e1947101":{"axis":151.82,"way":"w1058393724","poly":[[37964965,30642412],[37964975,30642434],[37964993,30642429],[37965023,30642498],[37964999,30642514],[37965010,30642541],[37964890,30642624],[37964837,30642501],[37964918,30642444],[37964965,30642412]]},"e2661949":{"axis":149.85,"way":"w494461385","poly":[[37753261,30584055],[37753356,30584263],[37753276,30584322],[37753260,30584287],[37753184,30584343],[37753120,30584204],[37753197,30584148],[37753181,30584114],[37753261,30584055]]},"e2654934":{"axis":170.64,"way":"w482236020","poly":[[37568529,36937408],[37568362,36937442],[37568388,36937640],[37568555,36937605],[37568529,36937408]]},"e2394604":{"axis":173.65,"way":"w355983441","poly":[[38224728,37174400],[38224526,37174428],[38224541,37174589],[38224742,37174561],[38224728,37174400]]},"e3171756":{"axis":152.69,"way":"w592278494","poly":[[40717232,29975291],[40717054,29975412],[40717112,29975559],[40717289,29975438],[40717232,29975291]]},"e2197646":{"axis":153.01,"way":"w300636448","poly":[[40796190,29363986],[40796303,29364279],[40796478,29364161],[40796463,29364123],[40796575,29364048],[40796499,29363852],[40796388,29363926],[40796366,29363867],[40796190,29363986]]},"e3085404":{"axis":135.75,"way":"w1354960940","poly":[[40783048,29920320],[40783096,29920253],[40783165,29920155],[40783266,29920066],[40783370,29920179],[40783184,29920426],[40783150,29920474],[40783083,29920374],[40783048,29920320]]},"e626204":{"axis":152.54,"way":"w717589857","poly":[[40763495,29882618],[40763541,29882734],[40763368,29882853],[40763322,29882736],[40763495,29882618]]},"e265977":{"axis":173.56,"way":"w1561708875","poly":[[37450742,32371977],[37450623,32371994],[37450632,32372100],[37450752,32372083],[37450742,32371977]]},"e297170":{"axis":1.81,"way":"w954011616","poly":[[37900677,33835687],[37900673,33835862],[37900560,33835857],[37900564,33835682],[37900677,33835687]]},"k1421":{"axis":175.89,"way":"w316507874","poly":[[38289549,31715878],[38289398,31715892],[38289406,31716028],[38289556,31716014],[38289549,31715878]]},"e3598516":{"axis":153.87,"way":"w262689766","poly":[[37836113,32542362],[37836006,32542428],[37836057,32542558],[37836163,32542492],[37836113,32542362]]},"e3536602":{"axis":162.46,"way":"w821821304","poly":[[37814147,32510604],[37814043,32510645],[37814076,32510776],[37814179,32510734],[37814147,32510604]],"hint":"Süleymaniye Ak Cami"},"k1023":{"axis":178.67,"way":"w278208696","poly":[[37860268,32492356],[37860138,32492360],[37860141,32492531],[37860271,32492527],[37860268,32492356]]},"k2471":{"axis":160.29,"way":"w1057587163","poly":[[37456596,32929124],[37456471,32929180],[37456516,32929337],[37456641,32929281],[37456596,32929124]]},"e2309674":{"axis":160.77,"way":"w256549511","poly":[[37567032,32786192],[37566874,32786262],[37566913,32786411],[37567070,32786337],[37567032,32786192]]},"e3738391":{"axis":178.65,"way":"w400384846","poly":[[37293189,32578137],[37293057,32578140],[37293060,32578282],[37293192,32578278],[37293189,32578137]]},"e4173142":{"axis":150.43,"way":"w312207465","poly":[[39425713,29995587],[39425776,29995725],[39425907,29995622],[39425852,29995493],[39425713,29995587]]},"w1202521475":{"axis":152.97,"way":"w258067838","poly":[[39401741,30013185],[39401507,30013342],[39401583,30013533],[39401818,30013381],[39401741,30013185]]},"w245132682":{"axis":166.08,"way":"w1513728535","poly":[[39437348,29615594],[39437196,29615643],[39437173,29615522],[39437325,29615473],[39437348,29615594]]},"e4192614":{"axis":2.8,"way":"w338474152","poly":[[39843077,33510051],[39842873,33510042],[39842866,33510175],[39843068,33510184],[39843077,33510051]]},"w549674670":{"axis":160.96,"way":"w588239798","poly":[[39879913,33450559],[39879826,33450232],[39879583,33450342],[39879669,33450668],[39879913,33450559]]},"e3107952":{"axis":160.96,"way":"w588239798","poly":[[39879913,33450559],[39879826,33450232],[39879583,33450342],[39879669,33450668],[39879913,33450559]]},"e2391387":{"axis":171.03,"way":"w301876991","poly":[[38350951,38330604],[38350816,38330632],[38350835,38330787],[38350970,38330760],[38350951,38330604]]},"e3012675":{"axis":175.12,"way":"w1105715889","poly":[[38357692,38316180],[38357494,38316201],[38357513,38316485],[38357711,38316463],[38357692,38316180]]},"e3283177":{"axis":177.9,"way":"w301756827","poly":[[38557711,37490853],[38557386,37490868],[38557393,37491106],[38557718,37491091],[38557711,37490853]]},"w1575949936":{"hint":"İkizce Şüheda Camii","way":"w1560806379"},"w506395383":{"name":"Ahmediye Cami"},"e3702473":{"axis":175.24,"way":"w729712558","poly":[[38356889,38307565],[38356848,38307573],[38356663,38307610],[38356667,38307758],[38356821,38307751],[38356902,38307748],[38356889,38307565]]},"e543566":{"axis":159.09,"way":"w1410147015","poly":[[38924246,27844652],[38924212,27844539],[38924101,27844593],[38924135,27844706],[38924246,27844652]]},"e68673":{"axis":171.39,"way":"w313685885","poly":[[38494487,27702763],[38494294,27702800],[38494313,27702962],[38494506,27702924],[38494487,27702763]]},"w1301985243":{"axis":147.39,"way":"w1301985244","poly":[[38628805,27271250],[38629005,27271648],[38628914,27271723],[38628893,27271681],[38628810,27271748],[38628777,27271682],[38628733,27271718],[38628644,27271541],[38628678,27271514],[38628641,27271441],[38628724,27271374],[38628704,27271333],[38628805,27271250]]},"e660168":{"axis":161.37,"way":"w1597437325","poly":[[36167178,33366739],[36167061,33366788],[36167090,33366895],[36167207,33366846],[36167178,33366739]]},"e855363":{"axis":173.64,"way":"w326705850","poly":[[36920472,34877036],[36920212,34877072],[36920230,34877277],[36920491,34877241],[36920472,34877036]]},"e426304":{"axis":175.8,"way":"w497938109","poly":[[36657546,29139383],[36657376,29139398],[36657384,29139526],[36657554,29139511],[36657546,29139383]]},"e2085244":{"axis":146.12,"way":"w367226494","poly":[[36554297,29127190],[36554150,29127313],[36554218,29127438],[36554365,29127316],[36554297,29127190]]},"w1576435711":{"axis":160.91,"way":"w310490219","poly":[[38780115,34685343],[38779931,34685425],[38779978,34685600],[38780162,34685518],[38780115,34685343]]},"e3759745":{"axis":168.85,"way":"w180625973","poly":[[41042106,37481514],[41042134,37481704],[41041929,37481758],[41041900,37481567],[41042106,37481514]]},"e10954":{"axis":175.0,"way":"w972841434","poly":[[41121062,37295786],[41120847,37295811],[41120857,37295963],[41121072,37295938],[41121062,37295786]]},"e1616986":{"axis":150.37,"way":"w680429210","poly":[[40863265,30346118],[40863077,30346260],[40863152,30346434],[40863340,30346293],[40863265,30346118]]},"e3916739":{"axis":153.36,"way":"w395714721","poly":[[40747637,30415349],[40747494,30415444],[40747549,30415590],[40747693,30415495],[40747637,30415349]]},"e974969":{"hint":"Asfalt Cami ve Kuran Kursu","way":"w554975743"},"e407304":{"axis":163.06,"way":"w1192247143","poly":[[40974153,35655493],[40973974,35655566],[40974020,35655765],[40974198,35655693],[40974153,35655493]]},"e758291":{"axis":168.63,"way":"w1597376302","poly":[[41052881,36077886],[41053009,36077847],[41053025,36077961],[41052892,36078002],[41052881,36077886]]},"e3097155":{"axis":177.56,"way":"w301617246","poly":[[39743266,36992499],[39743059,36992510],[39743065,36992694],[39743272,36992682],[39743266,36992499]]},"w1133995619":{"axis":152.02,"way":"w1291059710","poly":[[41340140,27968680],[41340214,27968868],[41340032,27968997],[41339957,27968810],[41340140,27968680]]},"w1132039221":{"axis":148.6,"way":"w1132039220","poly":[[41128886,27792741],[41128897,27792764],[41128755,27792880],[41128649,27792648],[41128791,27792532],[41128808,27792570],[41128859,27792529],[41128938,27792700],[41128886,27792741]]},"e1460115":{"axis":172.08,"way":"w1597834359","poly":[[40320506,36550054],[40320314,36550085],[40320347,36550310],[40320531,36550285],[40320506,36550054]]},"e1528522":{"axis":161.78,"way":"w1597953783","poly":[[40307132,36554927],[40307011,36554978],[40307058,36555142],[40307175,36555098],[40307132,36554927]]},"e604073":{"axis":168.1,"way":"w622271301","poly":[[41052389,39321212],[41052257,39321249],[41052274,39321359],[41052407,39321322],[41052389,39321212]]},"e478530":{"axis":175.15,"way":"w313209614","poly":[[41081944,39377742],[41081738,39377765],[41081751,39377966],[41081957,39377943],[41081944,39377742]]},"n13584340862":{"axis":19.62,"way":"w1598537749","poly":[[38467353,43383163],[38467156,43383073],[38467106,43383253],[38467276,43383330],[38467297,43383255],[38467324,43383268],[38467353,43383163]]},"w461296115":{"name":"İpekyolu Hatuniye Camii"},"n13584324089":{"axis":14.73,"way":"w1598534560","poly":[[38489582,43329601],[38489468,43329563],[38489431,43329743],[38489545,43329782],[38489582,43329601]]},"e2503066":{"axis":139.75,"way":"w763313543","poly":[[40684855,29494790],[40684743,29494914],[40684819,29495031],[40684930,29494907],[40684855,29494790]]},"e425300":{"axis":151.83,"way":"w759410536","poly":[[40647145,29287798],[40646979,29287915],[40647036,29288055],[40647202,29287938],[40647145,29287798]]},"e1732750":{"axis":172.01,"way":"w1207450298","poly":[[39152554,35259302],[39152385,35259333],[39152412,35259582],[39152584,35259551],[39152578,35259498],[39152609,35259493],[39152603,35259440],[39152643,35259433],[39152635,35259362],[39152607,35259367],[39152603,35259334],[39152558,35259342],[39152554,35259302]]},"e737292":{"axis":0.29,"way":"w1309034936","poly":[[41295150,32060771],[41295150,32060910],[41295289,32060911],[41295290,32060772],[41295150,32060771]]},"w1592186111":{"name":"Doğtaş Camii"},"e737856":{"axis":8.69,"way":"w1372801112","poly":[[40600418,33621092],[40600233,33621055],[40600212,33621232],[40600398,33621270],[40600418,33621092]]},"e419301":{"axis":171.8,"way":"w385156699","poly":[[40165702,34376252],[40165596,34376272],[40165609,34376394],[40165716,34376374],[40165702,34376252]]},"e4169117":{"axis":154.32,"way":"w315850543","poly":[[41032262,28846178],[41032069,28846301],[41032146,28846514],[41032340,28846391],[41032262,28846178]]},"e3180715":{"axis":158.51,"way":"w517857391","poly":[[40985413,29226928],[40985186,29227047],[40985150,29226924],[40985260,29226866],[40985252,29226837],[40985368,29226776],[40985413,29226928]]},"e1744400":{"axis":169.36,"way":"w247415301","poly":[[41118630,29001657],[41118468,29001697],[41118502,29001935],[41118664,29001895],[41118630,29001657]]},"e3384536":{"axis":165.93,"way":"w1175592576","poly":[[41171658,29060511],[41171504,29060562],[41171528,29060688],[41171682,29060637],[41171658,29060511]]},"w1488541342":{"axis":155.38,"way":"w384141607","poly":[[41050946,29246071],[41050733,29246201],[41050782,29246344],[41050995,29246214],[41050946,29246071]]},"w1564754180":{"name":"Molla Gürani Cami"},"w761324240":{"axis":153.74,"way":"w307003274","poly":[[41017875,29109417],[41017680,29109543],[41017793,29109828],[41017983,29109710],[41017875,29109417]]},"w1486245272":{"axis":152.75,"way":"w305839895","poly":[[41024726,29093436],[41024470,29093611],[41024558,29093838],[41024814,29093663],[41024726,29093436]]},"e2091356":{"axis":145.25,"way":"w865663960","poly":[[38423068,27195127],[38423019,27195171],[38422942,27195239],[38423038,27195415],[38423164,27195304],[38423068,27195127]]},"e1018565":{"axis":155.65,"way":"w503177015","poly":[[38436834,27257037],[38436698,27257116],[38436747,27257256],[38436884,27257177],[38436834,27257037]]},"e2680701":{"axis":145.16,"way":"w304963670","poly":[[38368015,27149237],[38367867,27149369],[38367972,27149561],[38368120,27149430],[38368015,27149237]]},"e3294830":{"axis":151.0,"way":"w859200477","poly":[[38433984,27169487],[38434038,27169611],[38433882,27169722],[38433828,27169597],[38433932,27169524],[38433954,27169508],[38433984,27169487]]},"e191379":{"axis":159.39,"way":"w477634625","poly":[[38232192,27972779],[38232062,27972841],[38232105,27972986],[38232235,27972924],[38232192,27972779]]},"e4181475":{"axis":177.74,"way":"w275165415","poly":[[37179932,38807503],[37179738,38807512],[37179744,38807700],[37179938,38807690],[37179932,38807503]]},"e280148":{"axis":11.08,"way":"w274772680","poly":[[37579055,38951414],[37578916,38951382],[37578889,38951531],[37579033,38951566],[37579055,38951414]]},"e1312018":{"axis":0.65,"way":"w492573883","poly":[[37747589,39311169],[37747587,39311386],[37747733,39311388],[37747735,39311171],[37747589,39311169]]},"e231641":{"axis":3.25,"way":"w323036922","poly":[[36974456,38423240],[36974352,38423233],[36974343,38423424],[36974447,38423431],[36974456,38423240]]},"w323036920":{"name":"Ahmet bican camii"},"w394091691":{"poly":[[37092729,37910961],[37092853,37910939],[37092836,37910781],[37092712,37910803],[37092729,37910961]],"way":"w394091691","axis":172.13},"w369855409":{"hint":"Kavak Cami","peer":"e3680459","d":18},"w1312414091":{"hint":"Ilıca Köyü Yeni Camii","peer":"e2182154","d":17},"w365683943":{"hint":"Fırıncı Orhan Ayhan Camii","peer":"e882852","d":17},"w337782912":{"hint":"Mescit Cami","peer":"e3512181","d":8},"w740278684":{"hint":"Çavdaroğlu Camii","peer":"e3126268","d":17},"w324673484":{"hint":"Mescit Cami","peer":"e4077882","d":9},"w183920860":{"hint":"Aibü Cami","peer":"e2321196","d":17},"w356298812":{"hint":"Sümer Cami","peer":"e3771436","d":18},"w525760523":{"hint":"Hacı Sabahattin Yıldırım Camii","peer":"e3755594","d":17},"w524407598":{"hint":"Yeni Cami","peer":"e962042","d":16},"w396444364":{"hint":"Kaynarca Cami","peer":"e2012927","d":17},"w936151622":{"hint":"Sad bin ebu vakkas cami","peer":"e2856944","d":18},"w301460261":{"hint":"Sanayi Cami","peer":"e2236634","d":18},"w340126906":{"hint":"Elâzığ Doğukent Selimiye Camii","peer":"e386094","d":17},"w726966414":{"hint":"Mescit-I Rahman Camii","peer":"e1124573","d":4},"w172618520":{"hint":"K. Karabekir Paşa Cami","peer":"e2950466","d":17},"w310955149":{"hint":"Yavuz Selim Cami","peer":"e1205199","d":17},"w787260035":{"hint":"Hüseyin ve Sıdıka Güllüce Cami","peer":"e670209","d":18},"w309013905":{"hint":"Toptancılar Sitesi Cami","peer":"e1360465","d":17},"w362384438":{"hint":"Merkez Yeni Cami","peer":"e308384","d":17},"w1058393724":{"hint":"Mescid-i Aksâ Camii","peer":"e1947101","d":6},"w355983441":{"hint":"Mescid-i Aksa Cami","peer":"e2394604","d":8},"w462495715":{"hint":"Çardak Cami","peer":"e4065920","d":17},"w378424597":{"hint":"Kocabeyli Cami","peer":"e3661143","d":18},"w467248269":{"hint":"Üngüt Veysel Karani Camii","peer":"e10202","d":17},"w689107505":{"hint":"Mescid-i Aksa Camii","peer":"e2644534","d":10},"w245811087":{"hint":"Dikparmak Cami","peer":"e4007905","d":18},"w1304638835":{"hint":"Hacı Onur Kaya camii","peer":"e4103740","d":16},"w1245449627":{"hint":"Merkez Hafız Şakir Cami","peer":"e4330074","d":16},"w1055698216":{"hint":"Bahçecik Merkez Cami","peer":"e2208366","d":18},"w933007785":{"hint":"İzmit Yeşilova Boğaziçi Camii","peer":"e2622831","d":18},"w495672402":{"hint":"Mescid-i Aksa Cami","peer":"e3124541","d":15},"w1071789130":{"hint":"Akpınar Merkez Çarşı Cami","peer":"e703749","d":18},"w357799011":{"hint":"Kalaba Merkez Camii","peer":"e213921","d":18},"w150062884":{"hint":"Divarlı Cami","peer":"e3350528","d":17},"w180625973":{"hint":"Mescid-i Aksa Cami","peer":"e3759745","d":9},"w972222510":{"hint":"Yeniköy Cami","peer":"e2297559","d":18},"w314422843":{"hint":"Akpınar Köyü Şairler Mahallesi Cami","peer":"e1509370","d":17},"w680429210":{"hint":"Mescid i Aksa Camii","peer":"e1616986","d":7},"w738250431":{"hint":"Darul Kurra Cami","peer":"e4080872","d":17},"w997705640":{"hint":"Yağcılar Köyü Cami","peer":"e2136200","d":17},"w167094611":{"hint":"Bacı Pınarlı Merkez Cami","peer":"e2266896","d":17},"w1192247143":{"hint":"Yeni Mescit Cami","peer":"e407304","d":3},"w506102205":{"hint":"Çaltı Mahallesi, Merkez Camii","peer":"e1808280","d":17},"w301617246":{"hint":"Mescid-i Aksa Camii","peer":"e3097155","d":10},"w580171069":{"hint":"Yeni Cami","peer":"e433509","d":18},"w390205502":{"hint":"Bilali Habeşi Cami","peer":"e1026741","d":18},"w942591170":{"hint":"Yunus Emre Camii","peer":"e1175919","d":17},"w303949450":{"hint":"Fazilet Cami","peer":"e10773","d":18}};
 const update142=k=>changes142[k];
 const patch142=(r,axis)=>Number.isFinite(update142(r[0])?.axis)?Math.round(update142(r[0]).axis*10000):axis;
 const name50=r=>r[1]&&!Locale52.unnamed102(r[1])?r[1]:tagged102[r[0]]||update142(r[0])?.name||(typeof Names50!=='undefined'&&Names50.label(r[0]))||'';
 function known102(p){
  const r=rows[number(p)];
  if(r&&Math.hypot(p.lat-r[2]/1e6,(p.lng-r[3]/1e6)*.78)*111200<=45)return name50(r)
 }
 function bind(p,i){
  const j=number(p);if(j==null)return;
  const old=bound.get(j);
  if(old!=null&&old!==i){
   if(places[old].unknown&&!p.unknown)places[old].duplicate20=true;
   else{p.duplicate20=true;return}
  }
  bound.set(j,i);
  const r=rows[j];
  p.tags={...Checks21.tags(r[0]),...p.tags};
  if(name50(r)&&(!p.n||/^(İsimsiz cami|Unnamed mosque|Cami|Camii|Mosque)$/i.test(p.n))){
   p.name=p.n=name50(r);p.words+=' '+normalize6(p.n);p.search6=null
  }
 }
 let full29=false,loader29,last29='',pending29=false,failed29=false;
 function stage29({records,loc}){
  if(full29)return;
  if(!grid){grid=new Map();districts=[];coords=[];areas=Packs29.names}
  Object.assign(districts,loc);
  const changed=new Set();
  for(const [j,r,axis] of records){
   if(rows[j])continue;
   const [x,y]=xy5(r[2]/1e6,r[3]/1e6),key=cell(Math.floor(x),Math.floor(y));
   if(!grid.has(key))grid.set(key,[]);
   grid.get(key).push(j);rows[j]=r;axes[j]=patch142(r,axis);
   coords[j*2]=x;coords[j*2+1]=y;
   for(const k of refs(r)){
    lookup.set(k,j);
    const i=idx5.get(types[k[0]]+':'+k.slice(1));if(i!=null)changed.add(i)
   }
  }
  for(const i of [...changed].sort((a,b)=>a-b))bind(places[i],i);
  return changed.has(selected)
 }
 function region29(){
  if(full29)return false;
  if(!loader29){
   const cells={...Packs29.cells,...Packs30.cells};
   loader29=Region29.stream({cells,total:Packs29.total},batch=>{
    const selectedChanged=stage29(batch);last29=null;queuePaint(true);
    if(selectedChanged){attach(selected);cardUI()}
   },()=>{pending29=false;start()},(file,signal)=>file[0]==='t'?Region29.demand('regions30/'+file,signal):Region29.get(file,signal))
  }
  const ids=S>=20&&layers.pins&&!document.hidden?Geo30.wanted(Packs30,Packs29,cx,cy,W/(2*S),H/(2*S)):[];
  const key=ids.join('|');
  if(last29!==key){
   last29=key;pending29=loader29.move(ids)
  }
  return pending29
 }
 async function install(data,meta,onPoints){
  const list=data.r,loc=data.d;
  if(!list.length||list.length!==meta.total||Object.keys(meta.areas).length!==81)throw Error('inventory');
  const byId=new Map(),xy=new Float64Array(2*list.length),index=new Map(),tokens=[];
  const names=loc.map(t=>normalize6(t.join(' ')));
  for(let j=0;j<list.length;j++){
   const r=list[j],[x,y]=xy5(r[2]/1e6,r[3]/1e6);
   xy[2*j]=x;xy[2*j+1]=y;
   const bucket=cell(Math.floor(x),Math.floor(y));
   if(!index.has(bucket))index.set(bucket,[]);
   index.get(bucket).push(j);
   for(const k of refs(r))byId.set(k,j);
   // Point geometry is available before text indexing and optional evidence.
   if(j%1600===1599)await tick()
  }
  full29=true;loader29?.finish();pending29=false;
  axes=list.map((r,j)=>patch142(r,data.a?.[j]));stats=meta;areas=Object.keys(stats.areas);districts=loc;coords=xy;words=tokens;lookup=byId;grid=index;rows=list;bound=new Map();
  search28=null;places.forEach(bind);
  if(onPoints)onPoints();
  const ix=Speed28.index();
  for(let j=0;j<list.length;j++){
   const r=list[j];
   const s=tokens[j]=Places18.fold(r[7]?.length?[name50(r),...r[7]].join(' '):name50(r))+' '+names[r[4]]+' '+Places18.fold(hints103[r[0]]||update142(r[0])?.hint||'')+' '+Places18.fold(typeof Local71==='undefined'?'':Local71.alias(r[0]));
   ix.add(s,j);
   if(j%850===849)await tick()
  }
  if(rows===list)search28=ix
 }
 function start(){
  if(!ready){if(typeof Enrich121!=='undefined')Enrich121.start();failed29=false;indexing28=true;ready=Promise.all([get('index'),get('stats')]).then(async ([data,meta])=>{
   await install(data,meta,()=>{queuePaint();attach(selected)});
   // Enrichment must never gate pins, search, or a selected footprint.
   Checks21.load(data,lookup,decisions).then(()=>{places.forEach(bind);cardUI();queuePaint()}).catch(()=>{});
  }).then(()=>{
   indexing28=false;
   if(!results.hidden&&!querying5){if(near6)nearList5(near6);else if($('#query').value)showResults()}
   attach(selected);cardUI();queuePaint();refresh6();ready8();return true
  }).catch(()=>{indexing28=false;failed29=true;ready=null;if(!results.hidden&&!near6&&!querying5)showResults();return false})}
  return ready
 }
 function preview(j){
  const r=rows[j],[area,town]=districts[r[4]],k=r[0];
  const p={type:types[k[0]],id:+k.slice(1),cc:'TR',n:name50(r)||T('İsimsiz cami','Unnamed mosque'),d:[town,area].filter(Boolean).join(', '),
   lat:r[2]/1e6,lng:r[3]/1e6,x:coords[j*2],y:coords[j*2+1],aux:true,unknown:true,foreign:true,featured:true,axis:null,baseAxis:null,tags:{...Checks21.tags(k),...(r[5]&4?{access:'private'}:{})}};
  calc(p);p.qibla=p.q;p.delta=null;
  if(Number.isFinite(axes[j])){p.aux=false;p.axis=p.baseAxis=axes[j]/10000;p.delta=Math.abs(Optics.ax(p.axis-p.q))}
  return p
 }
 function within(x,y,w,h,visit){
  if(!grid||x+w< -200||x-w>760||y+h< -100||y-h>360)return;
  const test=j=>{if(rows[j]&&!bound.has(j)&&Math.abs(coords[j*2]-x)<=w&&Math.abs(coords[j*2+1]-y)<=h)visit(j)};
  if(w*h>12000){for(let j=0;j<rows.length;j++)test(j);return}
  for(let u=Math.floor(x-w);u<=Math.floor(x+w);u++)for(let v=Math.floor(y-h);v<=Math.floor(y+h);v++){
   const batch=grid.get(cell(u,v));if(batch)batch.forEach(test)
  }
 }
 function measured(p){
  if(!p.unknown)return p;
  const j=number(p);return Number.isFinite(axes[j])?preview(j):p
 }
 const deltas22=new Map();
 function visible(draw){
  if(S<20)return;
  within(cx,cy,W/(2*S),H/(2*S),j=>{
   const aux=!Number.isFinite(axes[j]);
   if(!aux&&!deltas22.has(j))deltas22.set(j,preview(j).delta);
   draw({x:coords[2*j],y:coords[2*j+1],n:name50(rows[j])||T('İsimsiz cami','Unnamed mosque'),featured:true,aux,delta:deltas22.get(j)},-1-j)
  })
 }
 function frame(list){list=list.map(measured);within(cx,cy,W/(2*S),H/(2*S),j=>list.push(preview(j)));return list}
 function near(center,radius,list){
  const [x,y]=xy5(center.lat,center.lng);
  within(x,y,radius/1500,radius/1500,j=>{
   const p=preview(j),d=metric6(center,p);
   if(d.m<=radius)list.push({...d,p,i:-1-j,deg:p.delta})
  })
 }
 const room=/^mesci(?:t|d|di|tler|tleri)$/;
 function search(text,base){
  const q=normalize6(text).slice(0,120);
  if(!rows.length||!search28||q.length<2)return base;
  const parts=q.split(' '),want=parts.some(t=>room.test(t));
  const terms=parts.filter(t=>!Places18.words.test(t)&&!['turkiye','turkey','tr'].includes(t)&&!room.test(t));
  if(!terms.length&&!want&&!parts.some(t=>['turkiye','turkey','tr','cami','camii','camiler'].includes(t)))return base;
  const found=[],top=[],used=new Set(base.map(i=>number(places[i])));
  const candidates=search28?.shortlist(terms);
  for(let i=0,n=candidates?candidates.length:rows.length;i<n;i++){
   const j=candidates?candidates[i]:i;
   if(want&&!(rows[j][5]&8)||used.has(j))continue;
   const s=words[j];
   if(!terms.every(t=>s.includes(t)))continue;
   (s.startsWith(q)?top:found).push(bound.get(j)??-1-j)
  }
  if(typeof Enrich121!=='undefined'&&terms.some(w=>w.length>2)){
   const extra=Enrich121.matches(terms,(id,text)=>{
    const j=lookup.get(id);
    if(j==null||used.has(j)||want&&!(rows[j][5]&8))return;
    if(terms.every(t=>(words[j]+' '+text).includes(t)))return bound.get(j)??-1-j
   });
   found.push(...extra)
  }
  if(typeof UX120!=='undefined'){
   const extra=UX120.streetMatches(terms,(id,y,x,address)=>{
    const j=lookup.get(id),r=rows[j];
    if(!r||used.has(j)||want&&!(r[5]&8)||Math.hypot((r[2]/1e6-y)*111200,(r[3]/1e6-x)*84000)>45)return;
    const line=words[j]+' '+address;
    if(terms.every(t=>line.includes(t)))return bound.get(j)??-1-j
   });
   return [...new Set([...top,...base,...found,...extra])]
  }
  return [...top,...base,...found]
 }
 async function attach(i){
  const p=places[i],j=number(p),r=rows[j];
  const patch=r&&update142(r[0]);
  if(patch?.poly&&metric6(p,preview(j)).m<45){
   const poly=patch.poly.map(([y,x])=>[y/1e6,x/1e6]);
   if(!p.poly||p.unknown||r[0]==='w394091691'&&!p.patched142){
    const shape=shape5(poly,p.q);
    if(shape){Object.assign(p,shape,{unknown:false,aux:false,patched142:true});inputModel(p);if(i===selected){cardUI();queuePaint()}}
   }
   return
  }
  if(!r||!(r[5]&1)||p.poly?.length||!p.unknown&&!Number.isFinite(p.baseAxis))return;
  const a=areas.indexOf(districts[r[4]][0]);
  if(!shapes.has(a)){
   if(shapes.size>=4)shapes.delete(shapes.keys().next().value);
   shapes.set(a,get(a))
  }
  try{
   const data=(await shapes.get(a))[r[0]],poly=[];
   if(places[i]!==p||!data||metric6(p,preview(j)).m>75)return;
   for(let k=0;k<data.length;k+=2)poly.push([(r[2]+data[k])/1e6,(r[3]+data[k+1])/1e6]);
   if(p.unknown)add5({...p,poly});else p.poly=poly;
   if(selected===i){remember5();cardUI();queuePaint();orbitUI.resume22?.()}
  }catch{shapes.delete(a);if(selected===i)toast(T('Bina izi yüklenemedi. Konumu yeniden seçin.','Could not load outline. Select again.'))}
 }
 function pick(j){
  const i=bound.get(j)??add5(preview(j));
  if(i>=0)moveTo(i)
 }
const fmt=n=>n.toLocaleString(english?'en':'tr');
 const panel=()=>$('#tr20'),find=s=>panel().querySelector(s);
 const badge=p=>{
  const j=number(p),r=rows[j];if(!r)return '';
  return `<button class="badge20" data-a="tr20:${j}">${ic('map',16)}${r[5]&2?T('Olası tekrar','Possible duplicate'):T('Konum kaydı','Location record')} · ${refs(r).length} ${T('kayıt','records')} ↗</button>`
 };
 const close20=()=>`<button class="x20" data-op="close" aria-label="${T('Kapat','Close')}">${ic('x',19)}</button>`;
 const label=r=>esc(Locale52.label({n:name50(r),d:districts[r[4]][1],id:r[0]}));
 const pos=r=>(r[2]/1e6).toFixed(6)+', '+(r[3]/1e6).toFixed(6);
 const sub=r=>esc(districts[r[4]].slice().reverse().filter(Boolean).join(', '));
 const ext=(url,t)=>`<a href="${esc(url)}" target="_blank" rel="noopener noreferrer">${esc(t)} ↗</a>`;
 const urls={e:'https://huggingface.co/datasets/erenfazlioglu/turkiyecamiler50k',k:'https://acikveri.konya.bel.tr/dataset/camiler',g:'https://www.geonames.org/',w:'https://www.openstreetmap.org/copyright'};
 function sourceLine(k){
  const a=k[0],n=k.slice(1),url=a==='g'?urls.g+n:urls[a]&&a!=='w'?urls[a]:'https://www.openstreetmap.org/'+types[a]+'/'+n;
  return ext(url,source[a]+' · '+k)
 }
 const sum=o=>Object.values(o).reduce((a,b)=>a+b,0);
 const decisions=read('pairReview20',{}),pairKey=(a,b)=>a+'_'+b;
 let report35,request35,failed35=false;
 const tags35=()=>({
  name:T('Uyumlu ad ve bina izi','Name and outline agree'),wall:T('Tek ad ve yakın bina sınırı','Unique name near outline'),
  buildings:T('İki bina izi','Two building outlines'),boundary:T('İlçe veya erişim kontrolü','Check district or access'),type:T('Tür farkı','Different types'),
  points:T('Bina izi yetersiz','Insufficient outline'),multiple:T('Çoklu eşleşme','Multiple candidates'),crowded:T('Yakında başka aday var','Another site nearby'),
  distance:T('Mesafe sınırı aşıldı','Distance limit exceeded'),legacy:T('Mevcut grupta','Already grouped'),check:T('Ek kanıt gerekli','More evidence needed'),conflict:T('Karşı kayıt çelişkili','Conflicting peer'),
  dual:T('İki kaynak ve ad uyumu','Two sources and name agree'),single:T('Tek yerleşim kaynağı','Single locality source'),village:T('Adres uyumlu · adı kontrol et','Address agrees · check name'),
  nearName:T('Yakındaki kayıt · adı kontrol et','Nearby record · check name'),prior:T('Yakındaki ad · zayıf kanıt','Nearby name · weak support'),
  dense:T('Yakında başka konum var','Nearby locations'),remote:T('Yerleşim belirsiz','Unclear locality'),taken:T('Ortak kayıt adayı','Competing record'),noShape:T('Bina izi eksik','Missing outline'),noMatch:T('Tekil adres bulunamadı','No unique address')
 });
 const methods35=new Set(['dual','single','village']);
 const pair35=x=>x==='name'||x==='wall';
 const entry35=k=>report35?.records[k];
 const tags36=()=>({
  inside:T('Aynı bina içinde','Inside the same building'),
  near:T('Bina sınırına yakın','Close to outline'),
  other:T('Farklı bina olasılığı','Potentially separate buildings'),
  unscored:T('Örtüşüyor · puan yok','Overlap · no score'),
  weak:T('Bina kanıtı zayıf','Weak building evidence'),
  missing:T('İkinci bina izi eksik','No usable second outline')
 });
 const entry36=k=>pair35(entry35(k)?.[0])?report35?.pairInfo.get(k):null;
 function fields36(k){
  const v=entry36(k)||[];
  return Array.from({length:6},(_,i)=>v[i+1]??'')
 }
 const options35=()=>report35?[
   ['35-pairs',T('Öncelikli çiftler','Priority pairs')],['35-names',T('Yeni ad önerileri','New name proposals')],
   ...Object.entries(tags36()).map(([id,title])=>['35-ml-'+id,title]),
   ...Object.entries(tags35()).map(([id,title])=>['35-'+id,title])]:[];
 function matches35(k,filter){
  const item=entry35(k);
  if(!item)return false;
  if(filter.startsWith('35-ml-'))return report35.first.has(k)&&entry36(k)?.[1]===filter.slice(6);
  if(filter==='35-pairs')return report35.first.has(k);
  if(filter==='35-names')return methods35.has(item[0]);
  return item[0]===filter.slice(3)
 }
 function summary35(){
  if(!report35)return '<button class="start35" data-op="load35" '+(request35?'disabled':'')+'>'+ic('layers',16)+(request35?T('İnceleme yükleniyor…','Loading review…'):failed35?T('İncelemeyi yeniden yükle','Retry review'):T('Çiftleri ve isimsiz konumları incele','Review pairs and unnamed sites'))+'</button>';
  const values=report35.byArea.get(province)||[0,0];
  return '<div class="audit34">'+options35().slice(0,2).map(([id,title],j)=>'<button data-op="filter21" data-v="'+id+'" aria-pressed="'+(mode===id)+'"><b>'+fmt(values[j])+'</b>'+title+'</button>').join('')+'</div><small>'+T('Çiftleri filtreleyerek OSM ve Microsoft bina izlerini karşılaştır. Kayıtlar ve sayım korunur.','Filter pairs to compare OSM and Microsoft footprints. Records and totals stay unchanged.')+'</small>'
 }
 async function load35(){
  if(request35||report35)return;
  request35=true;failed35=false;
  find('#audit35').innerHTML=summary35();
  try{
   const doc=await fetch('tr20/review35.json',{cache:'no-cache',signal:AbortSignal.timeout(12000)}).then(r=>r.json());
   if(doc.version!==35||doc.stamp!==stats.stamp||doc.sha256!==cross30.sha256)throw Error('snapshot');
   const first=new Set(),byArea=new Map(),search=new Map(),tags=tags35();
   for(const [k,v] of Object.entries(doc.records)){
    const j=lookup.get(k),kind=v[0];
    if(!Object.hasOwn(tags,kind)||!['duplicate','unnamed'].includes(code34(j)))throw Error('index');
    if(methods35.has(kind))search.set(j,normalize6(v.at(-1)));
    if(pair35(kind)){
     const other=rows[v[1]][0];
     if(first.has(other))continue;
     first.add(k)
    }else if(!methods35.has(kind))continue;
    for(const area of ['',districts[rows[j][4]][0]]){
     const counts=byArea.get(area)||[0,0];
     counts[Number(!pair35(kind))]++;byArea.set(area,counts)
    }
   }
   const pairInfo=new Map(),labels=tags36();
   for(const [k,v] of Object.entries(doc.audit36?.pairs||{})){
    const a=first.has(k)?k:v[0],b=a===k?v[0]:k;
    if(!Object.hasOwn(labels,v[1])||!first.has(a)||rows[doc.records[a][1]][0]!==b||pairInfo.has(k)||pairInfo.has(v[0]))throw Error('pair');
    pairInfo.set(k,v);pairInfo.set(v[0],v)
   }
   if(pairInfo.size!==2*first.size)throw Error('incomplete');
   report35={...doc,first,byArea,search,pairInfo}
  }catch{failed35=true}
  request35=false;
  if(panel().open&&find('#audit35')){
   find('#audit35').innerHTML=summary35();
   for(const [id,title] of options35())find('#flag20').add(new Option(title,id));
   render()
  }
 }
 function fields35(k){
  const v=entry35(k);if(!v)return Array(10).fill('');
  const [kind,idx,d,w]=v;
  if(methods35.has(kind))return [kind,'','','',idx,v.at(-1),d,w,v.length===7?v[4]:'',v.length===7?v[5]:''];
  return [kind,rows[idx]?.[0]||'',d??'',w??'','',rows[idx]?.[1]||'','','','','']
 }
 function line35(k,detail=false){
  if(!entry35(k))return '';
  const [kind,peer,m,gap,id,name,node,range,gn,gm]=fields35(k);
  const parts=[tags35()[kind]],v=entry36(k);
  if(v){
   parts.push(tags36()[v[1]]);
   if(detail&&v.length===7){
    parts.push(T('Bina örtüşmesi %','Outline overlap ')+Math.round(v[2]*100)+(english?'%':''),'Microsoft · '+fmt(v[3])+' m');
    if(v[6]<0)parts.push(T('Kaynak puanı yok','No source score'))
   }
  }
  if(name)parts.push(esc(name));
  if(detail){
   if(id)parts.push('CSV #'+id,'OSM #'+node+' · '+fmt(range)+' m');
   if(gn)parts.push('GeoNames #'+gn+' · '+fmt(gm)+' m');
   if(peer)parts.push(esc(peer));
   if(m!=='')parts.push(T('Noktalar arası ','Between points ')+fmt(m)+' m');
   if(gap!=='')parts.push(T('Bina izine ','To outline ')+fmt(gap)+' m');
  }
  return '<small class="why35">'+parts.join(' · ')+'</small>'
 }
 let cross30,review30;
 const matched30=k=>cross30?.links[k];
 const reasons34=()=>({
  duplicate:T('Olası mükerrer','Possible duplicate'),other:T('Yeterli ad veya adres eşleşmesi yok','Insufficient name or address match'),
  ambiguous:T('Belirsiz eşleşme','Ambiguous match'),unnamed:T('Adı eksik','Missing name'),generic:T('Genel veya kısa ad','Generic or short name'),
  conflict:T('Çelişen kayıtlar','Conflicting records'),area:T('İlçe eksik','Missing district'),private:T('Özel erişim','Private access')
 });
 const code34=j=>cross30?.categories?.[cross30.codes?.[j]]||'';
 const methods34=()=>({district34:T('yerleşim ve ad','locality and name'),alias34:T('ilçede tek ad','unique district name'),spelling34:T('yerleşim ve benzer ad','locality and similar name'),village34:T('köy ve tek bina adayı','village and isolated footprint')});
 function audit34(){
  if(!cross30?.codes)return '';
  const metrics=province?counts19.provinces.find(row=>row[0]===province)?.[1]:counts19.countries[0][1];
  if(!metrics)return '';
  return '<div class="audit34">'+[['reg30',T('Eşleşme önerisi','Proposed'),metrics.linked],['waiting34',T('Bekleyen','Unmatched'),metrics.mapped-metrics.linked]].map(([key,title,n])=>'<button data-op="filter21" data-v="'+key+'" aria-pressed="'+(mode===key)+'"><b>'+fmt(n)+'</b>'+title+'</button>').join('')+'</div>'
 }
 const options32=()=>[['waiting34',T('Tüm bekleyenler','All unmatched')],['new34',T('Yeni öneriler · V34','New proposals · V34')],['village34',T('Köy eşleşmeleri','Village proposals')],...Object.entries(reasons34()).filter(([k])=>k!=='conflict').map(([k,label])=>['why34-'+k,label]),['cross32',T('2026 · Mahalle ve sokak önerileri','2026 · Area and street proposals')],['conflict32',T('2026 · Çelişen kayıtlar','2026 · Conflicting records')]];
 const line30=k=>{
  const conflict=cross30?.conflicts?.[k];
  if(conflict)return '<small>'+T('Çelişki · CSV #','Conflict · CSV #')+conflict.map(Number).join(' / #')+'</small>';
  const m=matched30(k);
  if(!m){
   const code=code34(lookup.get(k));
   return code?'<small>'+T('Bekliyor','Pending')+' · '+reasons34()[code]+(review30?.has(k)?T(' · Öncelikli',' · Priority'):'')+'</small>':''
  }
  const method={...methods34(),local32:T('mahalle ve ad','area and name'),street32:T('sokak ve ad','street and name'),name:T('ad','name'),address:T('adres','address'),'address+name':T('ad ve adres','name and address'),mall:T('AVM','Mall')};
  return '<small>'+T('2026 · Aday eşleşme','2026 · Proposed match')+' · CSV #'+m[0]+' · '+method[m[1]]+(cross30.villages?.[k]?T(' · Köy merkezine ',' · Village center ')+cross30.villages[k][1]+' m':'')+'</small>'
 };
 const queue99=new Map();
 let loaded99=false;
 function decision99(a,b){
  if(!Object.keys(decisions).length)return;
  const x=rows[number(a)]?.[0],y=rows[number(b)]?.[0];
  if(x&&y&&x!==y)return decisions[pairKey(x,y)]||decisions[pairKey(y,x)]
 }
 async function load99(){
  if(loaded99)return;
  const pairs=await get('pairs99');
  for(const pair of pairs){
   const [a,b]=pair;
   if(!lookup.has(a)||!lookup.has(b))continue;
   for(const k of [a,b]){
    if(!queue99.has(k))queue99.set(k,[]);
    queue99.get(k).push(pair)
   }
  }
  loaded99=true;
  if(panel().open&&find('#flag20')&&!find('[value="near99"]'))find('#flag20').add(new Option(title99(),'near99'))
 }
 const title99=()=>T('Yakın ve aynı adlı kayıtlar','Nearby matching names');
 let grouped=false,pairs,audit,province='',mode='',term='',offset=0,list=[],seq=0;
 const reasons=()=>({
  name:T('Aynı ad','Same name'),spelling:T('Yazım benzerliği','Similar spelling'),suffix:T('Ortak ad sonu','Shared suffix'),
  inside:T('Bina içinde','Inside outline'),'near-wall':T('Bina sınırına yakın','Near outline'),close:T('Yakın konum','Close points'),
  overlap:T('Örtüşen bina','Overlapping building'),outer:T('Aynı dış sınır','Shared outline'),wikidata:'Wikidata'
 });
 function place(j){
  const r=rows[j];
  return `<div class="loc20"><b>${label(r)}</b>${!r[1]&&name50(r)?'<small>'+T("Ad önerisi · Harita kartında kanıtları gör","Name suggestion · See map card for sources")+"</small>":""}<small>${sub(r)}${r[5]&4?T(' · Özel erişim',' · Private access'):''}</small><small>${pos(r)}</small>${r[7]?.length?'<small>'+T('Diğer adlar','Other names')+' · '+esc(r[7].join(' / '))+'</small>':''}
   ${Number.isFinite(axes[j])?'<small>'+T('Tahmini bina ekseni','Estimated building axis')+' · '+format(axes[j]/10000)+' · '+T('Saf yönü ayrıca incelenir','Prayer rows require separate evidence')+'</small>':''}
   <button data-op="map" data-id="${j}">${ic('map',16)}${T('Haritada aç','View on map')}</button>
   ${refs(r).map(k=>`<small>${sourceLine(k)}</small>`).join('')}</div>`
 }
 async function detail(j){
  const r=rows[j],request=++seq;
  panel().innerHTML=`<header><button data-op="back">${ic('back',16)}${T('Liste','List')}</button>${close20()}</header>
   <h2>${T('Konum kaydı','Location record')}</h2>${place(j)}${line30(r[0])}${line35(r[0],true)}<section id="parts23"></section>
   ${Checks21.evidence(r,ext)}<section id="evidence20">${T('Eşleşmeler yükleniyor…','Loading matches…')}</section>`;
  panel().scrollTop=0;
  Architecture23.load().then(()=>{if(request===seq&&find('#parts23'))find('#parts23').innerHTML=Architecture23.record(r[0])});
  try{
   const [links,log]=await Promise.all([r[5]&2?(pairs||get('review')):[],r[6]?(audit||get('audit')):null]);
   if(request!==seq)return;
   if(links.length)pairs=links;
   if(log)audit=log;
   const matches=log?log.merged.filter(a=>a[0]===r[0]):[];
   const linked=links.filter(([a,b])=>a===r[0]||b===r[0]);
   for(const pair of queue99.get(r[0])||[]){
    if(!linked.some(x=>x[0]===pair[0]&&x[1]===pair[1]))linked.push(pair)
   }
   find('#evidence20').innerHTML=(matches.length?`<h3>${T('Otomatik eşleştirme','Automatic matches')}</h3>`+matches.map(([,k,reason,d])=>`<p>${k} · ${reasons()[reason]} · ${fmt(d)} m</p>`).join(''):'')+
    (linked.length?`<h3>${T('Olası tekrarlar','Possible duplicates')}</h3><p>${T('Kararın bu cihazda saklanır. Kaynak verisi ve toplamlar korunur.','Decisions stay on this device. Source data and totals stay intact.')}</p>`+linked.map(([a,b,m])=>{
     const k=pairKey(a,b),other=lookup.get(a===r[0]?b:a);
     return `<article><strong>${fmt(m)} m</strong>${place(other)}<div class="vote20">${[['same',T('Aynı yer','Same site')],['different',T('Ayrı yerler','Distinct sites')],['',T('Kararsız','Unsure')]].map(([v,t])=>`<button data-op="vote" data-key="${k}" data-v="${v}" aria-pressed="${(decisions[k]||'')===v}">${t}</button>`).join('')}</div></article>`
    }).join(''):`<p>${T('İnceleme sırasında açık bir eşleşme adayı yok.','No pending pairs for this record.')}</p>`)
  }catch{if(request===seq)find('#evidence20').innerHTML=`<button data-op="info" data-id="${j}">${T('Yeniden dene','Retry')}</button>`}
 }
 function render(){
  const terms=normalize6(term).split(' ').filter(Boolean);
  list=[];
  for(let j=0;j<rows.length;j++){
   const r=rows[j];
   if(province&&districts[r[4]][0]!==province)continue;
   if(mode==='near99'?!queue99.has(r[0]):mode.startsWith('35-')?!matches35(r[0],mode):mode==='waiting34'?!code34(j):mode==='new34'?!matched30(r[0])?.[1]?.endsWith('34'):mode==='village34'?!cross30?.villages?.[r[0]]:mode.startsWith('why34-')?mode.slice(6)!==code34(j):mode==='conflict32'?!cross30?.conflicts?.[r[0]]:mode==='cross32'?!['local32','street32'].includes(matched30(r[0])?.[1]):mode==='reg30'?!matched30(r[0]):mode==='review30'?!review30?.has(r[0]):Checks21.isMode(mode)?!Checks21.matches(r[0],mode):mode==='merged'?!r[6]:mode==='label50'?!!r[1]||!name50(r):mode==='blank'?!!name50(r):mode&&!(r[5]&Number(mode)))continue;
   if(terms.every(x=>words[j].includes(x)||report35?.search.get(j)?.includes(x)||Checks21.suggested(r[0]).includes(x)||lookup.get(x)===j||room.test(x)&&!!(r[5]&8)))list.push(j)
  }
  if(grouped&&!mode){list=[...new Set(list.map(j=>lookup.get(Checks21.group(rows[j][0]))??j))]}
  if(offset>=list.length)offset=0;
  find('#number20').textContent=fmt(list.length)+' '+(mode==='35-pairs'||mode.startsWith('35-ml-')?T('çift','pairs'):T('konum','locations'));
  find('[data-op="csv"]').disabled=!list.length;
  const page=list.slice(offset,offset+25);
  find('#items20').innerHTML=page.map(j=>{
   const r=rows[j];
   return `<div class="item20"><button data-op="info" data-id="${j}"><span>${label(r)}<small>${sub(r)} · ${pos(r)}</small>${Checks21.line(r,mode)}${line30(r[0])}${line35(r[0])}</span><em class="${r[5]&2?'check20':''}">${r[5]&2?T('İncele','Review'):r[5]&1?T('Bina izi','Outline'):T('Nokta','Point')}</em></button><button data-op="map" data-id="${j}" aria-label="${T('Haritada aç','Open map')} · ${label(r)}">${ic('map',18)}</button></div>`
  }).join('')||`<p>${T('Bu filtreyle kayıt bulunamadı.','No matching records.')}</p>`;
  find('#pages20').innerHTML=`<button data-op="prev" ${offset?'':'disabled'}>← ${T('Önceki','Previous')}</button><span>${list.length?fmt(offset+1)+' – '+fmt(offset+page.length):'0'}</span><button data-op="next" ${offset+25<list.length?'':'disabled'}>${T('Sonraki','Next')} →</button>`
 }
 function dashboard(){
  seq++;
  const values=province?stats.areas[province]:Object.values(stats.areas).reduce((s,v)=>s.map((n,i)=>n+v[i]),[0,0,0,0,0]);
  const items=[T('Konum','Locations'),T('Bina izi','Outlines'),T('İncelenecek','To review'),T('Birleştirilen satır','Merged rows')];
  panel().innerHTML=`<header><span>Qible Atlas &nbsp; / &nbsp; ${T('81 il','81 provinces')}</span>${close20()}</header>
   <h2>${T('Türkiye envanteri','Türkiye inventory')}</h2>
   <select id="area20" aria-label="${T('İl','Province')}"><option value="">${T('Türkiye geneli','All of Türkiye')}</option>${areas.slice().sort((a,b)=>a.localeCompare(b,'tr')).map(a=>`<option ${a===province?'selected':''}>${esc(a)}</option>`).join('')}</select>
   <div class="counts20">${items.map((s,i)=>`<div><strong>${fmt(values[i])}</strong><small>${s}</small></div>`).join('')}</div>
   ${mode==='near99'?'<p>'+T('Aynı ilçede, adı eşleşen ve en fazla 75 m uzaklıktaki kayıtlar. Karşılaştırmak için kayda dokunun.','Matching names within 75 m in the same district. Tap a record to compare.')+'</p>':''}
   <div id="audit34">${audit34()}</div><div id="audit35" aria-live="polite">${cross30?summary35():''}</div>
   ${Checks21.summary(province,mode)}${Checks21.context(mode)}
   <div class="filter20"><input type="search" id="q20" maxlength="90" aria-label="${T('Envanterde ara','Search inventory')}" placeholder="${T('Cami, ilçe veya kayıt kodu','Name, district or ID')}" value="${esc(term)}">
   <select id="flag20" aria-label="${T('Filtre','Filter')}">${[['',T('Tüm konumlar','All locations')],...(loaded99?[['near99',title99()]]:[]),...(cross30?[['reg30',T('2026 · Eşleşme önerileri','2026 · Proposed links')],['review30',T('2026 · Liste dışı adaylar','2026 · Unresolved candidates')],...options32(),...options35()]:[]),...Object.entries(Checks21.title()),['2',T('Olası tekrarlar','Possible duplicates')],['merged',T('Eşleştirilmiş','Matched')],['8',T('Adında mescit','Named prayer room')],['1',T('Bina izi var','Has outline')],['label50',T('Bulunan adlar','Recovered names')],['blank',T('Adı eksik','Missing name')],['4',T('Özel erişim','Private access')]].map(([v,t])=>`<option value="${v}" ${v===mode?'selected':''}>${t}</option>`).join('')}</select></div>
   ${!mode?`<label class="group21"><input id="group21" type="checkbox" ${grouped?"checked":""}>${T("İkinci incelemede aynı ada çıkan çiftleri listede grupla","Group matching names in the list")}</label>`:""}<div class="line20"><b id="number20" aria-live="polite"></b><button data-op="csv">${ic('save8',15)} CSV</button></div>
   <details><summary>${T('Yöntem, kaynaklar ve inceleme kararları','Method, credits and decisions')}</summary>
   <p>${T("Liste gruplama, tek adaylı çiftlerde yazım farkı giderilince adı eşleşenleri ve aynı yer olarak işaretlediklerinizi birleştirir. Ayrı yerler seçimi önceliklidir. Gruplama listeye ve CSV dosyasına uygulanır. Üstteki toplamlar olası tekrarları içerir.","Grouping combines unique normalized pairs and reviewed matches in the list and CSV. Distinct votes take priority. Totals include possible duplicates.")}</p>
   <p>${T('Türkiye genelinde','Nationwide')} ${fmt(sum(stats.raw))} ${T('satırdan','rows,')} ${fmt(sum(stats.excluded))} ${T('satır ayrıldı. Ad, mesafe ve bina sınırlarıyla eşleştirme yapıldı.','excluded. Matching uses names, distances and building outlines.')} ${fmt(stats.pairs)} ${T('çift incelemede. Bina izi saf yönünü doğrulamaz.','pairs to review. Outlines cannot verify prayer rows.')}</p>
   <p>${T('Bekleyen kayıtlar her ilde birincil nedene göre sınıflandırılır. Köy önerileri için ilçe, köy adı ve adres aynı olmalı. 320 m içinde tek bina adayı aranır. Yakınında başka aday olan binalar ayrılır. Öneriler toplam sayıyı değiştirmez.','Pending records use a single primary reason. Village proposals require the district, village name and address to agree with an isolated footprint within 320 m. Proposals do not change totals.')}</p>
   <p>${T('Bina ekseni, kıbleye en yakın dikdörtgen kenarından tahmin edilir. Kare ve karmaşık planlarda yanıltıcı olabilir.','Estimates use the oriented bounding rectangle. Square or irregular buildings can be misleading.')}</p>
   <p>${ext(urls.w,licenses.w)} · ${stats.stamp.slice(0,10)} · ${ext(urls.e,licenses.e)} · ${ext(urls.k,licenses.k)} · ${ext(urls.g,licenses.g)} · ${ext('https://www.geoboundaries.org/','geoBoundaries TUR 2021 · OSM · ADM1 CC BY-SA 2.0 / ADM2 ODbL')} · ${ext('tr20/APACHE-2.0.txt','Apache 2.0')} · ${ext('tr20/audit.json',T('İşlem günlüğü','Audit log'))}</p>
   <button data-op="decisions">${T('Kararlarım','My decisions')} · ${Object.keys(decisions).length} · CSV</button></details>
   <section id="items20"></section><footer id="pages20"></footer>`;
  render()
 }
async function open(j=null){
  if(dlg.open)dlg.close();
  hideMenus();
  const node=panel(),request=++seq;
  node.innerHTML=`<header>${T('Konumlar yükleniyor…','Loading locations…')}${close20()}</header>`;
  if(!node.open)node.showModal();
  node.scrollTop=0;
  if(!search28&&!(await start())){
   if(request===seq)node.innerHTML=`<header><button data-op="retry">${T('Veri yüklenemedi. Yeniden dene','Could not load data. Retry')}</button>${close20()}</header>`;
   return
  }
  if(request!==seq||!node.open)return;
  load99().catch(()=>{});
  if(!cross30&&typeof counts19!=='undefined')fetch('matches30.json',{cache:'no-cache',signal:AbortSignal.timeout(12000)}).then(r=>r.json()).then(doc=>{
   if(doc.sha256!==counts19.info.sha256||!doc.links||!Array.isArray(doc.review)||doc.codes?.length!==rows.length||Object.keys(doc.links).length!==counts19.countries[0][1].linked)throw Error('snapshot');
   cross30=doc;review30=new Set(doc.review);
   if(node.open&&find('#flag20')&&!find('[value="reg30"]')){
    find('#audit34').innerHTML=audit34();find('#audit35').innerHTML=summary35();
    const f=find('#flag20');
    f.add(new Option(T('2026 · Eşleşme önerileri','2026 · Proposed links'),'reg30'));
    f.add(new Option(T('2026 · Liste dışı adaylar','2026 · Unresolved candidates'),'review30'));
    for(const [key,title] of options32())f.add(new Option(title,key));
    render()
   }else if(node.open&&find('#parts23')&&request+1===seq&&j!=null)find('#parts23').insertAdjacentHTML('beforebegin',line30(rows[j][0]))
  }).catch(()=>{if(node.open&&find('#audit34'))find('#audit34').innerHTML='<button data-op="retry">'+T('Eşleşmeleri yeniden yükle','Retry proposed matches')+'</button>'});
  if(j!=null){province=districts[rows[j][4]][0];mode=term='';offset=0;detail(j)}else dashboard()
 }
 document.addEventListener('click',e=>{
  const btn=e.target.closest('[data-op], [data-a^="tr20:"]');
  if(!btn)return;
  if(btn.dataset.a){const action=btn.dataset.a.split(':')[1];return open(action==='open'?null:+action)}
  if(!panel().contains(btn))return;
  const {op,id,key,v}=btn.dataset;
  if(op==='close')panel().close();
  if(op==='load35')return load35();
  if(op==='filter21'){mode=mode===v?'':v;offset=0;term='';dashboard()}
  if(op==='retry21'){Checks21.load({r:rows,d:districts},lookup,decisions).then(()=>{if(panel().open&&find('#flag20'))dashboard()})}
  if(op==='retry')open();
  if(op==='back'){dashboard();panel().scrollTop=0}
  if(op==='map'){panel().close();if(orbitUI.active)orbitUI.flip(false);pick(+id)}
  if(op==='info')detail(+id);
  if(op==='vote'){
   if(v)decisions[key]=v;else delete decisions[key];
   write('pairReview20',decisions);
   for(const b of btn.parentNode.children)b.setAttribute('aria-pressed',String(b===btn))
  }
  if(op==='prev'||op==='next'){offset+=op==='prev'?-25:25;render();find('.filter20').scrollIntoView({block:'start'})}
  if(op==='decisions')csv8('qible-review',[['a','b','decision'],...Object.entries(decisions).map(([k,v])=>[...k.split('_'),v])]);
  if(op==='csv')csv8('qible-tr',[['id','name','province','district','lat','lon','outline','estimated_building_axis_deg','review','private','sources','attribution','evidence_score_5','mufti_source','suggested_name','suggestion_m','review_method','candidate_outline_m2','interior_images','grouped_ids','proposal_row_2026','proposal_method_2026','conflicting_rows_2026','pending_reason','village_osm_node','village_distance_m','review_35','peer_id','point_distance_m','footprint_gap_m','suggested_register_row','candidate_or_peer_name','osm_place','osm_place_m','geonames_id','geonames_m','outline_review','iou','ms_gap_m','ms_tile','ms_line_zero_based','ms_confidence','display_name','name_basis'],...list.map(j=>{
   const r=rows[j];return [r[0],r[1],...districts[r[4]],r[2]/1e6,r[3]/1e6,!!(r[5]&1),Number.isFinite(axes[j])?axes[j]/10000:null,!!(r[5]&2),!!(r[5]&4),refs(r).join('|'),credit(r),...Checks21.exportFields(r),grouped&&!mode?Checks21.joined(r[0]):'',...(matched30(r[0])||['','']),(cross30?.conflicts?.[r[0]]||[]).join('|'),code34(j),...(cross30?.villages?.[r[0]]||['','']),...fields35(r[0]),...fields36(r[0]),name50(r),r[1]?'original':(typeof Names50!=='undefined'&&Names50.lookup(r[0])?.[1])||'']
  })])
 });
 document.addEventListener('input',e=>{
  if(e.target.id==='q20'){term=e.target.value;offset=0;render()}
 });
 document.addEventListener('change',e=>{
  if(e.target.id==='area20'){province=e.target.value;offset=0;dashboard()}
  if(e.target.id==='group21'){grouped=e.target.checked;offset=0;render()}
  if(e.target.id==='flag20'){mode=e.target.value;offset=0;dashboard()}
 });
 panel().addEventListener('close',()=>{
  seq++;
  if(location.hash.endsWith('-turkiye'))history.replaceState({},'',location.pathname+location.search+location.hash.replace(/-turkiye$/,''))
 });
 function region70(p){
  const r=rows[number(p)];
  if(!r||r[5]&4||Math.hypot((p.lat-r[2]/1e6)*111200,(p.lng-r[3]/1e6)*84000)>45)return;
  return {area:districts[r[4]],name:name50(r),key:r[0],aliases:r[7]||[]}
 }
 return {update142,suggestion103,known102,decision99,region70,has37:id=>full29||!!loader29?.has(id),region29,stage29,failed:()=>failed29,pending:()=>indexing28,start,install,measured,bind,number,search,near,visible,frame,preview,attach,pick,open,badge,provenance,room}
})();
