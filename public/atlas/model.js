// Ported from qibla-web d657a1d, public/assets/js/app.js. The original five-degree estimator is retained for comparison.
const trLower=s=>String(s).toLocaleLowerCase("tr"), toRad=n=>n*Math.PI/180,toDeg=n=>n*180/Math.PI;
const isPlaceholderMosqueName=s=>s.includes('#'),isGenericMosqueName=s=>/^(cami|camii|mescit|mosque)$/i.test(s);
function legacy5(key){
 try{return JSON.parse(localStorage.getItem('qibla-'+key))||{}}catch{return {}}
}
const interiorDB={...legacy5('interior-v1'),...read('interior-v1',{})},manualAxisDB={...legacy5('manual-axis-v1'),...read('manual-axis-v1',{})};
function getManualAxisRecord(m){return manualAxisDB[getMosqueKey(m)]||null}
function getMosqueKey(m) {
  return `${m.osmType || 'way'}:${m.id}`;
}

function getInteriorEvidenceList(m) {
  const arr = interiorDB[getMosqueKey(m)];
  return Array.isArray(arr) ? arr : [];
}

function toAxis180(v) {
  const n = ((+v % 180) + 180) % 180;
  return Number.isFinite(n) ? n : null;
}

function weightedAxisMean180(items) {
  let x = 0, y = 0, wSum = 0;
  for (const it of items) {
    const a = toAxis180(it.axis);
    const w = Math.max(0, Number(it.weight) || 0);
    if (a === null || !w) continue;
    const r = toRad(a * 2);
    x += Math.cos(r) * w;
    y += Math.sin(r) * w;
    wSum += w;
  }
  if (!wSum) return { axis:null, reliability:0 };
  const ang = ((toDeg(Math.atan2(y, x)) / 2) + 180) % 180;
  const rel = Math.sqrt(x*x + y*y) / wSum;
  return { axis:ang, reliability:rel };
}

function parseDirectionalTag(tags = {}) {
  const keys = ['qibla:direction','prayer:direction','mihrab:direction','direction','building:direction','roof:direction'];
  for (const k of keys) {
    const v = tags[k];
    if (v == null) continue;
    const num = Number(v);
    if (Number.isFinite(num)) return toAxis180(num);
  }
  return null;
}

function detectConversionInfo(tags = {}) {
  const checks = [
    'building:former_use','was:building','was:amenity','old_religion','former_religion',
    'historic:religion','description','note','source'
  ];
  let raw = '';
  for (const k of checks) if (tags[k]) raw += ' ' + String(tags[k]);
  const hay = trLower(raw);
  const prev = tags['building:former_use'] || tags['was:building'] || tags['old_religion'] || tags['former_religion'] || '';
  const hit = /(church|kilise|synagogue|sinagog|temple|tapinak|tapınak|cathedral|chapel|monastery|manastir|manastır)/.test(hay);
  if (!hit && !prev) return null;
  return {
    converted: true,
    previous: String(prev || 'unknown'),
    evidence: raw.trim().slice(0,220)
  };
}
function deriveOttomanRulerByYear(y) {
  if (!Number.isFinite(y)) return '';
  const rulers = [
    [1299, 1326, 'I. Osman'],
    [1326, 1362, 'Orhan Gazi'],
    [1362, 1389, 'I. Murad'],
    [1389, 1402, 'Yıldırım Bayezid'],
    [1413, 1421, 'I. Mehmed'],
    [1421, 1451, 'II. Murad'],
    [1451, 1481, 'Fatih Sultan Mehmed'],
    [1481, 1512, 'II. Bayezid'],
    [1512, 1520, 'Yavuz Sultan Selim'],
    [1520, 1566, 'Kanuni Sultan Süleyman'],
    [1566, 1574, 'II. Selim'],
    [1574, 1595, 'III. Murad'],
    [1595, 1603, 'III. Mehmed'],
    [1603, 1617, 'I. Ahmed'],
    [1618, 1622, 'II. Osman'],
    [1623, 1640, 'IV. Murad'],
    [1648, 1687, 'IV. Mehmed'],
    [1703, 1730, 'III. Ahmed'],
    [1730, 1754, 'I. Mahmud'],
    [1757, 1774, 'III. Mustafa'],
    [1789, 1807, 'III. Selim'],
    [1808, 1839, 'II. Mahmud'],
    [1839, 1861, 'Abdülmecid'],
    [1861, 1876, 'Abdülaziz'],
    [1876, 1909, 'II. Abdülhamid'],
    [1909, 1918, 'V. Mehmed Reşad'],
    [1918, 1922, 'VI. Mehmed Vahdeddin']
  ];
  const hit = rulers.find(([s, e]) => y >= s && y <= e);
  return hit ? hit[2] : '';
}

function computeConfidenceScore(m) {
  const manualRec = getManualAxisRecord(m);
  let score = 45;
  if (m.baseMethod === 'osm-tag') score += 20;
  else if (m.baseMethod === 'edge-analysis') score += 12;
  if (m.fusion?.mode === 'hybrid-interior') score += 16;
  if (m.fusion?.mode === 'interior-only') score += 12;
  score += Math.round((m.fusion?.reliability || 0) * 12);
  if ((m.fusion?.interiorCount || 0) >= 2) score += 8;
  if (m.name && !isPlaceholderMosqueName(m.name) && !isGenericMosqueName(m.name)) score += 6;
  if (m.diff == null) score -= 18;
  if (m.convertedFrom?.converted) score -= 6;
  if ((m.geomComplexity || 0) > 0.62) score -= 8;
  else if ((m.geomComplexity || 0) > 0.46) score -= 4;
  if (manualRec?.moderation?.status === 'accepted') score += 6;
  if (manualRec?.moderation?.status === 'rejected') score -= 8;
  score = Math.max(0, Math.min(100, score));
  m.confidence = score;
  m.confidenceBand = score >= 80 ? 'high' : score >= 55 ? 'medium' : 'low';
  m.qualityBadges = [
    m.confidenceBand === 'high' ? 'High Confidence' : m.confidenceBand === 'medium' ? 'Medium Confidence' : 'Low Confidence',
    m.fusion?.mode || 'none',
    m.convertedFrom?.converted ? 'Converted Structure' : 'Native Mosque',
    (m.geomComplexity || 0) > 0.62 ? 'Complex Geometry' : (m.geomComplexity || 0) > 0.46 ? 'Irregular Geometry' : 'Simple Geometry',
    isPlaceholderMosqueName(m.name) ? 'Name Missing' : 'Name OK',
    manualRec?.moderation?.status ? `Manual:${manualRec.moderation.status}` : 'Manual:none'
  ];
  return score;
}

function getInteriorAxis(m) {
  const interior = getInteriorEvidenceList(m);
  if (!interior.length) return null;
  const local = weightedAxisMean180(interior.map(ev => ({ axis:ev.axis, weight:Math.max(0.2, Number(ev.confidence)||0.6) })));
  return local.axis;
}

function applyAxisFusion(m) {
  const candidates = [];
  const manualRec = getManualAxisRecord(m);
  const tagAxis = parseDirectionalTag(m.tags || {});
  if (tagAxis !== null) candidates.push({ axis:tagAxis, weight:0.95, label:'osm-direction' });
  if (m.baseAxis !== null && m.baseAxis !== undefined) {
    const w = m.baseMethod === 'osm-tag' ? 0.85 : 0.62;
    candidates.push({ axis:m.baseAxis, weight:w, label:m.baseMethod || 'building' });
  }
  // Exterior estimates are kept independent of indoor measurements.
  const interior = [];
  if (manualRec?.axis != null && manualRec?.moderation?.status === 'accepted') {
    const mw = 0.9 + 0.1 * (manualRec.moderation.score || 0.5);
    candidates.push({ axis:manualRec.axis, weight:mw, label:'manual-accepted' });
  }

  const fused = weightedAxisMean180(candidates);
  if (fused.axis === null) {
    m.axis = null;
    m.diff = null;
    m.status = 'unknown';
    m.method = m.baseMethod || 'none';
    m.fusion = { mode:'none', reliability:0, candidates:0 };
    m.convertedFrom = detectConversionInfo(m.tags || {});
    computeConfidenceScore(m);
    return m;
  }

  m.axis = fused.axis;
  m.diff = angDiff180(m.qibla % 180, m.axis);
  m.status = m.diff <= tol ? 'correct' : 'wrong';
  const hasInterior = interior.length > 0;
  const hasBase = m.baseAxis !== null && m.baseAxis !== undefined;
  m.method = hasInterior && hasBase ? 'hybrid-interior' : hasInterior ? 'interior-only' : (m.baseMethod || 'fused');
  m.fusion = {
    mode: m.method,
    reliability: fused.reliability,
    candidates: candidates.length,
    interiorCount: interior.length,
    manualStatus: manualRec?.moderation?.status || 'none'
  };
  m.convertedFrom = detectConversionInfo(m.tags || {});
  computeConfidenceScore(m);
  return m;
}
function aiModerateManualAxis(m, axis180) {
  const reasons = [];
  let score = 0.5;
  if (!Number.isFinite(axis180)) return { status:'rejected', score:0, reasons:['axis_nan'] };

  const base = m.baseAxis;
  const interiorAxis = getInteriorAxis(m);
  const diffQ = angDiff180(m.qibla % 180, axis180);
  const diffBase = base!=null ? angDiff180(base, axis180) : null;
  const diffInt = interiorAxis!=null ? angDiff180(interiorAxis, axis180) : null;

  if (diffQ <= 35) { score += 0.22; reasons.push('close_to_qibla'); }
  else if (diffQ <= 55) { score += 0.1; reasons.push('moderate_qibla_alignment'); }
  else { score -= 0.18; reasons.push('far_from_qibla'); }

  if (diffBase!=null) {
    if (diffBase <= 18) { score += 0.16; reasons.push('consistent_with_building'); }
    else if (diffBase > 70) { score -= 0.14; reasons.push('conflicts_building_axis'); }
  }
  if (diffInt!=null) {
    if (diffInt <= 14) { score += 0.26; reasons.push('consistent_with_interior'); }
    else if (diffInt > 65) { score -= 0.2; reasons.push('conflicts_interior_evidence'); }
  }

  if ((m.fusion?.interiorCount || 0) >= 2) score += 0.06;
  if (m.convertedFrom?.converted) score -= 0.04;

  score = Math.max(0, Math.min(1, score));
  let status = 'accepted';
  if (score < 0.42) status = 'rejected';
  else if (score < 0.57) status = 'pending';
  return { status, score, reasons };
}
function buildingQiblaEdge(polyCoords,qibla){
  if(!polyCoords||polyCoords.length<4) return null;
  const edges=[];
  for(let i=0;i<polyCoords.length-1;i++){
    const[lat1,lng1]=polyCoords[i],[lat2,lng2]=polyCoords[i+1];
    const dx=(lng2-lng1)*Math.cos(toRad((lat1+lat2)/2))*111320;
    const dy=(lat2-lat1)*111320;
    const len=Math.sqrt(dx*dx+dy*dy);
    if(len<0.5) continue;
    const angle=(toDeg(Math.atan2(dx,dy))+360)%180;
    edges.push({angle,len});
  }
  if(!edges.length) return null;
  const bins=new Array(36).fill(0);
  for(const{angle,len}of edges){
    const b=Math.floor(angle/5)%36;
    bins[b]+=len; bins[(b+1)%36]+=len*.3; bins[(b+35)%36]+=len*.3;
  }
  let maxBin=0;
  for(let i=1;i<36;i++) if(bins[i]>bins[maxBin]) maxBin=i;
  const dir1=maxBin*5;
  let secondBin=0;
  for(let i=0;i<36;i++){
    const d=Math.min(Math.abs(i-maxBin),36-Math.abs(i-maxBin));
    if(d>=3&&bins[i]>bins[secondBin]) secondBin=i;
  }
  const dir2=secondBin*5;
  const qU=qibla%180;
  const d1=angDiff180(dir1,qU),d2=angDiff180(dir2,qU);
  return{angle:d1<=d2?dir1:dir2,diff:Math.min(d1,d2)};
}

function angDiff180(a,b){ const d=Math.abs(((a-b)%180+180)%180); return Math.min(d,180-d); }

function computeGeometryComplexity(polyCoords) {
  if (!Array.isArray(polyCoords) || polyCoords.length < 4) return 0;
  const pts = polyCoords;
  const edges = [];
  for (let i = 0; i < pts.length - 1; i++) {
    const a = pts[i], b = pts[i+1];
    const dx = (b[1]-a[1]) * Math.cos(toRad((a[0]+b[0])/2)) * 111320;
    const dy = (b[0]-a[0]) * 111320;
    const len = Math.sqrt(dx*dx + dy*dy);
    if (len < 0.7) continue;
    const ang = (toDeg(Math.atan2(dx,dy)) + 360) % 180;
    edges.push({len, ang});
  }
  if (edges.length < 3) return 0;
  const total = edges.reduce((s,e) => s + e.len, 0) || 1;
  const bins = new Array(18).fill(0);
  edges.forEach(e => { bins[Math.floor(e.ang / 10) % 18] += e.len; });
  const entropy = -bins.reduce((s,v) => {
    if (!v) return s;
    const p = v / total;
    return s + p * Math.log2(p);
  }, 0) / Math.log2(18);
  const vertexPenalty = Math.min(1, Math.max(0, (pts.length - 6) / 18));
  return Math.max(0, Math.min(1, entropy * 0.72 + vertexPenalty * 0.28));
}
