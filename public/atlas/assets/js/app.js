
// ══════════════════════════════════════════════════════════════
//  CONSTANTS & STATE
// ══════════════════════════════════════════════════════════════
const KAABA = { lat: 21.4225, lng: 39.8262 };

// ── Tile cache: stores loaded bbox cells to avoid duplicate queries
// Key: "lat_lng_zoom" grid cell (0.05° grid), Value: true
const tileCache = new Set();
const tileModeCache = new Map();
// All processed mosque data (keyed by OSM id)
const mosqueDB = new Map();
const ISTANBUL_SNAPSHOT_URL = '/assets/data/istanbul-mosques-20261116.json';
let istanbulSnapshot;
let istanbulSnapshotDate;

let tol = 15;
let map = null;
let tileLayer = null;
let renderLayers = [];
let animLayers = [];
let focusPulseLayer = null;
let focusPulseRaf = 0;
let markerClusterLayer = null;
let placeBoundaryLayer = null;
let vpDebounceTimer = null;
let vpWatchdogTimer = null;
let vpRetryAfter = 0;
let vpStatus = 'idle';
let isVpLoading = false;
let activeViewportController = null;
let activeViewportLoadId = 0;
let vpPartialRenderTimer = 0;
let vpLastPartialRenderAt = 0;
let searchAreaAnchor = null;
let searchAreaArmed = false;
let lastSidebarVisiblePx = 0;
let heatLayer = null;
let heatVisible = false;
let scoreCardVisible = false;
let currentCity = '';
let denseModeNotified = false;
const wikidataLabelCache = new Map();
const mosqueIdentityCache = new Map();
const mosqueIdentityInFlight = new Map();
const NAME_ENRICH_KEY = 'qibla-name-enrich-v1';
const INTERIOR_KEY = 'qibla-interior-v1';
const SNAPSHOT_KEY = 'qibla-snapshots-v1';
const LANG_KEY = 'qibla-lang-v1';
const MANUAL_AXIS_KEY = 'qibla-manual-axis-v1';
const OUTDOOR_KEY = 'qibla-outdoor-v1';
const GEO_PROMPT_KEY = 'qibla-geo-prompt-v1';
const INTRO_DISMISSED_KEY = 'qibla-intro-dismissed-v1';
const PROJECT_CONTEXT_DISMISSED_KEY = 'qible-project-context-dismissed-v1';
const POPULARITY_KEY = 'qibla-popularity-v1';
const VISIT_TRAFFIC_KEY = 'qibla-visit-traffic-v1';
const CITY_SEARCH_HISTORY_KEY = 'qibla-city-history-v1';
const MOSQUE_IDENTITY_KEY = 'qibla-mosque-identity-v1';
const MOSQUE_IDENTITY_TTL_MS = 1000 * 60 * 60 * 24 * 30;
const nameEnrichCache = new Map();
const nameEnrichQueue = [];
const nameEnrichQueued = new Set();
let nameEnrichRunning = false;
let interiorDB = {};
let analysisLayerMode = 'final'; // final | raw | interior
let snapshots = [];
let currentLang = 'tr';
let manualAxisDB = {};
const popularityCache = new Map();
const popularityInFlight = new Set();
const visitTrafficCache = new Map();
let citySearchHistory = [];
const INTRO_COPY = {
  tr: {
    eyebrow: 'Kıble yönü analizi',
    title: 'Dünyadaki camilerin kıble doğruluğunu harita üzerinde inceleyin.',
    copy: 'OpenStreetMap verisiyle camilerin kıble sapmasını, şehir karşılaştırmalarını ve tarihsel yön değişimlerini görüntüleyin.',
    meta: 'Açık veri · Canlı tarama · 15° tolerans',
    primary: 'Haritayı Aç',
    close: 'Kapat'
  },
  en: {
    eyebrow: 'Qibla orientation analysis',
    title: 'Inspect mosque orientation accuracy on a live map.',
    copy: 'Use OpenStreetMap data to explore qibla deviation, compare cities, and trace historical direction patterns.',
    meta: 'Open data · Live scan · 15° tolerance',
    primary: 'Open the map',
    close: 'Close'
  }
};
let manualCapture = { active:false, markers:[], line:null, points:[] };
let compassState = { running:false, heading:null, qibla:null, loc:null, watchId:null };
let followState = { enabled:false, watchId:null, lastFixAt:0 };
let userGeoState = { lat:null, lng:null, enabled:false, ts:0 };
let uiState = { mapSyncWithCompass:false, outdoor:false, pullRefreshing:false, sheetSnap:20, liveMapCompass:false };
let m3dState = { renderer:null, scene:null, camera:null, raf:0, obj:null };
const MOBILE_SHEET_SNAP = Object.freeze({ min:20, half:50, full:95 });
let mobileSheetSnapIdx = 1;
let mobileSheetSyncTimer = 0;
const districtBoundaryCache = new Map();
const districtState = {
  enabled: false,
  reverseBusy: false,
  lastReverseAt: 0,
  reverseSeq: 0,
  hoverName: '',
  hoverContextCity: '',
  hoverContextCountry: '',
  selectedName: '',
  selectedGeo: null,
  selectedBBox: null,
  layer: null
};
const API_RATE = {
  nominatim: { nextAt:0, cooldown:0, minInterval:1100 },
  overpass: { nextAt:0, cooldown:0, minInterval:500 }
};
const GEO_CACHE_DB = 'qibla-geo-cache-v1';
const GEO_CACHE_STORE = 'bbox';
const GEO_CACHE_TTL_MS = 1000 * 60 * 60 * 24 * 5;
let geoCacheDb = null;
let geoCacheReady = false;

function haptic(ms = 10) {
  try {
    if (navigator.vibrate) navigator.vibrate(Math.max(5, Math.min(50, ms|0)));
  } catch {}
}

function setUserGeoState(lat, lng, enabled = true) {
  if (!Number.isFinite(lat) || !Number.isFinite(lng)) return;
  userGeoState.lat = lat;
  userGeoState.lng = lng;
  userGeoState.enabled = !!enabled;
  userGeoState.ts = Date.now();
}

function safeStorageGet(key, fallback = null) {
  try {
    const raw = localStorage.getItem(key);
    return raw == null ? fallback : raw;
  } catch {
    return fallback;
  }
}

function trimObjectByCount(obj, max = 300) {
  if (!obj || typeof obj !== 'object') return obj;
  const entries = Object.entries(obj);
  if (entries.length <= max) return obj;
  entries.sort((a,b) => (b[1]?.at || b[1]?.ts || b[1]?.time || 0) - (a[1]?.at || a[1]?.ts || a[1]?.time || 0));
  return Object.fromEntries(entries.slice(0, max));
}

function storageCleanup() {
  try {
    const rawSnaps = safeStorageGet(SNAPSHOT_KEY, '[]');
    let snaps = [];
    try { snaps = JSON.parse(rawSnaps) || []; } catch {}
    if (Array.isArray(snaps) && snaps.length > 80) localStorage.setItem(SNAPSHOT_KEY, JSON.stringify(snaps.slice(-80)));

    const rawName = safeStorageGet(NAME_ENRICH_KEY, '{}');
    let nameObj = {};
    try { nameObj = JSON.parse(rawName) || {}; } catch {}
    localStorage.setItem(NAME_ENRICH_KEY, JSON.stringify(trimObjectByCount(nameObj, 600)));

    const rawInt = safeStorageGet(INTERIOR_KEY, '{}');
    let intObj = {};
    try { intObj = JSON.parse(rawInt) || {}; } catch {}
    localStorage.setItem(INTERIOR_KEY, JSON.stringify(trimObjectByCount(intObj, 220)));

    const rawManual = safeStorageGet(MANUAL_AXIS_KEY, '{}');
    let manObj = {};
    try { manObj = JSON.parse(rawManual) || {}; } catch {}
    localStorage.setItem(MANUAL_AXIS_KEY, JSON.stringify(trimObjectByCount(manObj, 380)));

    const rawIdentity = safeStorageGet(MOSQUE_IDENTITY_KEY, '{}');
    let idObj = {};
    try { idObj = JSON.parse(rawIdentity) || {}; } catch {}
    localStorage.setItem(MOSQUE_IDENTITY_KEY, JSON.stringify(trimObjectByCount(idObj, 650)));

    const lbKey = 'qibla-leaderboard-v2';
    const rawLb = safeStorageGet(lbKey, '[]');
    let lb = [];
    try { lb = JSON.parse(rawLb) || []; } catch {}
    if (Array.isArray(lb) && lb.length > 320) localStorage.setItem(lbKey, JSON.stringify(lb.slice(0, 320)));
  } catch {}
}

function safeStorageSet(key, value) {
  try {
    localStorage.setItem(key, value);
    return true;
  } catch {
    storageCleanup();
    try {
      localStorage.setItem(key, value);
      return true;
    } catch {
      return false;
    }
  }
}

function ensureImageAltAttributes(root = document) {
  try {
    const imgs = root.querySelectorAll?.('img') || [];
    imgs.forEach((img, idx) => {
      const current = String(img.getAttribute('alt') || '').trim();
      if (current) return;
      const decorative = img.closest('.logo-q, .mob-brand-icon, .mob-pill-logo');
      if (decorative) {
        img.setAttribute('alt', 'Qible logo');
        return;
      }
      const hint = String(
        img.getAttribute('aria-label') ||
        img.getAttribute('title') ||
        img.getAttribute('data-alt') ||
        img.id ||
        img.className ||
        ''
      ).trim();
      img.setAttribute('alt', hint ? `Qible image: ${hint}` : `Qible image ${idx + 1}`);
    });
  } catch {}
}

function resolveInitialLang() {
  const forced = String(window.__QIBLE_FORCE_LANG || '').toLowerCase();
  if (forced === 'en' || forced === 'tr') return forced;

  const pathLang = (location.pathname.match(/^\/(en|tr)(\/|$)/i)?.[1] || '').toLowerCase();
  if (pathLang === 'en' || pathLang === 'tr') return pathLang;

  const qs = new URLSearchParams(location.search);
  const queryLang = String(qs.get('hl') || qs.get('lang') || '').toLowerCase();
  if (queryLang === 'en' || queryLang === 'tr') return queryLang;

  const saved = safeStorageGet(LANG_KEY, 'tr') || 'tr';
  return saved === 'en' ? 'en' : 'tr';
}

let activeSearchController = null;
let lastMapMoveTrackAt = 0;

function gaTrack(eventName, params = {}) {
  try {
    if (typeof gtag !== 'function' || !eventName) return;
    const clean = {};
    Object.entries(params || {}).forEach(([k, v]) => {
      if (v == null) return;
      if (typeof v === 'number' && Number.isFinite(v)) clean[k] = v;
      else if (typeof v === 'boolean') clean[k] = v ? 1 : 0;
      else clean[k] = String(v).slice(0, 120);
    });
    gtag('event', eventName, clean);
  } catch {}
}

function trackEditorialOutboundClicks() {
  document.addEventListener('click', (event) => {
    const link = event.target?.closest?.('a[href*="guzingoksu.com"]');
    if (!link) return;
    const surface = link.dataset.surface
      || (link.closest('.project-context') ? 'project_context' : '')
      || (link.closest('.creator-block-sidebar') ? 'sidebar_creator' : '')
      || (link.closest('.creator-block-drawer') ? 'drawer_creator' : '')
      || (link.closest('.creator-block-seo') ? 'seo_creator' : '')
      || 'editorial_link';
    gaTrack('editorial_outbound_click', {
      surface,
      href: link.getAttribute('href') || ''
    });
  }, { passive: true });
}

function makeAbortError(msg = 'Arama iptal edildi') {
  const err = new Error(msg);
  err.name = 'AbortError';
  return err;
}

function throwIfAborted(signal) {
  if (signal?.aborted) throw makeAbortError();
}

function waitWithAbort(ms, signal) {
  if (!ms || ms <= 0) {
    throwIfAborted(signal);
    return Promise.resolve();
  }
  return new Promise((resolve, reject) => {
    if (signal?.aborted) return reject(makeAbortError());
    const timer = setTimeout(() => {
      cleanup();
      resolve();
    }, ms);
    const onAbort = () => {
      cleanup();
      reject(makeAbortError());
    };
    const cleanup = () => {
      clearTimeout(timer);
      signal?.removeEventListener('abort', onAbort);
    };
    signal?.addEventListener('abort', onAbort, { once:true });
  });
}

function createLinkedAbortController(parentSignal) {
  const ctrl = new AbortController();
  if (!parentSignal) return ctrl;
  if (parentSignal.aborted) {
    ctrl.abort();
    return ctrl;
  }
  const onAbort = () => ctrl.abort();
  parentSignal.addEventListener('abort', onAbort, { once:true });
  return ctrl;
}

function isOverlayVisible() {
  return document.getElementById('overlay')?.style.display === 'flex';
}

function syncSearchCancelUi() {
  const btn = document.getElementById('ov-cancel');
  if (!btn) return;
  btn.style.display = activeSearchController ? 'inline-flex' : 'none';
}

function cancelActiveSearch(opts = {}) {
  if (!activeSearchController) return false;
  try { activeSearchController.abort(); } catch {}
  activeSearchController = null;
  syncSearchCancelUi();
  setVpStatus('idle');
  hideMini();
  setOv(false);
  if (!opts.silent) toast('Arama iptal edildi', 1800);
  return true;
}

async function limitedFetch(url, opts = {}, policy = {}) {
  const signal = policy.signal;
  const hostKey = policy.hostKey || (String(url).includes('nominatim') ? 'nominatim' : 'overpass');
  const st = API_RATE[hostKey] || { nextAt:0, cooldown:0, minInterval:650 };
  const retries = Number.isFinite(policy.retries) ? policy.retries : 2;
  const timeoutMs = Number.isFinite(policy.timeoutMs) ? policy.timeoutMs : 30000;
  const baseBackoff = Number.isFinite(policy.backoffMs) ? policy.backoffMs : 900;
  st.minInterval = Math.max(st.minInterval || 0, policy.minInterval || st.minInterval || 450);
  API_RATE[hostKey] = st;

  for (let i = 0; i <= retries; i++) {
    throwIfAborted(signal);
    const wait = Math.max(0, (st.nextAt || 0) - Date.now());
    if (wait > 0) await waitWithAbort(wait, signal);
    const ctrl = new AbortController();
    const timer = setTimeout(() => ctrl.abort(), timeoutMs);
    const onAbort = () => ctrl.abort();
    signal?.addEventListener('abort', onAbort, { once:true });
    try {
      throwIfAborted(signal);
      const r = await fetch(url, { ...opts, signal: ctrl.signal });
      clearTimeout(timer);
      signal?.removeEventListener('abort', onAbort);
      if (r.status === 429 || r.status === 503) {
        st.cooldown = Math.min(12000, Math.max(1100, st.cooldown ? st.cooldown * 1.65 : 1200));
        st.nextAt = Date.now() + st.cooldown + Math.round(Math.random() * 350);
        if (i < retries) continue;
      } else {
        st.cooldown = Math.max(0, Math.floor((st.cooldown || 0) * 0.55));
        st.nextAt = Date.now() + st.minInterval;
      }
      return r;
    } catch (e) {
      clearTimeout(timer);
      signal?.removeEventListener('abort', onAbort);
      if (signal?.aborted) throw makeAbortError();
      if (i >= retries) throw e;
      const pause = baseBackoff * Math.pow(1.6, i) + Math.round(Math.random()*220);
      st.nextAt = Date.now() + pause;
      await waitWithAbort(pause, signal);
    }
  }
  throw new Error('Ağ isteği sınır nedeniyle başarısız');
}

async function nominatimFetchJson(url, headers = {}, policy = {}) {
  const r = await limitedFetch(url, { headers:{'User-Agent':'QiblaChecker/1.0', ...headers} }, { hostKey:'nominatim', minInterval:1100, retries:2, timeoutMs:22000, backoffMs:1100, signal:policy.signal });
  if (!r.ok) throw new Error(`Nominatim HTTP ${r.status}`);
  return r.json();
}

function districtNameFromAddress(addr = {}) {
  return (addr.city_district || addr.county || addr.township || addr.municipality || addr.state_district || addr.suburb || '').trim();
}

function districtContextCity(addr = {}) {
  return (addr.city || addr.town || addr.municipality || addr.province || addr.state || currentCity || '').trim();
}

function districtCacheKey(name, city = '', country = '') {
  return `${normalize(trLower(name || ''))}|${normalize(trLower(city || ''))}|${normalize(trLower(country || ''))}`;
}

function updateDistrictUi() {
  const btn = document.getElementById('btn-district');
  if (btn) btn.classList.toggle('active', districtState.enabled || !!districtState.selectedGeo);

  const chip = document.getElementById('district-hover-chip');
  if (chip) {
    if (!districtState.enabled) {
      chip.classList.remove('show');
    } else if (districtState.hoverName) {
      chip.textContent = currentLang === 'en'
        ? `District: ${districtState.hoverName} (tap to select)`
        : `İlçe: ${districtState.hoverName} (seçmek için tıkla)`;
      chip.classList.add('show');
    } else {
      chip.textContent = currentLang === 'en'
        ? 'District mode: move over the map'
        : 'İlçe modu: harita üzerinde gezdirin';
      chip.classList.add('show');
    }
  }

  const pill = document.getElementById('district-pill');
  const txt = document.getElementById('district-pill-text');
  if (pill && txt) {
    if (districtState.selectedName) {
      txt.textContent = currentLang === 'en'
        ? `District: ${districtState.selectedName}`
        : `İlçe: ${districtState.selectedName}`;
      pill.classList.add('show');
    } else {
      txt.textContent = '—';
      pill.classList.remove('show');
    }
  }
}

function computeGeoBBox(geo) {
  let minLat = Infinity, minLng = Infinity, maxLat = -Infinity, maxLng = -Infinity;
  const walk = (coords) => {
    if (!Array.isArray(coords) || !coords.length) return;
    if (typeof coords[0] === 'number') {
      const lng = Number(coords[0]);
      const lat = Number(coords[1]);
      if (!Number.isFinite(lat) || !Number.isFinite(lng)) return;
      if (lat < minLat) minLat = lat;
      if (lat > maxLat) maxLat = lat;
      if (lng < minLng) minLng = lng;
      if (lng > maxLng) maxLng = lng;
      return;
    }
    coords.forEach(walk);
  };
  walk(geo?.coordinates);
  if (!Number.isFinite(minLat) || !Number.isFinite(minLng) || !Number.isFinite(maxLat) || !Number.isFinite(maxLng)) return null;
  return { minLat, minLng, maxLat, maxLng };
}

function pointInRing(lng, lat, ring = []) {
  let inside = false;
  for (let i = 0, j = ring.length - 1; i < ring.length; j = i++) {
    const xi = ring[i][0], yi = ring[i][1];
    const xj = ring[j][0], yj = ring[j][1];
    const intersect = ((yi > lat) !== (yj > lat))
      && (lng < (xj - xi) * (lat - yi) / ((yj - yi) || 1e-12) + xi);
    if (intersect) inside = !inside;
  }
  return inside;
}

function pointInGeoJson(lng, lat, geo) {
  if (!geo || !geo.type) return false;
  if (geo.type === 'Polygon') {
    const rings = geo.coordinates || [];
    if (!rings.length) return false;
    if (!pointInRing(lng, lat, rings[0])) return false;
    for (let i = 1; i < rings.length; i++) if (pointInRing(lng, lat, rings[i])) return false;
    return true;
  }
  if (geo.type === 'MultiPolygon') {
    const polys = geo.coordinates || [];
    for (const poly of polys) {
      if (!poly.length) continue;
      if (!pointInRing(lng, lat, poly[0])) continue;
      let inHole = false;
      for (let i = 1; i < poly.length; i++) if (pointInRing(lng, lat, poly[i])) { inHole = true; break; }
      if (!inHole) return true;
    }
    return false;
  }
  return false;
}

function mosqueInSelectedDistrict(m) {
  if (!districtState.selectedGeo) return true;
  const b = districtState.selectedBBox;
  if (b) {
    if (m.lat < b.minLat || m.lat > b.maxLat || m.lng < b.minLng || m.lng > b.maxLng) return false;
  }
  return pointInGeoJson(m.lng, m.lat, districtState.selectedGeo);
}

function getVisibleMosques(pad = 0.1) {
  if (!map) return [];
  const bounds = map.getBounds().pad(pad);
  let vis = [...mosqueDB.values()].filter(m => bounds.contains([m.lat, m.lng]));
  if (districtState.selectedGeo) vis = vis.filter(mosqueInSelectedDistrict);
  return vis;
}

function clearDistrictSelection(silent = false) {
  if (districtState.layer && map) {
    try { map.removeLayer(districtState.layer); } catch {}
  }
  districtState.layer = null;
  districtState.selectedName = '';
  districtState.selectedGeo = null;
  districtState.selectedBBox = null;
  updateDistrictUi();
  if (!silent) toast('İlçe filtresi temizlendi', 2200);
}

function setDistrictSelection(name, geo) {
  clearDistrictSelection(true);
  districtState.selectedName = name || '';
  districtState.selectedGeo = geo || null;
  districtState.selectedBBox = computeGeoBBox(geo);
  if (map && geo) {
    districtState.layer = L.geoJSON(geo, {
      style: {
        color: '#60a5fa',
        weight: 2,
        fillColor: '#60a5fa',
        fillOpacity: 0.08,
        dashArray: '6 4'
      }
    }).addTo(map);
    try { districtState.layer.bringToBack(); } catch {}
  }
  updateDistrictUi();
}

const OSM_TILES = {
  url: 'https://tile.openstreetmap.org/{z}/{x}/{y}.png',
  opts: {
    attribution: '&copy; <a href="https://www.openstreetmap.org/copyright">OpenStreetMap contributors</a>',
    maxZoom: 19
  }
};
const TILES = {
  dark: OSM_TILES,
  osm: OSM_TILES,
  satellite: { url:'https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}', opts:{ attribution:'©Esri ©OSM', maxZoom:19 } }
};
let currentLayer = 'dark';

// ══════════════════════════════════════════════════════════════
//  BOOTSTRAP
// ══════════════════════════════════════════════════════════════
function loadScript(src) {
  return new Promise((res,rej) => {
    const s = document.createElement('script');
    s.src = src;
    s.async = true;
    const timer = setTimeout(() => {
      try { s.remove(); } catch {}
      rej(new Error('timeout ' + src));
    }, 9000);
    s.onload = () => { clearTimeout(timer); res(); };
    s.onerror = () => { clearTimeout(timer); rej(new Error('load failed ' + src)); };
    document.head.appendChild(s);
  });
}

async function initGeoCacheDb() {
  if (geoCacheReady || !window.indexedDB) return;
  await new Promise((resolve) => {
    try {
      const req = indexedDB.open(GEO_CACHE_DB, 1);
      req.onupgradeneeded = () => {
        const db = req.result;
        if (!db.objectStoreNames.contains(GEO_CACHE_STORE)) {
          db.createObjectStore(GEO_CACHE_STORE, { keyPath:'k' });
        }
      };
      req.onsuccess = () => {
        geoCacheDb = req.result;
        geoCacheReady = true;
        resolve();
      };
      req.onerror = () => resolve();
    } catch {
      resolve();
    }
  });
}

async function geoCacheGet(cellKey, mode = 'full') {
  if (!cellKey) return null;
  await initGeoCacheDb();
  if (!geoCacheDb) return null;
  const cacheKey = `${cellKey}:${mode === 'lite' ? 'lite-v2' : mode}`;
  return new Promise((resolve) => {
    try {
      const tx = geoCacheDb.transaction(GEO_CACHE_STORE, 'readonly');
      const st = tx.objectStore(GEO_CACHE_STORE);
      const req = st.get(cacheKey);
      req.onsuccess = () => {
        const row = req.result;
        if (!row || !Array.isArray(row.elements)) return resolve(null);
        if (!Number.isFinite(row.ts) || (Date.now() - row.ts) > GEO_CACHE_TTL_MS) return resolve(null);
        resolve(row.elements);
      };
      req.onerror = () => resolve(null);
    } catch {
      resolve(null);
    }
  });
}

async function geoCacheSet(cellKey, elements, mode = 'full') {
  if (!cellKey || !Array.isArray(elements)) return;
  await initGeoCacheDb();
  if (!geoCacheDb) return;
  const cacheKey = `${cellKey}:${mode === 'lite' ? 'lite-v2' : mode}`;
  try {
    const tx = geoCacheDb.transaction(GEO_CACHE_STORE, 'readwrite');
    tx.objectStore(GEO_CACHE_STORE).put({ k:cacheKey, ts:Date.now(), elements });
  } catch {}
}

async function bootstrap() {
  ensureImageAltAttributes(document);
  trackEditorialOutboundClicks();
  initGeoCacheDb();
  loadNameEnrichCache();
  loadMosqueIdentityCache();
  loadPopularityCache();
  loadVisitTrafficCache();
  loadCitySearchHistory();
  loadInteriorDB();
  loadManualAxisDB();
  loadSnapshots();
  const langSaved = resolveInitialLang();
  const outdoorSaved = safeStorageGet(OUTDOOR_KEY, '0');
  if (String(outdoorSaved) === '1') {
    uiState.outdoor = true;
    document.body.classList.add('outdoor-mode');
  }
  document.getElementById('btn-outdoor')?.classList.toggle('active', uiState.outdoor);
  document.getElementById('mob-btn-outdoor')?.classList.toggle('active', uiState.outdoor);
  setLang(langSaved, true);
  setOv(true, currentLang === 'en' ? 'Loading map...' : 'Harita yükleniyor...', currentLang === 'en' ? 'Initializing Leaflet.js' : 'Leaflet.js başlatılıyor');
  if (!window.L || !window.L.map) {
    setOv(false);
    toast(currentLang === 'en' ? ' Map library missing (local file missing)' : ' Harita kütüphanesi bulunamadı (lokal dosya eksik)', 9000);
    return;
  }
  try {
    initMap();
  } catch (e) {
    setOv(false);
    toast((currentLang === 'en' ? ' Initialization error: ' : ' Başlatma hatası: ') + (e?.message || (currentLang === 'en' ? 'unknown' : 'bilinmeyen')), 9000);
    console.error(e);
  }
}

function initMap() {
  map = L.map('map', { center:[41.015,28.979], zoom:13, zoomControl:false });
  updateBaseLayer(currentLayer);
  L.control.zoom({ position:'bottomleft' }).addTo(map);

  // Kaaba marker (permanent)
  L.circleMarker([KAABA.lat,KAABA.lng],{ radius:9,fillColor:'#c9a84c',color:'#e8c97a',weight:2,fillOpacity:1 })
    .addTo(map).bindPopup('<div style="font-family:monospace;color:#c9a84c;font-weight:700"> Kâbe<br><small style="color:#888">21.4225°N 39.8262°E</small></div>');

  // ── VIEWPORT EVENTS — debounced auto-load
  map.on('moveend zoomend', () => {
    // Zoom < 11 → too wide, skip auto-load
    if (map.getZoom() < 11) { setVpStatus('idle'); hideSearchAreaButton(); return; }
    // Repaint immediately for already-cached data in current view.
    if (mosqueDB.size) renderAll();
    maybeArmSearchAreaButton();
    scheduleViewportLoad(420);
    const now = Date.now();
    if (now - lastMapMoveTrackAt > 6000) {
      lastMapMoveTrackAt = now;
      const c = map.getCenter();
      gaTrack('map_move', {
        zoom: Number(map.getZoom() || 0),
        lat: Number(c.lat.toFixed(4)),
        lng: Number(c.lng.toFixed(4))
      });
    }
  });
  map.on('moveend zoomend', updateHashFromMap);
  map.on('dragstart', () => {
    if (followState.enabled) {
      stopFollowLock(true);
      toast(currentLang === 'en' ? 'Follow lock disabled by manual panning' : 'Takip kilidi manuel kaydırma ile kapatıldı', 2200);
    }
  });

  // Wire buttons
  document.getElementById('search-btn').onclick = doSearch;
  document.getElementById('loc-btn').onclick    = useMyLocation;
  document.getElementById('btn-district').onclick = toggleDistrictMode;
  document.getElementById('district-pill-clear').onclick = () => {
    clearDistrictSelection();
    renderAll();
  };
  document.getElementById('city-input').onkeydown = e => {
    if (e.key !== 'Enter') return;
    e.preventDefault();
    const dd = document.getElementById('city-smart-dd');
    const q = document.getElementById('city-input').value.trim();
    if (isLikelyMosqueQuery(q)) {
      cityDropdownIdx = -1;
      closeCitySmartDropdown();
      doSearch();
      return;
    }
    if (dd?.classList.contains('show') && cityDropdownIdx >= 0) return;
    if (dd?.classList.contains('show')) return;
    doSearch();
  };
  const searchBox = document.querySelector('.floating-search .search-box');
  if (searchBox) {
    searchBox.addEventListener('focusin', () => {
      document.body.classList.add('search-expanded');
    });
    searchBox.addEventListener('focusout', () => {
      setTimeout(() => {
        if (!searchBox.contains(document.activeElement)) {
          document.body.classList.remove('search-expanded');
        }
      }, 0);
    });
  }
  document.getElementById('tol').oninput = e => { tol=+e.target.value; document.getElementById('tol-val').textContent=tol+'°'; recompute(); };
  const mq = document.getElementById('mob-quick-city');
  if (mq) mq.value = document.getElementById('city-input').value || '';

  // Init mosque search
  initMosqueSearch();
  initTopSmartSearch();
  initSidebarPullToRefresh();
  initSidebarSnapSheet();

  // Close qibla panel on map click (not on marker)
  map.on('click', hideQiblaPanel);
  map.on('click', () => hideProjectContext(true));
  map.on('dragstart zoomstart', () => hideProjectContext(true));
  map.on('mousemove', onDistrictMouseMove);
  map.on('click', onDistrictMapClick);
  map.on('mouseout', () => {
    if (!districtState.enabled) return;
    districtState.hoverName = '';
    updateDistrictUi();
  });

  // Always start from clean home state on refresh/load (no hash restore, empty search).
  _hashUpdating = true;
  if (!location.pathname.includes('/tools/')) history.replaceState(null, '', location.pathname);
  _hashUpdating = false;
  currentCity = '';
  document.getElementById('city-input').value = '';
  if (mq) mq.value = '';
  updateDistrictUi();
  setOv(false);
  searchAreaAnchor = map.getCenter();
  hideSearchAreaButton();
  if (map.getZoom() >= 11) {
    showIstanbulSnapshot();
    scheduleViewportLoad(260);
  }
  startViewportWatchdog();
  ensureImageAltAttributes(document);
}

async function autoLocateOnStartup() {
  if (!navigator.geolocation) return false;
  const pref = safeStorageGet(GEO_PROMPT_KEY, '');
  if (pref === 'denied') return false;
  try {
    if (!navigator.permissions?.query) {
      const ok = await useMyLocation({ showToast:false, source:'auto' });
      safeStorageSet(GEO_PROMPT_KEY, ok ? 'granted' : 'denied');
      return ok;
    }
    const perm = await navigator.permissions.query({ name:'geolocation' });
    if (perm.state === 'granted') {
      const ok = await useMyLocation({ showToast:false, source:'auto' });
      safeStorageSet(GEO_PROMPT_KEY, ok ? 'granted' : 'denied');
      return ok;
    }
    if (perm.state === 'prompt') {
      const ok = await useMyLocation({ showToast:false, source:'auto' });
      safeStorageSet(GEO_PROMPT_KEY, ok ? 'granted' : 'denied');
      return ok;
    }
    safeStorageSet(GEO_PROMPT_KEY, 'denied');
    return false;
  } catch {
    return false;
  }
}

function toggleDistrictMode() {
  districtState.enabled = !districtState.enabled;
  districtState.hoverName = '';
  updateDistrictUi();
  toast(
    districtState.enabled
      ? (currentLang === 'en' ? 'District mode active: move over the map and tap' : 'İlçe modu aktif: harita üzerinde gezdirip tıklayın')
      : (currentLang === 'en' ? 'District mode disabled' : 'İlçe modu kapatıldı'),
    2200
  );
}

async function onDistrictMouseMove(e) {
  if (!districtState.enabled || !e?.latlng) return;
  const now = Date.now();
  if (districtState.reverseBusy || (now - districtState.lastReverseAt) < 1200) return;
  districtState.lastReverseAt = now;
  districtState.reverseBusy = true;
  const seq = ++districtState.reverseSeq;
  try {
    const { lat, lng } = e.latlng;
    const url = `https://nominatim.openstreetmap.org/reverse?lat=${lat}&lon=${lng}&format=jsonv2&zoom=12&addressdetails=1`;
    const d = await nominatimFetchJson(url, {'Accept-Language':'tr,en'});
    if (seq !== districtState.reverseSeq) return;
    const addr = d?.address || {};
    districtState.hoverName = districtNameFromAddress(addr);
    districtState.hoverContextCity = districtContextCity(addr);
    districtState.hoverContextCountry = (addr.country || '').trim();
    updateDistrictUi();
  } catch {}
  districtState.reverseBusy = false;
}

function pickDistrictPolygonResult(items = [], districtName = '', contextCity = '') {
  if (!items.length) return null;
  const dn = normalize(trLower(districtName || ''));
  const cn = normalize(trLower(contextCity || ''));
  const ranked = items.map(it => {
    const addr = it.address || {};
    const cls = trLower(it.class || '');
    const type = trLower(it.type || '');
    const disp = normalize(trLower(it.display_name || ''));
    const addrDistrict = normalize(trLower(districtNameFromAddress(addr) || ''));
    const addrCity = normalize(trLower(districtContextCity(addr) || ''));
    let s = Number(it.importance || 0) * 40;
    if (cls === 'boundary') s += 55;
    if (type === 'administrative') s += 35;
    if (addrDistrict && addrDistrict === dn) s += 120;
    if (dn && disp.includes(dn)) s += 30;
    if (cn && addrCity === cn) s += 35;
    if (cn && disp.includes(cn)) s += 20;
    if (!it.geojson) s -= 1000;
    return { it, s };
  }).sort((a,b) => b.s - a.s);
  return ranked[0]?.it || null;
}

async function fetchDistrictPolygonByName(name, contextCity = '', contextCountry = '') {
  const key = districtCacheKey(name, contextCity, contextCountry);
  if (districtBoundaryCache.has(key)) return districtBoundaryCache.get(key);
  const q = [name, contextCity, contextCountry].filter(Boolean).join(', ');
  const url = `https://nominatim.openstreetmap.org/search?format=jsonv2&limit=8&polygon_geojson=1&addressdetails=1&q=${encodeURIComponent(q)}`;
  const rows = await nominatimFetchJson(url, {'Accept-Language':'tr,en'});
  const best = pickDistrictPolygonResult(rows || [], name, contextCity);
  const geo = best?.geojson || null;
  districtBoundaryCache.set(key, geo);
  return geo;
}

async function onDistrictMapClick(e) {
  if (!districtState.enabled || !e?.latlng) return;
  const t = e?.originalEvent?.target;
  if (t && t.classList && t.classList.contains('leaflet-interactive')) return;
  if (!districtState.hoverName) {
    toast(currentLang === 'en' ? 'No district was detected at this point. Move slightly and try again.' : 'Bu noktada ilçe algılanamadı, biraz hareket ettirip tekrar deneyin', 2400);
    return;
  }
  const name = districtState.hoverName;
  const city = districtState.hoverContextCity;
  const country = districtState.hoverContextCountry;
  showMini(currentLang === 'en' ? `Loading district boundary: ${name}` : `İlçe sınırı yükleniyor: ${name}`);
  try {
    const geo = await fetchDistrictPolygonByName(name, city, country);
    if (!geo) throw new Error(currentLang === 'en' ? 'District boundary not found' : 'İlçe sınırı bulunamadı');
    setDistrictSelection(name, geo);
    renderAll();
    toast(currentLang === 'en' ? `District selected: ${name}` : `İlçe seçildi: ${name}`, 2400);
  } catch (err) {
    toast(currentLang === 'en' ? `District selection failed: ${err?.message || 'unknown error'}` : `İlçe seçilemedi: ${err?.message || 'bilinmeyen hata'}`, 3200);
  }
  hideMini();
}

function updateBaseLayer(type) {
  const source = TILES[type];
  if (!tileLayer || source !== TILES[currentLayer]) {
    if (tileLayer) map.removeLayer(tileLayer);
    tileLayer = L.tileLayer(source.url, source.opts).addTo(map);
    tileLayer.bringToBack();
  }
  tileLayer.getContainer().classList.toggle('qible-dark-tiles', type === 'dark');
  currentLayer = type;
}

function switchLayer(type) {
  if (!map || type === currentLayer) return;
  updateBaseLayer(type);
  setLayerButtonActive(type);
}

function setLayerButtonActive(type) {
  const normalized = type === 'satellite' ? 'sat' : type;
  const ids = ['btn-'+normalized, 'mob-btn-'+normalized, 'mob-fab-'+normalized];
  ['dark','sat','osm'].forEach(key => {
    const targets = ['btn-'+key, 'mob-btn-'+key, 'mob-fab-'+key];
    targets.forEach(id => document.getElementById(id)?.classList.remove('active'));
  });
  ids.forEach(id => document.getElementById(id)?.classList.add('active'));
}

// ══════════════════════════════════════════════════════════════
//  TILE CACHE SYSTEM
// ══════════════════════════════════════════════════════════════
// Divide world into 0.08° grid cells. Track which cells are loaded.
const GRID = 0.08;

async function showIstanbulSnapshot() {
  try {
    istanbulSnapshot ??= fetch(ISTANBUL_SNAPSHOT_URL).then(response => {
      if (!response.ok) throw new Error(`Istanbul snapshot HTTP ${response.status}`);
      return response.json();
    }).catch(err => {
      istanbulSnapshot = undefined;
      throw err;
    });
    const data = await istanbulSnapshot;
    if (currentCity || activeSearchController || !map.getBounds().intersects(data.bounds)) return;
    istanbulSnapshotDate = new Date(data.osm3s.timestamp_osm_base);
    if (processElements(data.elements, { snapshot: true })) renderAll();
  } catch (error) {
    console.warn('Istanbul snapshot unavailable', error);
  }
}

function gridCellKey(lat, lng) {
  return `${lat.toFixed(3)}_${lng.toFixed(3)}`;
}

function gridCellKeyAt(lat, lng) {
  return gridCellKey(Math.floor(lat / GRID) * GRID, Math.floor(lng / GRID) * GRID);
}

function queryModeRank(mode = 'lite') {
  return mode === 'full' ? 2 : 1;
}

function hasCachedCell(cellKey, requiredMode = 'lite') {
  const cachedMode = tileModeCache.get(cellKey);
  return cachedMode !== undefined && queryModeRank(cachedMode) >= queryModeRank(requiredMode);
}

function markCellCached(cellKey, mode = 'lite') {
  if (!cellKey) return;
  tileCache.add(cellKey);
  if (!hasCachedCell(cellKey, mode)) tileModeCache.set(cellKey, mode);
}

function boundsToGridCells(bounds) {
  const cells = [];
  const s = Math.floor(bounds.getSouth()/GRID)*GRID;
  const n = Math.ceil(bounds.getNorth()/GRID)*GRID;
  const w = Math.floor(bounds.getWest()/GRID)*GRID;
  const e = Math.ceil(bounds.getEast()/GRID)*GRID;
  for (let la=s; la<n; la+=GRID)
    for (let ln=w; ln<e; ln+=GRID)
      cells.push({ key:gridCellKey(la, ln), lat:la+GRID/2, lng:ln+GRID/2 });
  return cells;
}

function getUncachedCells(bounds, requiredMode = 'lite') {
  return boundsToGridCells(bounds).filter(c => !hasCachedCell(c.key, requiredMode));
}

function hideSearchAreaButton() {
  const btn = document.getElementById('search-area-btn');
  if (!btn) return;
  btn.classList.remove('show');
  btn.classList.remove('loading');
  btn.classList.remove('armed');
  btn.disabled = false;
  btn.textContent = currentLang === 'en' ? 'Search this area' : 'Bu alanı tara';
  searchAreaArmed = false;
}

function maybeArmSearchAreaButton() {
  const btn = document.getElementById('search-area-btn');
  if (!btn || !map || map.getZoom() < 11) return;
  const c = map.getCenter();
  if (!searchAreaAnchor) return;
  const km = greatCircleKm(c.lat, c.lng, searchAreaAnchor.lat, searchAreaAnchor.lng);
  if (!Number.isFinite(km)) return;
  const z = map.getZoom();
  const thresholdKm = z >= 15 ? 0.15 : z >= 13 ? 0.3 : 0.5;
  if (km >= thresholdKm) {
    btn.classList.add('show');
    btn.classList.add('armed');
    searchAreaArmed = true;
  }
}

async function refreshSearchArea() {
  if (!map) return;
  const btn = document.getElementById('search-area-btn');
  if (btn) {
    btn.classList.add('show', 'loading');
    btn.disabled = true;
    btn.textContent = currentLang === 'en' ? 'Scanning...' : 'Taranıyor...';
  }
  const bounds = map.getBounds();
  const cells = boundsToGridCells(bounds);
  for (const c of cells) {
    tileCache.delete(c.key);
    tileModeCache.delete(c.key);
  }
  updateCacheUI();
  searchAreaAnchor = map.getCenter();
  try {
    if (await loadViewport()) {
      toast(currentLang === 'en' ? 'This area was refreshed' : 'Bu alan güncellendi', 1400);
    }
  } catch {}
  hideSearchAreaButton();
}

function scheduleViewportLoad(delayMs = 420, opts = {}) {
  clearTimeout(vpDebounceTimer);
  if (!map || map.getZoom() < 11) {
    setVpStatus('idle');
    return;
  }
  if (activeViewportController) {
    try { activeViewportController.abort(); } catch {}
  }
  vpDebounceTimer = setTimeout(() => {
    if (!map || map.getZoom() < 11) {
      setVpStatus('idle');
      return;
    }
    loadViewport(opts);
  }, Math.max(0, delayMs | 0));
}

function startViewportWatchdog() {
  clearInterval(vpWatchdogTimer);
  vpWatchdogTimer = setInterval(() => {
    if (!map || document.hidden || isVpLoading || Date.now() < vpRetryAfter || map.getZoom() < 11) return;
    const requiredMode = map.getZoom() >= 13 ? 'full' : 'lite';
    const uncached = getUncachedCells(map.getBounds(), requiredMode);
    if (uncached.length) scheduleViewportLoad(120);
  }, 2500);
}

function scheduleViewportPartialRender(loadId, force = false) {
  if (!map || activeViewportLoadId !== loadId || !mosqueDB.size) return;
  const run = () => {
    vpPartialRenderTimer = 0;
    if (!map || activeViewportLoadId !== loadId || !mosqueDB.size) return;
    vpLastPartialRenderAt = Date.now();
    renderAll();
  };
  if (force) {
    if (vpPartialRenderTimer) {
      clearTimeout(vpPartialRenderTimer);
      vpPartialRenderTimer = 0;
    }
    run();
    return;
  }
  if ((Date.now() - vpLastPartialRenderAt) > 220) {
    run();
    return;
  }
  if (vpPartialRenderTimer) return;
  vpPartialRenderTimer = setTimeout(run, 140);
}

// ══════════════════════════════════════════════════════════════
//  VIEWPORT AUTO-LOAD
// ══════════════════════════════════════════════════════════════
async function loadViewport(opts = {}) {
  const startedAt = Date.now();
  const parentSignal = opts.signal;
  throwIfAborted(parentSignal);
  if (map.getZoom() < 11) {
    setVpStatus('idle');
    return;
  }
  const bounds = map.getBounds();
  const center = bounds.getCenter();
  const desiredMode = opts.queryMode || (map.getZoom() >= 13 ? 'full' : 'lite');
  const newCells = getUncachedCells(bounds, desiredMode).sort((a, b) => {
    const da = Math.pow(a.lat - center.lat, 2) + Math.pow(a.lng - center.lng, 2);
    const db = Math.pow(b.lat - center.lat, 2) + Math.pow(b.lng - center.lng, 2);
    return da - db;
  });
  if (!newCells.length) {
    // No new fetch needed, but viewport may have changed.
    renderAll();
    setVpStatus('done');
    return true;
  }

  const ctrl = createLinkedAbortController(parentSignal);
  const signal = ctrl.signal;
  const loadId = ++activeViewportLoadId;
  if (activeViewportController) {
    try { activeViewportController.abort(); } catch {}
  }
  activeViewportController = ctrl;
  throwIfAborted(signal);

  isVpLoading = true;
  setVpStatus('loading');
  const batchSize = Number.isFinite(opts.batchSize) ? Math.max(1, opts.batchSize | 0) : 10;
  const concurrency = Number.isFinite(opts.concurrency) ? Math.max(1, opts.concurrency | 0) : 2;
  const batch = newCells.slice(0, batchSize);
  showMini(currentLang === 'en' ? `Loading ${batch.length}/${newCells.length} areas...` : `${batch.length}/${newCells.length} alan yükleniyor...`);
  if (!getVisibleMosques().length) showSkeletonList();

  try {
    // Fetch per-grid-cell so moving around always loads local area deterministically.
    let cursor = 0;
    let completed = 0;
    let loadedCells = 0;
    const workers = Array.from({ length: Math.min(concurrency, batch.length) }, async () => {
      while (cursor < batch.length) {
        throwIfAborted(signal);
        const c = batch[cursor++];
        const half = GRID / 2;
        const pad = GRID * 0.05;
        const s = c.lat - half - pad;
        const n = c.lat + half + pad;
        const w = c.lng - half - pad;
        const e = c.lng + half + pad;
        try {
          const queryMode = desiredMode;
          let elements = await geoCacheGet(c.key, queryMode);
          if (!elements) {
            const fetchPolicy = {
              ...(opts.fetchPolicy || { retries:0, timeoutMs:45000, backoffMs:550, minInterval:500, endpointLimit:2 }),
              signal,
              queryMode
            };
            elements = await fetchBbox(s, w, n, e, fetchPolicy);
            geoCacheSet(c.key, elements, queryMode);
          }
          throwIfAborted(signal);
          const added = processElements(elements, { fullGeometry: queryMode === 'full' });
          let removedSnapshot = false;
          if (queryMode === 'full') {
            for (const [key, mosque] of mosqueDB) {
              if (mosque.snapshot && gridCellKeyAt(mosque.lat, mosque.lng) === c.key) {
                mosqueDB.delete(key);
                removedSnapshot = true;
              }
            }
          }
          markCellCached(c.key, queryMode);
          updateCacheUI();
          loadedCells++;
          completed++;
          showMini(currentLang === 'en'
            ? `Loading ${completed}/${batch.length} areas...`
            : `${completed}/${batch.length} alan yükleniyor...`);
          if (added > 0 || removedSnapshot || completed === 1) scheduleViewportPartialRender(loadId);
        } catch (err) {
          if (err?.name === 'AbortError') throw err;
          // Keep cell uncached so it can retry on next viewport load.
          console.warn('cell fetch failed', c.key, err?.message || err);
          completed++;
        }
      }
    });
    await Promise.all(workers);
    throwIfAborted(signal);
    updateCacheUI();
    if (mosqueDB.size) scheduleViewportPartialRender(loadId, true);
    else renderAll();
    gaTrack('live_load_done', {
      loaded_cells: loadedCells,
      queued_cells: newCells.length,
      cache_tiles: tileCache.size,
      visible_count: getVisibleMosques(0.1).length,
      duration_ms: Date.now() - startedAt
    });
    if (loadedCells < batch.length) {
      vpRetryAfter = Date.now() + 30000;
      setVpStatus(getVisibleMosques().length ? 'partial' : 'error');
      return false;
    }
    vpRetryAfter = 0;
    if (newCells.length > batch.length) {
      clearTimeout(vpDebounceTimer);
      vpDebounceTimer = setTimeout(() => loadViewport(opts), 120);
      return false;
    }
    setVpStatus('done');
    return true;
  } catch(err) {
    if (activeViewportLoadId === loadId) setVpStatus(err?.name === 'AbortError' ? 'idle' : 'error');
    if (err?.name !== 'AbortError') {
      toast('Veri yüklenirken hata: '+err.message, 5000);
      console.error(err);
    }
  } finally {
    if (activeViewportController === ctrl) activeViewportController = null;
    if (activeViewportLoadId === loadId) {
      hideMini();
      isVpLoading = false;
    }
  }
}

function showSkeletonList() {
  const el = document.getElementById('mosque-list');
  el.innerHTML = Array(6).fill(0).map((_,i) => `
    <div class="sk-item" style="animation-delay:${i*60}ms">
      <div class="sk-dot"></div>
      <div class="sk-line sk-name" style="width:${55+Math.random()*30|0}%"></div>
      <div class="sk-line sk-diff"></div>
    </div>`).join('');
}

// ══════════════════════════════════════════════════════════════
//  OSM API
// ══════════════════════════════════════════════════════════════
const OVERPASS_ENDPOINTS = [
  'https://overpass-api.de/api/interpreter',
  'https://overpass.private.coffee/api/interpreter'
];

function buildMosqueQuery(s,w,n,e, mode = 'full') {
  const outLine = mode === 'lite'
    ? 'out body center qt 3000;'
    : 'out body geom qt 3000;';
  return `[out:json][timeout:60];
(
  way["amenity"="place_of_worship"]["religion"~"muslim|islam",i](${s},${w},${n},${e});
  node["amenity"="place_of_worship"]["religion"~"muslim|islam",i](${s},${w},${n},${e});
  relation["amenity"="place_of_worship"]["religion"~"muslim|islam",i](${s},${w},${n},${e});
  way["amenity"="place_of_worship"]["denomination"~"sunni|shia|ibadi",i](${s},${w},${n},${e});
  node["amenity"="place_of_worship"]["denomination"~"sunni|shia|ibadi",i](${s},${w},${n},${e});
  relation["amenity"="place_of_worship"]["denomination"~"sunni|shia|ibadi",i](${s},${w},${n},${e});
  way["amenity"="mosque"](${s},${w},${n},${e});
  node["amenity"="mosque"](${s},${w},${n},${e});
  relation["amenity"="mosque"](${s},${w},${n},${e});
  way["building"="mosque"](${s},${w},${n},${e});
  node["building"="mosque"](${s},${w},${n},${e});
  relation["building"="mosque"](${s},${w},${n},${e});
  way["place_of_worship"="mosque"](${s},${w},${n},${e});
  node["place_of_worship"="mosque"](${s},${w},${n},${e});
  relation["place_of_worship"="mosque"](${s},${w},${n},${e});
  way["mosque"](${s},${w},${n},${e});
  node["mosque"](${s},${w},${n},${e});
  relation["mosque"](${s},${w},${n},${e});
);
${outLine}`;
}

async function fetchOverpassQuery(query, policy = {}) {
  throwIfAborted(policy.signal);
  let lastErr = null;
  const endpointLimit = Number.isFinite(policy.endpointLimit) ? Math.max(1, policy.endpointLimit | 0) : OVERPASS_ENDPOINTS.length;
  for (const endpoint of OVERPASS_ENDPOINTS.slice(0, endpointLimit)) {
    try {
      throwIfAborted(policy.signal);
      const r = await limitedFetch(endpoint, {
        method:'POST',
        headers:{'Content-Type':'application/x-www-form-urlencoded'},
        body:'data='+encodeURIComponent(query)
      }, {
        hostKey:'overpass',
        minInterval: Number.isFinite(policy.minInterval) ? policy.minInterval : 500,
        retries: Number.isFinite(policy.retries) ? policy.retries : 2,
        timeoutMs: Number.isFinite(policy.timeoutMs) ? policy.timeoutMs : 46000,
        backoffMs: Number.isFinite(policy.backoffMs) ? policy.backoffMs : 900,
        signal: policy.signal
      });
      if(!r.ok) throw new Error(`HTTP ${r.status} @ ${endpoint}`);
      const d = await r.json();
      if (d.remark || !Array.isArray(d.elements)) {
        throw new Error(d.remark || 'Invalid Overpass response');
      }
      return d.elements;
    } catch (e) {
      throwIfAborted(policy.signal);
      lastErr = e?.name === 'AbortError' ? new Error('Overpass request timed out') : e;
    }
  }
  throw new Error(lastErr?.message || 'Overpass yanıt vermedi');
}

async function fetchBbox(s,w,n,e,policy={}) {
  const mode = policy.queryMode === 'lite' ? 'lite' : 'full';
  return fetchOverpassQuery(buildMosqueQuery(s,w,n,e, mode), policy);
}

function pickBestGeocodeResult(items, name) {
  if (!items?.length) return null;
  const q = trLower(name || '').trim();
  const mosqueMode = isLikelyMosqueQuery(name);
  const ranked = items.map(it => {
    const disp = trLower(it.display_name || '');
    const type = trLower(it.type || '');
    const cls  = trLower(it.class || '');
    let score = Number(it.importance || 0) * 100;
    if (disp.startsWith(q + ',')) score += 80;
    if (disp.includes(',' + q + ',')) score += 35;
    if (disp.includes(q)) score += 18;
    if (['city','town','village','municipality','county','state','province'].includes(type)) score += mosqueMode ? 4 : 22;
    if (cls === 'place' || cls === 'boundary') score += 12;
    if (mosqueMode) {
      if (cls === 'amenity' && (type === 'place_of_worship' || type === 'mosque')) score += 60;
      if (disp.includes('cami') || disp.includes('mosque') || disp.includes('mescid') || disp.includes('mescit') || disp.includes('masjid')) score += 30;
    }
    return { it, score };
  }).sort((a,b) => b.score - a.score);
  return ranked[0]?.it || items[0];
}

async function geocode(name, opts = {}) {
  const signal = opts.signal;
  throwIfAborted(signal);
  const url = `https://nominatim.openstreetmap.org/search?q=${encodeURIComponent(name)}&format=json&limit=8&addressdetails=1`;
  const headerVariants = [
    {'Accept-Language':'tr,en','User-Agent':'QiblaChecker/1.0'},
    {'Accept-Language':'en','User-Agent':'QiblaChecker/1.0'},
    {'User-Agent':'QiblaChecker/1.0'}
  ];

  let lastErr = null;
  for (const headers of headerVariants) {
    try {
      throwIfAborted(signal);
      const d = await nominatimFetchJson(url, headers, { signal });
      const best = pickBestGeocodeResult(d, name);
      if (!best) continue;
      return {
        lat:+best.lat,
        lng:+best.lon,
        bbox: Array.isArray(best.boundingbox) ? best.boundingbox.map(Number) : null,
        osmClass: best.class || '',
        osmType: best.type || '',
        displayName: best.display_name || ''
      };
    } catch (e) {
      if (e?.name === 'AbortError') throw e;
      lastErr = e;
    }
  }
  throw new Error('Şehir bulunamadı: ' + name + (lastErr ? ` (${lastErr.message})` : ''));
}

async function fetchCityFallback(lat, lng, opts = {}) {
  const signal = opts.signal;
  throwIfAborted(signal);
  // Kademeli arama: küçük şehir merkezinden başlayıp daha geniş kutuya çıkar.
  const radii = [0.06, 0.12, 0.22, 0.35]; // ~6km, 13km, 24km, 39km (enleme göre değişir)
  const unique = new Map();

  for (const r of radii) {
    throwIfAborted(signal);
    const elements = await fetchBbox(lat-r, lng-r, lat+r, lng+r, { signal });
    for (const el of elements) {
      unique.set(`${el.type}:${el.id}`, el);
    }
    if (unique.size >= 40) break;
  }
  return [...unique.values()];
}

function parseDirectMosqueQuery(q) {
  const t = (q || '').trim();
  const osm = t.match(/^(node|way|relation)\s*[:#]?\s*(\d+)$/i);
  if (osm) return { type:'osm', osmType:osm[1].toLowerCase(), id:osm[2] };
  const qid = t.match(/^Q\d+$/i);
  if (qid) return { type:'wikidata', qid:qid[0].toUpperCase() };
  return null;
}

async function fetchByOsmId(osmType, id, opts = {}) {
  const q = `[out:json][timeout:35];${osmType}(${id});out body geom tags center;`;
  return fetchOverpassQuery(q, { signal: opts.signal });
}

const detailHydrationInFlight = new Set();
async function hydrateMosqueDetailOnDemand(m) {
  if (!m || !m.id || !m.osmType) return;
  if (m.polyCoords && m.polyCoords.length >= 4) return;
  const key = `${m.osmType}:${m.id}`;
  if (detailHydrationInFlight.has(key)) return;
  detailHydrationInFlight.add(key);
  try {
    const items = await fetchByOsmId(m.osmType, m.id);
    if (!Array.isArray(items) || !items.length) return;
    const key = getMosqueKey(m);
    const before = mosqueDB.get(key);
    processElements(items);
    const after = mosqueDB.get(key);
    if (!after || !before) return;
    const gotGeometry = !!(after.polyCoords && after.polyCoords.length >= 4);
    if (!gotGeometry) return;
    renderAll();
    if (window._lastClickedMosque && String(window._lastClickedMosque.id) === String(after.id)) {
      window._lastClickedMosque = after;
      populateDetailPanel(after);
    }
  } catch {}
  finally {
    detailHydrationInFlight.delete(key);
  }
}

async function fetchByWikidataQid(qid, opts = {}) {
  const q = `[out:json][timeout:40];
(
  node["wikidata"="${qid}"];
  way["wikidata"="${qid}"];
  relation["wikidata"="${qid}"];
);out body geom tags center;`;
  return fetchOverpassQuery(q, { signal: opts.signal });
}

function buildWikidataSearchQueries(query = '') {
  const q = String(query || '').trim();
  if (!q) return [];
  const base = q.replace(/\b(cami|camii|mescit|mescid|mosque|masjid)\b/gi, '').trim();
  return [...new Set([
    q,
    `${q} mosque`,
    `${q} camii`,
    base ? `${base} camii` : '',
    base ? `${base} mosque` : '',
    base
  ].filter(Boolean))].slice(0, 6);
}

function isLikelyMosqueWikidataHit(hit = {}) {
  const label = trLower(hit?.label || '');
  const desc = trLower(hit?.description || '');
  const t = `${label} ${desc}`;
  return /(mosque|cami|camii|mescit|mescid|masjid|džamija|dzamija|islam|muslim)/.test(t);
}

async function fetchWikidataQidsByQuery(query = '', max = 3) {
  const out = [];
  const seen = new Set();
  const queries = buildWikidataSearchQueries(query);
  for (const q of queries) {
    for (const lang of ['tr', 'en']) {
      try {
        const api = `https://www.wikidata.org/w/api.php?action=wbsearchentities&search=${encodeURIComponent(q)}&language=${lang}&uselang=${lang}&type=item&limit=10&format=json&origin=*`;
        const r = await fetch(api);
        if (!r.ok) continue;
        const d = await r.json();
        const hits = Array.isArray(d?.search) ? d.search : [];
        for (const hit of hits) {
          if (!isLikelyMosqueWikidataHit(hit)) continue;
          const qid = String(hit?.id || '').toUpperCase();
          if (!/^Q\d+$/.test(qid) || seen.has(qid)) continue;
          seen.add(qid);
          out.push(qid);
          if (out.length >= max) return out;
        }
      } catch {}
    }
  }
  return out;
}

// ══════════════════════════════════════════════════════════════
//  DATA PROCESSING
// ══════════════════════════════════════════════════════════════
function processElements(elements, { snapshot = false, fullGeometry = false } = {}) {
  let added = 0;
  for (const el of elements) {

    let lat0,lng0,polyCoords=null;
    if (el.type==='node') { lat0=el.lat; lng0=el.lon; }
    else if (el.type==='way'&&el.geometry) {
      const pts=el.geometry;
      lat0=pts.reduce((s,p)=>s+p.lat,0)/pts.length;
      lng0=pts.reduce((s,p)=>s+p.lon,0)/pts.length;
      polyCoords=pts.map(p=>[p.lat,p.lon]);
    } else if (el.type==='way' && el.center) {
      lat0 = el.center.lat; lng0 = el.center.lon;
    } else if (el.type==='relation' && el.geometry && el.geometry.length) {
      const pts=el.geometry;
      lat0=pts.reduce((s,p)=>s+p.lat,0)/pts.length;
      lng0=pts.reduce((s,p)=>s+p.lon,0)/pts.length;
      polyCoords=pts.map(p=>[p.lat,p.lon]);
    } else if (el.type==='relation' && el.center) {
      lat0 = el.center.lat; lng0 = el.center.lon;
    } else continue;

    if (!Number.isFinite(lat0) || !Number.isFinite(lng0)) continue;
    if (snapshot && hasCachedCell(gridCellKeyAt(lat0, lng0), 'full')) continue;
    const dbKey = `${el.type}:${el.id}`;
    const existing = mosqueDB.get(dbKey);
    if (snapshot && existing) continue;

    const qibla = qiblaAngle(lat0,lng0);
    let axis=null, method='none';

    const dt = el.tags?.direction||el.tags?.['building:direction']||el.tags?.['roof:direction'];
    if(dt&&!isNaN(+dt)) { axis=+dt%180; method='osm-tag'; }
    else if(polyCoords&&polyCoords.length>=4) {
      const res = buildingQiblaEdge(polyCoords,qibla);
      if(res){ axis=res.angle; method='edge-analysis'; }
    }

    const remoteMeta = msRemoteMetaByRef.get(`${el.type}:${el.id}`);
    const fallbackName = pickNameFromTags(el.tags) || buildTagsAddressFallbackName(el.tags || {}, el.id, remoteMeta || {});
    const rec = {
      id:el.id,
      osmType: el.type,
      snapshot,
      name:fallbackName,
      nameAr: el.tags?.['name:ar']||null,
      nameTr: el.tags?.['name:tr']||null,
      lat:lat0,lng:lng0,qibla,
      baseAxis: axis,
      baseMethod: method,
      axis:null,diff:null,status:'unknown',polyCoords,method,
      startDate: el.tags?.start_date||el.tags?.['building:start_date']||null,
      tags: el.tags||{},
      geomComplexity: computeGeometryComplexity(polyCoords)
    };
    if (remoteMeta) {
      rec.searchMeta = { ...remoteMeta };
    }
    buildSearchIndexForMosque(rec);
    applyAxisFusion(rec);
    if (existing) {
      if (remoteMeta && !existing.searchMeta) existing.searchMeta = { ...remoteMeta };
      const recScore =
        (rec.axis != null ? 120 : 0) +
        (Array.isArray(rec.polyCoords) && rec.polyCoords.length >= 4 ? 30 : 0) +
        (rec.osmType === 'way' || rec.osmType === 'relation' ? 12 : 0) +
        (rec.baseMethod === 'edge-analysis' ? 8 : 0);
      const existingScore =
        (existing.axis != null ? 120 : 0) +
        (Array.isArray(existing.polyCoords) && existing.polyCoords.length >= 4 ? 30 : 0) +
        (existing.osmType === 'way' || existing.osmType === 'relation' ? 12 : 0) +
        (existing.baseMethod === 'edge-analysis' ? 8 : 0);
      if (!(existing.snapshot && fullGeometry) && recScore <= existingScore) continue;
      if (existing.snapshot) added++;
    } else {
      added++;
    }
    mosqueDB.set(dbKey, rec);
    if (!snapshot && (isPlaceholderMosqueName(rec.name) || isGenericMosqueName(rec.name))) enqueueMosqueNameEnrichment(rec);
  }
  return added;
}

function findBestMosqueByName(query) {
  const q = (query || '').trim();
  if (!q || !mosqueDB.size) return null;
  const qLow  = trLower(q);
  const qNorm = normalize(qLow);
  const words = qLow.split(/\s+/).filter(Boolean);
  let best = null;
  let bestScore = -1;
  for (const m of mosqueDB.values()) {
    const s = msMosqueScore(m, qLow, qNorm, words);
    if (s > bestScore) { bestScore = s; best = m; }
  }
  return bestScore >= 30 ? best : null;
}

// ══════════════════════════════════════════════════════════════
//  RENDER (only visible mosques for performance)
// ══════════════════════════════════════════════════════════════
function renderAll() {
  // Remove old visual layers
  renderLayers.forEach(l=>{ try{map.removeLayer(l);}catch{} });
  renderLayers=[];
  if (markerClusterLayer) {
    try { map.removeLayer(markerClusterLayer); } catch {}
    markerClusterLayer = null;
  }

  const visible = getVisibleMosques(0.1);
  updateCacheUI(visible);
  const denseMode = visible.length > 700;
  const canCluster = typeof L !== 'undefined' && typeof L.markerClusterGroup === 'function';
  const useCluster = canCluster && visible.length > 140 && map.getZoom() <= 15;
  const simplifiedMode = denseMode || useCluster;
  if (useCluster) {
    markerClusterLayer = L.markerClusterGroup({
      spiderfyOnMaxZoom:true,
      showCoverageOnHover:false,
      removeOutsideVisibleBounds:true,
      disableClusteringAtZoom:16,
      chunkedLoading:true,
      maxClusterRadius:52
    });
  }
  if (denseMode && !denseModeNotified) {
    toast('Performans modu: yoğun bölgede sade çizim kullanılıyor', 3200);
    denseModeNotified = true;
  } else if (!denseMode) {
    denseModeNotified = false;
  }

  for (const m of visible) {
    const col = m.status==='correct'?'#4ade80':m.status==='wrong'?'#f87171':'#fbbf24';
    const dispAxis = getDisplayAxis(m);

    if(!simplifiedMode && m.polyCoords){
      const poly=L.polygon(m.polyCoords,{color:col,weight:1.5,fillColor:col,fillOpacity:.07,opacity:.45}).addTo(map);
      poly.on('click',()=>handleMosqueClick(m));
      renderLayers.push(poly);
    }

    // Kıble direction line (dashed gold)
    if (!denseMode) {
      const qEnd=destination(m.lat,m.lng,m.qibla,200);
      renderLayers.push(L.polyline([[m.lat,m.lng],[qEnd.lat,qEnd.lng]],{color:'#c9a84c',weight:1.5,opacity:.7,dashArray:'6 5'}).addTo(map));
    }

    // Building axis arrow
    if(!simplifiedMode && dispAxis!==null){
      const fd=closestDirection(dispAxis,m.qibla);
      const e1=destination(m.lat,m.lng,fd,90);
      const e2=destination(m.lat,m.lng,(fd+180)%360,90);
      const axl=L.polyline([[e2.lat,e2.lng],[e1.lat,e1.lng]],{color:col,weight:2.5,opacity:.9}).addTo(map);
      axl.on('click',()=>handleMosqueClick(m)); renderLayers.push(axl);
      const tip=destination(m.lat,m.lng,fd,95);
      const aL=destination(tip.lat,tip.lng,(fd+145)%360,17);
      const aR=destination(tip.lat,tip.lng,(fd+215)%360,17);
      renderLayers.push(L.polygon([[tip.lat,tip.lng],[aL.lat,aL.lng],[aR.lat,aR.lng]],{color:col,fillColor:col,weight:0,fillOpacity:.9}).addTo(map));
    }

    const mk=L.circleMarker([m.lat,m.lng],{radius:5,fillColor:col,color:'#164773',weight:1.5,fillOpacity:.95});
    mk.mosque = m;
    mk.on('click',()=>handleMosqueClick(m));
    if (useCluster && markerClusterLayer) markerClusterLayer.addLayer(mk);
    else mk.addTo(map);
    renderLayers.push(mk);
  }
  if (useCluster && markerClusterLayer) {
    markerClusterLayer.addTo(map);
    renderLayers.push(markerClusterLayer);
  }

  updateStats();
  // Respect active mosque filter when updating list
  if (mosqueFilter) {
    applyMosqueFilter(mosqueFilter);
  } else {
    updateList(visible);
  }
  // Refresh overlays if active
  if(heatVisible) refreshHeatmap();
  if(scoreCardVisible) updateScoreCard();
  // Refresh history mode colors & modal if active
  if(typeof historyModeActive !== 'undefined' && historyModeActive) {
    enrichWithPeriod();
    applyPeriodColors();
    renderHistoryModal();
  }
}

// ══════════════════════════════════════════════════════════════
//  KIBLE GREAT-CIRCLE ANIMATION
// ══════════════════════════════════════════════════════════════
// Animation state — single source of truth for cancellation
let _animHandle = null;   // rAF handle
let _animTimer  = null;   // setTimeout handle (phase transition)

function cancelAnimation() {
  if (_animHandle) { cancelAnimationFrame(_animHandle); _animHandle = null; }
  if (_animTimer)  { clearTimeout(_animTimer);          _animTimer  = null; }
}

function animateQibla(m) {
  const isEn = currentLang === 'en';
  // ── Cancel any running animation immediately
  cancelAnimation();
  animLayers.forEach(l=>{ try{map.removeLayer(l);}catch{} });
  animLayers = [];

  const dist   = Math.round(greatCircleKm(m.lat, m.lng, KAABA.lat, KAABA.lng));
  const hasAxis = m.axis !== null;

  // ── Info panel
  document.getElementById('qp-name').textContent       = m.name;
  document.getElementById('qp-angle').textContent      = m.qibla.toFixed(2) + (isEn ? '°  (true qibla)' : '°  (gerçek kıble)');
  document.getElementById('qp-diff').textContent       = m.diff!==null ? (isEn ? `${m.diff.toFixed(1)}° deviation` : `${m.diff.toFixed(1)}° sapma`) : '—';
  document.getElementById('qp-dist').textContent       = isEn ? `${dist} km away` : `${dist} km uzakta`;
  document.getElementById('qp-anim-status').textContent = isEn ? '● Drawing...' : '● Çiziliyor...';
  document.getElementById('qibla-panel').classList.add('show');

  // ── Pre-compute points
  const qiblaPts  = greatCirclePoints(m.lat, m.lng, KAABA.lat, KAABA.lng, 120);
  let   buildPts  = [];
  if (hasAxis) {
    const faceDir  = closestDirection(m.axis, m.qibla);
    // greatCircleKm ismine karşın metre döndürür (R=6371000)
    const kabeDistM = greatCircleM(m.lat, m.lng, KAABA.lat, KAABA.lng);
    // faceDir yönünde aynı mesafede hedef nokta → büyük daire çiz
    const buildTarget = destination(m.lat, m.lng, faceDir, kabeDistM);
    buildPts = greatCirclePoints(m.lat, m.lng, buildTarget.lat, buildTarget.lng, 120);
  }

  // ── Create Leaflet layers upfront
  const qibleLine = L.polyline([], { color:'#c9a84c', weight:2.5, opacity:.9, dashArray:'8 5' }).addTo(map);
  animLayers.push(qibleLine);

  let buildLine = null;
  if (hasAxis) {
    buildLine = L.polyline([], { color:'#7c6ad8', weight:3, opacity:.95 }).addTo(map);
    animLayers.push(buildLine);
  }

  const center = L.circleMarker([m.lat,m.lng],{
    radius:9, fillColor:'#ffffff', color:'#c9a84c', weight:2, fillOpacity:.9
  }).addTo(map);
  animLayers.push(center);

  // ── rAF-based sequential animator
  // animatePoints(pts, layer, speed, onDone)
  // speed = points per second
  function animatePoints(pts, layer, speed, onDone) {
    let idx      = 0;
    let lastTime = null;
    let accum    = 0;

    function frame(ts) {
      if (lastTime === null) lastTime = ts;
      const dt = ts - lastTime;
      lastTime = ts;
      accum += dt * speed / 1000; // how many points to advance

      const steps = Math.floor(accum);
      accum -= steps;

      for (let s = 0; s < steps && idx < pts.length; s++, idx++) {
        layer.addLatLng(pts[idx]);
      }

      if (idx < pts.length) {
        _animHandle = requestAnimationFrame(frame);
      } else {
        _animHandle = null;
        onDone();
      }
    }
    _animHandle = requestAnimationFrame(frame);
  }

  // ── Phase 1: draw building axis (purple)
  function phase1() {
    if (!hasAxis) { phase2(); return; }

    animatePoints(buildPts, buildLine, 180, () => {
      // Arrowhead at tip
      const last = buildPts[buildPts.length-1];
      const prev = buildPts[Math.max(0, buildPts.length-4)];
      const bear = bearing(prev[0],prev[1],last[0],last[1]);
      const aL   = destination(last[0],last[1],(bear+150)%360, 60);
      const aR   = destination(last[0],last[1],(bear+210)%360, 60);
      animLayers.push(
        L.polygon([[last[0],last[1]],[aL.lat,aL.lng],[aR.lat,aR.lng]],
          {color:'#7c6ad8',fillColor:'#7c6ad8',weight:0,fillOpacity:.95}).addTo(map)
      );
      document.getElementById('qp-anim-status').textContent = isEn ? ' True axis — now qibla...' : ' Gerçek yön — şimdi kıble...';
      _animTimer = setTimeout(phase2, 250);
    });
  }

  // ── Phase 2: draw great circle to Kaaba (gold)
  function phase2() {
    // Variable speed: fast at start, slower as it approaches
    animatePoints(qiblaPts, qibleLine, 160, () => {
      // Arrowhead at Kaaba
      const last = qiblaPts[qiblaPts.length-1];
      const prev = qiblaPts[Math.max(0, qiblaPts.length-4)];
      const bear = bearing(prev[0],prev[1],last[0],last[1]);
      const aL   = destination(last[0],last[1],(bear+150)%360, 25000);
      const aR   = destination(last[0],last[1],(bear+210)%360, 25000);
      animLayers.push(
        L.polygon([[last[0],last[1]],[aL.lat,aL.lng],[aR.lat,aR.lng]],
          {color:'#c9a84c',fillColor:'#c9a84c',weight:0,fillOpacity:.95}).addTo(map)
      );
      const diffStr = m.diff!==null ? (isEn ? `${m.diff.toFixed(1)}° deviation` : `${m.diff.toFixed(1)}° sapma`) : (isEn ? 'no data' : 'veri yok');
      document.getElementById('qp-anim-status').textContent = isEn ? ` Completed — ${diffStr}` : ` Tamamlandı — ${diffStr}`;
      if (hasAxis) drawDiffArc(m);
    });
  }

  phase1();
}

function clearFocusPulse() {
  if (focusPulseRaf) {
    try { cancelAnimationFrame(focusPulseRaf); } catch {}
    focusPulseRaf = 0;
  }
  if (focusPulseLayer && map) {
    try { map.removeLayer(focusPulseLayer); } catch {}
  }
  focusPulseLayer = null;
}

function pulseMosqueFocus(m, opts = {}) {
  if (!map || !m || !Number.isFinite(m.lat) || !Number.isFinite(m.lng)) return;
  clearFocusPulse();
  const baseCol = m.status==='correct' ? '#4ade80' : m.status==='wrong' ? '#f87171' : '#fbbf24';
  const waveMs = Number.isFinite(opts.waveMs) ? Math.max(500, opts.waveMs) : 1200;
  const totalMs = Number.isFinite(opts.totalMs) ? Math.max(waveMs, opts.totalMs) : 1800;
  const start = performance.now();
  focusPulseLayer = L.circleMarker([m.lat, m.lng], {
    radius: 8,
    color: baseCol,
    weight: 2,
    opacity: 0.9,
    fillColor: baseCol,
    fillOpacity: 0.08
  }).addTo(map);

  const tick = (now) => {
    if (!focusPulseLayer) return;
    const elapsed = now - start;
    const local = elapsed % waveMs;
    const t = local / waveMs;
    const ease = 1 - Math.pow(1 - t, 3);
    const radius = 8 + ease * 28;
    const opacity = Math.max(0, 0.9 - ease * 0.9);
    try {
      focusPulseLayer.setRadius(radius);
      focusPulseLayer.setStyle({
        opacity,
        fillOpacity: Math.max(0, 0.22 - ease * 0.22)
      });
    } catch {}

    if (elapsed >= totalMs) {
      clearFocusPulse();
      return;
    }
    focusPulseRaf = requestAnimationFrame(tick);
  };
  focusPulseRaf = requestAnimationFrame(tick);
}

// Düz çizgi boyunca ara noktalar (bina yönü için)
function linearPoints(lat1,lng1,lat2,lng2,n=60){
  const pts=[];
  for(let i=0;i<=n;i++){
    const t=i/n;
    pts.push([lat1+(lat2-lat1)*t, lng1+(lng2-lng1)*t]);
  }
  return pts;
}

// Açı farkını görsel yay olarak çiz
function drawDiffArc(m){
  if(m.diff===null||m.axis===null) return;
  const faceDir = closestDirection(m.axis, m.qibla);
  const r = 300; // metre
  const steps = 24;
  // Arc from faceDir to qibla (shortest path)
  let start = faceDir, end = m.qibla;
  // Go the short way
  let delta = ((end - start) + 360) % 360;
  if (delta > 180) delta -= 360;
  const arcPts = [];
  for(let i=0;i<=steps;i++){
    const ang = start + (delta * i/steps);
    const p = destination(m.lat, m.lng, ang, r);
    arcPts.push([p.lat, p.lng]);
  }
  const col = m.diff <= tol ? 'rgba(74,222,128,0.6)' : 'rgba(248,113,113,0.6)';
  animLayers.push(L.polyline(arcPts,{color:col,weight:3,opacity:.8}).addTo(map));
  // Açı etiketi ortasında
  const midAng = start + delta/2;
  const midPt = destination(m.lat, m.lng, midAng, r*1.35);
  animLayers.push(L.marker([midPt.lat,midPt.lng],{
    icon: L.divIcon({
      className:'',
      html:`<div style="background:rgba(22,71,115,.85);border:1px solid ${m.diff<=tol?'#4ade80':'#f87171'};color:${m.diff<=tol?'#4ade80':'#f87171'};font-family:monospace;font-size:11px;font-weight:700;padding:2px 7px;border-radius:4px;white-space:nowrap">${m.diff.toFixed(1)}°</div>`,
      iconAnchor:[20,10]
    })
  }).addTo(map));
  animLayers.push(...animLayers.slice(-1));
}

function hideQiblaPanel() {
  document.getElementById('qibla-panel').classList.remove('show');
  cancelAnimation();
  animLayers.forEach(l=>{ try{map.removeLayer(l);}catch{} });
  animLayers=[];
}

// ══════════════════════════════════════════════════════════════
//  MATH
// ══════════════════════════════════════════════════════════════
const toRad=d=>d*Math.PI/180, toDeg=r=>r*180/Math.PI;
const escHtml = s => String(s ?? '')
  .replace(/&/g,'&amp;')
  .replace(/</g,'&lt;')
  .replace(/>/g,'&gt;')
  .replace(/"/g,'&quot;')
  .replace(/'/g,'&#39;');

function isLikelyMosqueQuery(q) {
  const t = trLower(q || '');
  const n = normalize(t);
  if (/\b(cami|camii|mescid|mescit|mosque|masjid)\b/.test(t)) return true;
  // Landmark-only queries (e.g. "suleymaniye") should still trigger mosque search mode.
  if (/(suleymaniye|sultanahmet|ayasofya|fatih|eyup|eyup_sultan|camlica|selimiye|kocatepe|ulu\s*cami)/.test(n)) return true;
  try {
    if (typeof findAliasGroupsForQuery === 'function' && findAliasGroupsForQuery(n).length) return true;
  } catch {}
  return false;
}

function pickNameFromTags(tags = {}) {
  const nameKeys = [
    'name:tr','name:bs','name:hr','name:sr','name:sr-Latn','name:sr-Cyrl',
    'name','official_name','short_name','name:en','name:ar',
    'loc_name','alt_name','old_name','int_name'
  ];
  for (const k of nameKeys) {
    const v = tags[k];
    if (typeof v === 'string' && v.trim()) return v.trim();
  }
  if (typeof tags.wikipedia === 'string' && tags.wikipedia.includes(':')) {
    const title = tags.wikipedia.split(':').slice(1).join(':').replace(/_/g, ' ').trim();
    if (title) return title;
  }
  const area = tags['addr:suburb'] || tags['addr:neighbourhood'] || tags['addr:quarter'] || tags['addr:village'] || tags['addr:hamlet'];
  if (typeof area === 'string' && area.trim()) return `${area.trim()} Camii`;
  return null;
}

function pickBestNamedetailName(namedetails = {}) {
  const order = ['name:bs','name:hr','name:sr','name:sr-Latn','name:tr','name:en','name'];
  for (const k of order) {
    const v = namedetails[k];
    if (typeof v === 'string' && v.trim()) return v.trim();
  }
  for (const [k,v] of Object.entries(namedetails || {})) {
    if (/^name(:|$)/i.test(k) && typeof v === 'string' && v.trim()) return v.trim();
  }
  return null;
}

function buildAddressBasedMosqueName(addr = {}) {
  const place = addr.suburb || addr.neighbourhood || addr.quarter || addr.village || addr.hamlet || addr.city_district || addr.town || addr.city;
  if (!place || typeof place !== 'string') return null;
  const base = place.trim();
  if (!base) return null;
  const country = trLower(addr.country || '');
  if (/(bosnia|bosna|hersek|hercegovina)/.test(country)) return `${base} Dzamija`;
  return `${base} Camii`;
}

function buildTagsAddressFallbackName(tags = {}, osmId = '', ctx = {}) {
  const addr = {
    suburb: tags['addr:suburb'],
    neighbourhood: tags['addr:neighbourhood'],
    quarter: tags['addr:quarter'],
    village: tags['addr:village'],
    hamlet: tags['addr:hamlet'],
    city_district: tags['addr:city_district'] || tags['addr:district'],
    town: tags['addr:town'],
    city: tags['addr:city'],
    country: tags['addr:country']
  };
  const byAddr = buildAddressBasedMosqueName(addr);
  if (byAddr) return byAddr;
  const area = tags['addr:place'] || tags['addr:street'] || tags['addr:county'] || tags['addr:state'];
  if (typeof area === 'string' && area.trim()) return `${area.trim()} Camii`;
  const cityLike = String(
    addr.city || addr.town || addr.city_district || ctx.city || ctx.province || currentCity || ''
  ).trim();
  if (cityLike) return `${cityLike} İsimsiz Camii`;
  return `İsimsiz Cami #${osmId}`;
}

async function fetchWikidataLabel(qid) {
  if (!/^Q\d+$/i.test(String(qid || '').trim())) return null;
  const key = String(qid).toUpperCase();
  if (wikidataLabelCache.has(key)) return wikidataLabelCache.get(key);
  try {
    const api = `https://www.wikidata.org/w/api.php?action=wbgetentities&ids=${encodeURIComponent(key)}&props=labels&languages=tr|en&format=json&origin=*`;
    const r = await fetch(api);
    const d = await r.json();
    const ent = d?.entities?.[key];
    const label = ent?.labels?.tr?.value || ent?.labels?.en?.value || null;
    wikidataLabelCache.set(key, label);
    return label;
  } catch {
    wikidataLabelCache.set(key, null);
    return null;
  }
}

function isPlaceholderMosqueName(name) {
  const t = trLower(name || '').trim();
  return !t || t === 'isimsiz cami' || t.startsWith('isimsiz cami (#') || t.startsWith('isimsiz cami #') || t.startsWith('osm cami #');
}

function isGenericMosqueName(name) {
  const t = trLower(String(name || '').trim());
  return /^(cami|camii|mosque|masjid|mescit|mescid|cuma camii|dzamija|džamija)$/.test(t);
}

function loadNameEnrichCache() {
  try {
    const raw = safeStorageGet(NAME_ENRICH_KEY, null);
    if (!raw) return;
    const parsed = JSON.parse(raw);
    if (!parsed || typeof parsed !== 'object') return;
    Object.entries(parsed).forEach(([k,v]) => {
      if (v && typeof v.name === 'string') nameEnrichCache.set(k, v);
    });
  } catch {}
}

function saveNameEnrichCache() {
  try {
    const obj = {};
    nameEnrichCache.forEach((v,k) => { obj[k] = v; });
    safeStorageSet(NAME_ENRICH_KEY, JSON.stringify(obj));
  } catch {}
}

function loadMosqueIdentityCache() {
  try {
    const raw = safeStorageGet(MOSQUE_IDENTITY_KEY, null);
    if (!raw) return;
    const parsed = JSON.parse(raw);
    if (!parsed || typeof parsed !== 'object') return;
    const now = Date.now();
    Object.entries(parsed).forEach(([k, v]) => {
      if (!v || typeof v !== 'object') return;
      const ts = Number(v.ts || 0);
      if (!Number.isFinite(ts) || (now - ts) > MOSQUE_IDENTITY_TTL_MS) return;
      const data = v.data;
      if (!data || typeof data !== 'object') return;
      mosqueIdentityCache.set(k, { ...data, _cachedAt: ts });
    });
  } catch {}
}

function saveMosqueIdentityCache() {
  try {
    const obj = {};
    mosqueIdentityCache.forEach((v, k) => {
      if (!v || typeof v !== 'object') return;
      const { _cachedAt, ...data } = v;
      obj[k] = {
        ts: Number.isFinite(_cachedAt) ? _cachedAt : Date.now(),
        data
      };
    });
    safeStorageSet(MOSQUE_IDENTITY_KEY, JSON.stringify(trimObjectByCount(obj, 650)));
  } catch {}
}

function loadPopularityCache() {
  try {
    const raw = safeStorageGet(POPULARITY_KEY, null);
    if (!raw) return;
    const parsed = JSON.parse(raw);
    if (!parsed || typeof parsed !== 'object') return;
    Object.entries(parsed).forEach(([k,v]) => {
      if (!v || typeof v !== 'object') return;
      if (!Number.isFinite(v.views) || !Number.isFinite(v.ts)) return;
      popularityCache.set(k, { views: Math.max(0, Math.round(v.views)), ts: v.ts });
    });
  } catch {}
}

function savePopularityCache() {
  try {
    const obj = {};
    popularityCache.forEach((v,k) => { obj[k] = v; });
    safeStorageSet(POPULARITY_KEY, JSON.stringify(obj));
  } catch {}
}

function loadVisitTrafficCache() {
  try {
    const raw = safeStorageGet(VISIT_TRAFFIC_KEY, null);
    if (!raw) return;
    const parsed = JSON.parse(raw);
    if (!parsed || typeof parsed !== 'object') return;
    Object.entries(parsed).forEach(([k,v]) => {
      if (!v || typeof v !== 'object') return;
      if (!Number.isFinite(v.count) || !Number.isFinite(v.ts)) return;
      visitTrafficCache.set(k, { count: Math.max(0, Math.round(v.count)), ts: v.ts });
    });
  } catch {}
}

function saveVisitTrafficCache() {
  try {
    const obj = {};
    visitTrafficCache.forEach((v,k) => { obj[k] = v; });
    safeStorageSet(VISIT_TRAFFIC_KEY, JSON.stringify(obj));
  } catch {}
}

function getVisitTrafficCacheKey(m) {
  if (!m) return '';
  const raw = getMosqueKey(m);
  return raw ? `mosque:${raw}` : '';
}

function getVisitTrafficCount(m) {
  const key = getVisitTrafficCacheKey(m);
  if (!key) return 0;
  const rec = visitTrafficCache.get(key);
  return rec && Number.isFinite(rec.count) ? rec.count : 0;
}

function getVisitTrafficRecord(m) {
  const key = getVisitTrafficCacheKey(m);
  if (!key) return null;
  const rec = visitTrafficCache.get(key);
  if (!rec || !Number.isFinite(rec.count)) return null;
  return { count: Math.max(0, rec.count), ts: Number.isFinite(rec.ts) ? rec.ts : 0 };
}

function bumpVisitTrafficCount(m) {
  const key = getVisitTrafficCacheKey(m);
  if (!key) return;
  const prev = visitTrafficCache.get(key);
  const nextCount = Math.max(1, (prev?.count || 0) + 1);
  visitTrafficCache.set(key, { count: nextCount, ts: Date.now() });
  saveVisitTrafficCache();
}

function loadCitySearchHistory() {
  try {
    const raw = safeStorageGet(CITY_SEARCH_HISTORY_KEY, '[]');
    const arr = JSON.parse(raw);
    if (!Array.isArray(arr)) return;
    citySearchHistory = arr
      .filter(x => x && typeof x === 'object' && (x.query || x.title))
      .map(x => ({
        query: String(x.query || '').trim(),
        title: String(x.title || x.query || '').trim(),
        subtitle: String(x.subtitle || '').trim(),
        kind: x.kind === 'mosque' ? 'mosque' : 'place',
        lat: Number(x.lat),
        lng: Number(x.lng),
        ts: Number.isFinite(x.ts) ? x.ts : 0,
        count: Number.isFinite(x.count) ? Math.max(1, Math.round(x.count)) : 1,
        osmType: normalizeOsmType(x.osmType),
        osmId: String(x.osmId || '').replace(/\D/g,''),
        bbox: Array.isArray(x.bbox) && x.bbox.length === 4 ? x.bbox.map(Number) : null
      }))
      .sort((a,b) => (b.ts - a.ts) || (b.count - a.count))
      .slice(0, 40);
  } catch {
    citySearchHistory = [];
  }
}

function saveCitySearchHistory() {
  try {
    safeStorageSet(CITY_SEARCH_HISTORY_KEY, JSON.stringify(citySearchHistory.slice(0, 40)));
  } catch {}
}

function removeCitySearchHistoryEntry(key) {
  if (!key) return;
  citySearchHistory = citySearchHistory.filter(x => citySearchHistoryKey(x) !== key);
  saveCitySearchHistory();
}

function clearCitySearchHistory() {
  citySearchHistory = [];
  saveCitySearchHistory();
}

function citySearchHistoryKey(rec = {}) {
  if (rec.osmType && rec.osmId) return `${rec.kind || 'place'}:${rec.osmType}:${rec.osmId}`;
  const seed = normalize(trLower(rec.title || rec.query || ''));
  return `${rec.kind || 'place'}:${seed}`;
}

function bumpCitySearchHistory(rec = {}) {
  const query = String(rec.query || rec.title || '').trim();
  if (!query) return;
  const item = {
    query,
    title: String(rec.title || query).trim(),
    subtitle: String(rec.subtitle || '').trim(),
    kind: rec.kind === 'mosque' ? 'mosque' : 'place',
    lat: Number(rec.lat),
    lng: Number(rec.lng),
    ts: Date.now(),
    count: 1,
    osmType: normalizeOsmType(rec.osmType),
    osmId: String(rec.osmId || '').replace(/\D/g,''),
    bbox: Array.isArray(rec.bbox) && rec.bbox.length === 4 ? rec.bbox.map(Number) : null
  };
  const key = citySearchHistoryKey(item);
  const idx = citySearchHistory.findIndex(x => citySearchHistoryKey(x) === key);
  if (idx >= 0) {
    const prev = citySearchHistory[idx];
    item.count = Math.max(1, (prev.count || 0) + 1);
    if (!item.subtitle) item.subtitle = prev.subtitle || '';
    if (!Number.isFinite(item.lat)) item.lat = prev.lat;
    if (!Number.isFinite(item.lng)) item.lng = prev.lng;
    if (!item.osmType) item.osmType = prev.osmType || '';
    if (!item.osmId) item.osmId = prev.osmId || '';
    if (!item.bbox) item.bbox = prev.bbox || null;
    citySearchHistory.splice(idx, 1);
  }
  citySearchHistory.unshift(item);
  citySearchHistory = citySearchHistory.slice(0, 40);
  saveCitySearchHistory();
}

function enrichCacheKey(m) {
  return `${m.osmType || 'way'}:${m.id}`;
}

async function fetchOverpassNearbyNameCandidates(m, radiusM = 120) {
  const q = `[out:json][timeout:30];
(
  node(around:${radiusM},${m.lat},${m.lng})["amenity"="place_of_worship"]["~"^name(:.*)?$"~"."] ;
  way(around:${radiusM},${m.lat},${m.lng})["amenity"="place_of_worship"]["~"^name(:.*)?$"~"."] ;
  relation(around:${radiusM},${m.lat},${m.lng})["amenity"="place_of_worship"]["~"^name(:.*)?$"~"."] ;
  node(around:${radiusM},${m.lat},${m.lng})["amenity"="mosque"]["~"^name(:.*)?$"~"."] ;
  way(around:${radiusM},${m.lat},${m.lng})["amenity"="mosque"]["~"^name(:.*)?$"~"."] ;
  relation(around:${radiusM},${m.lat},${m.lng})["amenity"="mosque"]["~"^name(:.*)?$"~"."] ;
  node(around:${radiusM},${m.lat},${m.lng})["building"="mosque"]["~"^name(:.*)?$"~"."] ;
  way(around:${radiusM},${m.lat},${m.lng})["building"="mosque"]["~"^name(:.*)?$"~"."] ;
  relation(around:${radiusM},${m.lat},${m.lng})["building"="mosque"]["~"^name(:.*)?$"~"."] ;
);
out center tags 120;`;
  const els = await fetchOverpassQuery(q);
  const out = [];
  for (const el of els) {
    const tags = el.tags || {};
    const nm = pickNameFromTags(tags);
    if (!nm || isGenericMosqueName(nm)) continue;
    const lat = el.type === 'node' ? el.lat : el.center?.lat;
    const lng = el.type === 'node' ? el.lon : el.center?.lon;
    if (!Number.isFinite(lat) || !Number.isFinite(lng)) continue;
    const d = greatCircleM(m.lat, m.lng, lat, lng);
    const same = (String(el.id) === String(m.id));
    out.push({ name:nm, source:'overpass-near', dist:d, sameId:same });
  }
  return out;
}

async function fetchNominatimReverseCandidate(m) {
  const url = `https://nominatim.openstreetmap.org/reverse?lat=${m.lat}&lon=${m.lng}&format=jsonv2&zoom=18&addressdetails=1&namedetails=1`;
  try {
    const d = await nominatimFetchJson(url, {'Accept-Language':'bs,hr,sr,en,tr'});
    const cls = trLower(d.class || '');
    const type = trLower(d.type || '');
    const nm = pickBestNamedetailName(d.namedetails || {}) || String(d.name || d.display_name || '').split(',')[0].trim();
    const address = d.address || {};
    if (!nm || isGenericMosqueName(nm)) {
      return { name:'', source:'nominatim-reverse', cls, type, address };
    }
    return { name:nm, source:'nominatim-reverse', cls, type, address };
  } catch {
    return null;
  }
}

async function fetchNominatimNearbyCandidates(m) {
  const span = 0.003; // ~300m
  const left = (m.lng - span).toFixed(6);
  const right = (m.lng + span).toFixed(6);
  const top = (m.lat + span).toFixed(6);
  const bottom = (m.lat - span).toFixed(6);
  const terms = ['mosque','masjid','džamija','dzamija','cami'];
  const out = [];
  const seen = new Set();
  try {
    for (const term of terms) {
      const url = `https://nominatim.openstreetmap.org/search?format=jsonv2&q=${encodeURIComponent(term)}&limit=8&bounded=1&viewbox=${left},${top},${right},${bottom}&addressdetails=1&namedetails=1`;
      const d = await nominatimFetchJson(url, {'Accept-Language':'bs,hr,sr,en,tr'});
      for (const it of (d || [])) {
        const nm = pickBestNamedetailName(it.namedetails || {}) || String(it.name || it.display_name || '').split(',')[0].trim();
        if (!nm || isGenericMosqueName(nm)) continue;
        const lat = +it.lat, lng = +it.lon;
        if (!Number.isFinite(lat) || !Number.isFinite(lng)) continue;
        const k = `${nm}|${lat.toFixed(5)}|${lng.toFixed(5)}`;
        if (seen.has(k)) continue;
        seen.add(k);
        out.push({ name:nm, source:'nominatim-near', dist:greatCircleM(m.lat,m.lng,lat,lng), cls:trLower(it.class||''), type:trLower(it.type||'') });
      }
    }
    return out;
  } catch {
    return [];
  }
}

function scoreNameCandidate(c) {
  let s = 0;
  if (c.source === 'wikidata') s += 72;
  if (c.source === 'address-synth') s += 30;
  if (c.source === 'overpass-near') {
    if (c.sameId) s += 140;
    else if (c.dist <= 20) s += 95;
    else if (c.dist <= 45) s += 78;
    else if (c.dist <= 90) s += 60;
    else s += 45;
  }
  if (c.source === 'nominatim-reverse') {
    s += 42;
    if (c.cls === 'amenity' && (c.type === 'place_of_worship' || c.type === 'mosque')) s += 35;
  }
  if (c.source === 'nominatim-near') {
    s += c.dist <= 25 ? 45 : c.dist <= 60 ? 35 : 20;
    if (c.cls === 'amenity' && (c.type === 'place_of_worship' || c.type === 'mosque')) s += 20;
  }
  if (c.source === 'context-synth') s += 34;
  if (isGenericMosqueName(c.name)) s -= 55;
  if (c.name.length < 4) s -= 18;
  return s;
}

async function resolveMosqueNameFromSources(m) {
  const candidates = [];
  const wd = m.tags?.wikidata ? await fetchWikidataLabel(m.tags.wikidata) : null;
  if (wd) candidates.push({ name:wd, source:'wikidata' });
  const rev = await fetchNominatimReverseCandidate(m);
  if (rev?.name && !isGenericMosqueName(rev.name)) candidates.push(rev);
  const nearNom = await fetchNominatimNearbyCandidates(m);
  nearNom.forEach(x => candidates.push(x));
  for (const r of [60, 140, 260]) {
    const nearOv = await fetchOverpassNearbyNameCandidates(m, r);
    nearOv.forEach(x => candidates.push(x));
    if (candidates.some(c => c.source === 'overpass-near' && c.sameId)) break;
  }
  if (rev?.address) {
    const synth = buildAddressBasedMosqueName(rev.address);
    if (synth) candidates.push({ name:synth, source:'address-synth', cls:'synthetic', type:'synthetic' });
  }
  const synthCtx = buildTagsAddressFallbackName(m.tags || {}, m.id, m.searchMeta || {});
  if (synthCtx && !/^isimsiz cami #/i.test(synthCtx)) {
    candidates.push({ name:synthCtx, source:'context-synth', cls:'synthetic', type:'synthetic' });
  }
  if (!candidates.length) return null;

  const best = candidates
    .map(c => ({...c, score:scoreNameCandidate(c)}))
    .sort((a,b) => b.score - a.score)[0];
  if (!best || ((best.source === 'address-synth' || best.source === 'context-synth') ? best.score < 28 : best.score < 45)) return null;
  return { name: best.name.trim(), source: best.source, score: best.score };
}

function applyResolvedNameToMosque(m, resolved) {
  if (!m || !resolved?.name) return false;
  const newName = resolved.name.trim();
  if (!newName || isGenericMosqueName(newName)) return false;
  const changed = m.name !== newName;
  m.name = newName;
  if (!m.tags) m.tags = {};
  m.tags.name = m.tags.name || newName;
  m.tags['name:source'] = resolved.source;
  buildSearchIndexForMosque(m);
  if (changed) {
    const key = enrichCacheKey(m);
    nameEnrichCache.set(key, { name:newName, source:resolved.source, at:Date.now() });
    saveNameEnrichCache();
  }
  return changed;
}

async function enrichMosqueName(m, opts = {}) {
  if (!m) return null;
  const force = !!opts.force;
  const key = enrichCacheKey(m);
  const cached = nameEnrichCache.get(key);
  if (cached && cached.name && !force) {
    applyResolvedNameToMosque(m, { name:cached.name, source:cached.source || 'cache' });
    return m.name;
  }
  if (!force && !isPlaceholderMosqueName(m.name) && !isGenericMosqueName(m.name)) return m.name;
  const resolved = await resolveMosqueNameFromSources(m);
  if (!resolved) return null;
  applyResolvedNameToMosque(m, resolved);
  return m.name;
}

function enqueueMosqueNameEnrichment(m) {
  if (!m || (!isPlaceholderMosqueName(m.name) && !isGenericMosqueName(m.name))) return;
  const key = enrichCacheKey(m);
  if (nameEnrichQueued.has(key)) return;
  nameEnrichQueued.add(key);
  nameEnrichQueue.push(m);
  runMosqueNameEnrichmentQueue();
}

async function runMosqueNameEnrichmentQueue() {
  if (nameEnrichRunning) return;
  nameEnrichRunning = true;
  while (nameEnrichQueue.length) {
    const m = nameEnrichQueue.shift();
    const key = enrichCacheKey(m);
    try {
      const before = m.name;
      await enrichMosqueName(m);
      if (m.name !== before && map && mosqueDB.size) {
        const bounds = map.getBounds().pad(0.1);
        const visible = [...mosqueDB.values()].filter(x => bounds.contains([x.lat, x.lng]));
        if (mosqueFilter) applyMosqueFilter(mosqueFilter);
        else updateList(visible);
      }
    } catch {}
    nameEnrichQueued.delete(key);
    await new Promise(r => setTimeout(r, 250));
  }
  nameEnrichRunning = false;
}

function boostNameEnrichment(maxItems = 90) {
  const targets = [...mosqueDB.values()]
    .filter(m => isPlaceholderMosqueName(m.name) || isGenericMosqueName(m.name))
    .sort((a,b) => {
      const da = greatCircleM(a.lat, a.lng, map.getCenter().lat, map.getCenter().lng);
      const db = greatCircleM(b.lat, b.lng, map.getCenter().lat, map.getCenter().lng);
      return da - db;
    })
    .slice(0, maxItems);
  targets.forEach(m => enqueueMosqueNameEnrichment(m));
}

function countUnresolvedMosqueNames() {
  let unresolved = 0;
  for (const m of mosqueDB.values()) {
    if (isPlaceholderMosqueName(m.name) || isGenericMosqueName(m.name)) unresolved++;
  }
  return unresolved;
}

function triggerAggressiveNameEnrichment() {
  if (!mosqueDB.size) return;
  const unresolved = countUnresolvedMosqueNames();
  if (unresolved < 6) return;
  const maxItems = unresolved > 320 ? 240 : unresolved > 160 ? 170 : unresolved > 80 ? 120 : 80;
  const queuedBefore = nameEnrichQueue.length;
  boostNameEnrichment(maxItems);
  const queuedAfter = nameEnrichQueue.length;
  if (queuedAfter > queuedBefore) {
    toast(`İsim zenginleştirme aktif: ${unresolved} kayıt için arka planda isim aranıyor`, 4200);
  }
}

function loadInteriorDB() {
  try {
    const raw = safeStorageGet(INTERIOR_KEY, null);
    interiorDB = raw ? JSON.parse(raw) : {};
    if (!interiorDB || typeof interiorDB !== 'object') interiorDB = {};
  } catch { interiorDB = {}; }
}

function loadSnapshots() {
  try {
    const raw = safeStorageGet(SNAPSHOT_KEY, null);
    snapshots = raw ? JSON.parse(raw) : [];
    if (!Array.isArray(snapshots)) snapshots = [];
  } catch { snapshots = []; }
}

function saveSnapshot() {
  const all = [...mosqueDB.values()];
  const withData = all.filter(m => m.diff != null);
  const correct = withData.filter(m => m.diff <= tol).length;
  const lowConf = all.filter(m => (m.confidence || 0) < 55).length;
  const snap = {
    city: currentCity,
    ts: Date.now(),
    total: all.length,
    withData: withData.length,
    pct: withData.length ? Math.round(correct / withData.length * 100) : null,
    lowConf
  };
  snapshots.push(snap);
  snapshots = snapshots.slice(-50);
  try { safeStorageSet(SNAPSHOT_KEY, JSON.stringify(snapshots)); } catch {}
}

function saveInteriorDB() {
  try { safeStorageSet(INTERIOR_KEY, JSON.stringify(interiorDB)); } catch {}
}

function loadManualAxisDB() {
  try {
    const raw = safeStorageGet(MANUAL_AXIS_KEY, null);
    manualAxisDB = raw ? JSON.parse(raw) : {};
    if (!manualAxisDB || typeof manualAxisDB !== 'object') manualAxisDB = {};
  } catch { manualAxisDB = {}; }
}

function saveManualAxisDB() {
  try { safeStorageSet(MANUAL_AXIS_KEY, JSON.stringify(manualAxisDB)); } catch {}
}

function getManualAxisRecord(m) {
  return manualAxisDB[getMosqueKey(m)] || null;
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

function applyManualAxisSubmission(m, axis180, source = 'map-2point') {
  const moderation = aiModerateManualAxis(m, axis180);
  const key = getMosqueKey(m);
  manualAxisDB[key] = {
    axis: axis180,
    source,
    ts: Date.now(),
    moderation
  };
  saveManualAxisDB();
  applyAxisFusion(m);
  return moderation;
}

function setAxisMode(mode) {
  analysisLayerMode = mode;
  ['final','raw','interior'].forEach(k => {
    const el = document.getElementById('axis-'+k);
    if (el) el.classList.toggle('active', k===mode);
  });
  renderAll();
  if (window._lastClickedMosque) populateDetailPanel(window._lastClickedMosque);
}

const I18N = {
  tr: {
    title:'Kıble Dedektörü', searchPlaceholder:'Şehir adı...', searchBtn:'Ara',
    toolsHeat:' Isı', toolsScore:' Skor', toolsCompare:' Karşılaştır',
    toolsHistory:' Tarih', toolsRank:' Sıralama', toolsLoc:' Konum',
    toolsExport:' Export', toolsBiz:' Gelir', toolsLab:' Lab', toolsCompass:' Pusula',
    toolsFollow:' Takip', toolsNearby:' Yakın', toolsOutdoor:' Outdoor'
  },
  en: {
    title:'Qibla Detector', searchPlaceholder:'City name...', searchBtn:'Search',
    toolsHeat:' Heat', toolsScore:' Score', toolsCompare:' Compare',
    toolsHistory:' History', toolsRank:' Ranking', toolsLoc:' My Location',
    toolsExport:' Export', toolsBiz:' Revenue', toolsLab:' Lab', toolsCompass:' Compass',
    toolsFollow:' Follow', toolsNearby:' Nearby', toolsOutdoor:' Outdoor'
  }
};

const I18N_STATIC = {
  tr: {
    pageTitle: 'Kıble Dedektörü | Cami Kıble Yönü Analizi ve Haritası',
    logoTitle: 'Kıble Dedektörü',
    logoSub: 'Bina Yönü Analizi',
    cityOrMosquePlaceholder: 'Şehir / cami ara...',
    cityOnlyPlaceholder: 'Şehir adı...',
    mosqueSearchPlaceholder: 'Cami adı ara...',
    scopeSearch: 'Bu alanda ara',
    searchArea: 'Bu alanı tara',
    liveReady: 'Canlı hazır',
    cancel: 'İptal',
    loading: 'Yükleniyor...',
    mosqueList: 'Cami Listesi',
    legend: 'Açıklama',
    headerMap: 'Harita',
    headerAnalysis: 'Analiz',
    headerActions: 'Eylemler',
    headerSystem: 'Sistem',
    sidebarMap: 'Harita',
    sidebarAnalysis: 'Analiz',
    sidebarTools: 'Araçlar',
    sidebarGuides: 'Rehberler',
    layerDark: 'Koyu',
    layerSatellite: 'Uydu',
    layerMap: 'Harita',
    district: 'İlçe',
    location: 'Konum',
    compass: 'Pusula',
    follow: 'Takip',
    nearby: 'Yakın',
    export: 'Export',
    revenue: 'Gelir',
    lab: 'Lab',
    outdoor: 'Outdoor',
    heat: 'Isı',
    score: 'Skor',
    guidesCity: 'Şehir rehberleri',
    guidesMethod: 'Kıble nasıl hesaplanır?',
    guidesAbout: 'Hakkında',
    creatorKicker: 'Bu uygulama',
    creatorContext: 'tarafından geliştirildi. Köklere Dönüş için',
    accuracyPct: 'Doğruluk %',
    mosquesWithData: 'Verili Cami',
    dataSource: 'Kaynak: OpenStreetMap',
    exportCredit: 'Veri kaynağı: OpenStreetMap katkıcıları · ODbL lisansı · Powered by Qible · Geliştirici: Güzin Göksu · guzingoksu.com',
    scoreAccuracy: 'doğruluk',
    scoreAligned: 'Doğru yön',
    scoreDeviation: 'Sapma var',
    scoreNoData: 'Veri yok',
    scoreAvg: 'Ort. sapma',
    scoreMax: 'Maks. sapma',
    scoreMin: 'Min. sapma',
    scoreBest: 'En İyi ↑',
    scoreWorst: 'En Kötü ↓',
    scoreTolerancePrefix: 'Tolerans:',
    scoreToleranceSuffix: 'ile hesaplandı',
    sidebarMiniScore: 'Genel Skor',
    sidebarMiniWaiting: 'Veri bekleniyor',
    sidebarHalfTitle: 'İstatistik & Radar',
    sidebarTotal: 'Toplam',
    sidebarAccuracy: 'Doğruluk',
    sidebarAvg: 'Ort. Sapma',
    sidebarMax: 'Maks Sapma',
    projectContextKicker: 'Neden önemli?',
    projectContextTitle: 'Kıble yönü her camide mutlak doğru olmayabilir, bu proje muhtemel sapmaları hesaplamak için geliştirildi.',
    projectContextCopy: 'Qible, camilerin kıble doğrultusunu açık veriden ölçerek muhtemel yön sapmalarını görünür hale getirir.',
    projectContextMethod: 'Metodolojiyi oku',
    projectContextEditorial: 'Köklere Dönüş',
    seoGuidesTitle: 'Kıble Rehberleri',
    seoGuidesLink: 'Şehir bazlı kıble yönü rehberleri',
    seoMethodLink: 'Kıble nasıl hesaplanır?',
    seoAboutLink: 'Kıble Dedektörü hakkında',
    seoSourcesLink: 'Veri kaynakları'
  },
  en: {
    pageTitle: 'Qibla Detector | Mosque Qibla Direction Map & Analysis',
    logoTitle: 'Qibla Detector',
    logoSub: 'Building Orientation Analysis',
    cityOrMosquePlaceholder: 'Search city / mosque...',
    cityOnlyPlaceholder: 'City name...',
    mosqueSearchPlaceholder: 'Search mosque name...',
    scopeSearch: 'Search in this area',
    searchArea: 'Search this area',
    liveReady: 'Live ready',
    cancel: 'Cancel',
    loading: 'Loading...',
    mosqueList: 'Mosque List',
    legend: 'Legend',
    headerMap: 'Map',
    headerAnalysis: 'Analysis',
    headerActions: 'Actions',
    headerSystem: 'System',
    sidebarMap: 'Map',
    sidebarAnalysis: 'Analysis',
    sidebarTools: 'Tools',
    sidebarGuides: 'Guides',
    layerDark: 'Dark',
    layerSatellite: 'Satellite',
    layerMap: 'Map',
    district: 'District',
    location: 'Location',
    compass: 'Compass',
    follow: 'Follow',
    nearby: 'Nearby',
    export: 'Export',
    revenue: 'Revenue',
    lab: 'Lab',
    outdoor: 'Outdoor',
    heat: 'Heat',
    score: 'Score',
    guidesCity: 'City guides',
    guidesMethod: 'How qibla is calculated?',
    guidesAbout: 'About',
    creatorKicker: 'This app was built by',
    creatorContext: 'For the wider editorial context of Koklere Donus:',
    accuracyPct: 'Accuracy %',
    mosquesWithData: 'Mosques with Data',
    dataSource: 'Source: OpenStreetMap',
    exportCredit: 'Data source: OpenStreetMap contributors · ODbL license · Powered by Qible · Built by Guzin Goksu · guzingoksu.com',
    scoreAccuracy: 'accuracy',
    scoreAligned: 'Aligned',
    scoreDeviation: 'Deviation',
    scoreNoData: 'No data',
    scoreAvg: 'Avg. deviation',
    scoreMax: 'Max. deviation',
    scoreMin: 'Min. deviation',
    scoreBest: 'Best ↑',
    scoreWorst: 'Worst ↓',
    scoreTolerancePrefix: 'Tolerance:',
    scoreToleranceSuffix: 'calculated with',
    sidebarMiniScore: 'Score Overview',
    sidebarMiniWaiting: 'Waiting for data',
    sidebarHalfTitle: 'Stats & Radar',
    sidebarTotal: 'Total',
    sidebarAccuracy: 'Accuracy',
    sidebarAvg: 'Avg. deviation',
    sidebarMax: 'Max. deviation',
    projectContextKicker: 'Why it matters',
    projectContextTitle: 'Qibla direction may not be perfectly correct in every mosque; this project was built to estimate possible deviations.',
    projectContextCopy: 'Qible uses open data to surface likely qibla-direction misalignments across mosque structures.',
    projectContextMethod: 'Read the methodology',
    projectContextEditorial: 'Koklere Donus',
    seoGuidesTitle: 'Qibla Guides',
    seoGuidesLink: 'City-based qibla direction guides',
    seoMethodLink: 'How qibla is calculated?',
    seoAboutLink: 'About Qibla Detector',
    seoSourcesLink: 'Data sources'
  }
};

function uiCopy() {
  const isEn = currentLang === 'en';
  return isEn ? {
    statusCorrect: 'Aligned',
    statusWrong: 'Deviation',
    statusUnknown: 'No Data',
    yesLikely: 'Yes (likely)',
    no: 'No',
    detailMethod: 'Calculation method',
    detailKaaba: 'Kaaba direction (great-circle)',
    detailBaseAxis: 'Building axis (raw)',
    detailFinalAxis: 'Final axis',
    detailDeviation: 'Qibla deviation',
    detailFusion: 'Fusion reliability',
    detailModel: 'Model confidence',
    detailInteriorCount: 'Interior evidence count',
    detailConverted: 'Converted structure',
    detailAssessment: 'Assessment',
    detailBuildDate: 'Construction date',
    assessPerfect: 'Excellent (<5°)',
    assessAcceptable: 'Acceptable',
    assessFix: 'Needs correction',
    methodEdge: 'Edge Analysis (PCA)',
    methodHybrid: 'Hybrid (Building + Interior)',
    methodInterior: 'Interior Evidence',
    methodFused: 'Fused',
    tagsNotFound: 'No tags found',
    tagsTitle: (n) => `OSM Tags (${n})`,
    wikiRead: (lang) => `Read on Wikipedia (${lang}) →`,
    interiorSearching: 'Searching interior images...',
    interiorNotFound: 'No automatic interior image was found. You can add manual evidence with a URL.',
    interiorGalleryAlt: (name, i) => `${name || 'Mosque'} interior photo ${i + 1}`,
    interiorSaved: (count, ts) => `Saved interior evidence: ${count} · Last update: ${new Date(ts).toLocaleString('en-US')}`,
    interiorNone: 'No interior direction evidence has been recorded yet.',
    confidence: 'Confidence',
    manualEntry: 'manual entry',
    delete: 'Delete',
    evidenceEmpty: 'Evidence list is empty.',
    manualAxis: 'Manual axis',
    score: 'Score',
    ready: 'Ready',
    interiorSavedToast: 'Interior evidence saved, analysis updated',
    interiorRemovedToast: 'Interior evidence removed',
    explainBadges: 'Quality badges',
    explainMethod: 'Final method',
    explainFusion: 'Fusion reliability',
    explainGeom: 'Geometry complexity',
    explainEvidence: 'Evidence count',
    explainRawAxis: 'Raw axis',
    explainInteriorAxis: 'Interior axis',
    explainConversionHint: 'Conversion hint',
    explainAiModeration: 'AI manual moderation',
    explainConversionProof: 'Conversion evidence',
    explainAiNotes: 'AI notes',
    showOnMap: 'Show on Map',
    findName: 'Find Name',
    viewOnOsm: 'View on OSM',
    editOnOsm: 'Edit on OSM',
    copyCoords: 'Copy Coordinates',
    coordsCopied: 'Coordinates copied',
    resolvingName: 'Comparing name sources...',
    nameUpdated: (name) => `Name updated: ${name}`,
    nameVerified: (name) => `Name verified: ${name}`,
    nameNotFound: 'No precise name was found in external sources',
    nameResolveFailed: (msg) => `Name resolution failed: ${msg}`,
    sensorDenied: 'Sensor permission not granted',
    sensorFailed: 'Sensor permission could not be obtained',
    compassDevice: 'Device heading',
    compassQibla: 'Qibla heading',
    compassDiff: 'Live difference',
    compassSync: 'Map sync',
    compassLoc: 'Location',
    on: 'On',
    off: 'Off',
    totalMosques: 'Total mosques',
    dataCoverage: 'Data coverage',
    avgDeviation: 'Avg. deviation',
    lowConfidence: 'Low confidence',
    likelyConverted: 'Likely converted',
    unnamed: 'Unnamed',
    manualPending: 'Manual pending',
    queueEmpty: 'Queue is empty',
    noHistory: 'No history',
    leadSubject: 'Qibla Detector B2B / White-Label Inquiry',
    leadName: 'Full name',
    leadCompany: 'Organization',
    leadEmail: 'Email',
    leadNeed: 'Need',
    leadNote: 'Note: created from the web form.',
    copied: 'Copied',
    copy: 'Copy',
    jsonDownloaded: 'JSON downloaded',
    csvDownloaded: 'CSV downloaded — open it in Excel',
    geojsonDownloaded: 'GeoJSON downloaded',
    reportOpened: 'Report opened in a new tab',
    leaderboardProvincePlaceholder: 'Type province/state... (e.g. Konya Province, Turkey)',
    leaderboardCityPlaceholder: 'Add city... (e.g. Konya, Cairo, Lahore)',
    leaderboardFetchCount: '+ Fetch Count',
    leaderboardAnalyze: '+ Analyze',
    leaderboardSearchingBoundary: (q) => `Searching boundary for "${q}"...`,
    leaderboardBoundaryFound: 'Boundary found, fetching count...',
    leaderboardBoundaryMissing: 'Province/state not found',
    leaderboardBoundaryUnreadable: 'Area boundary could not be read',
    leaderboardCountResult: (name, total) => `${name}: ${total.toLocaleString()} records`,
    leaderboardCountDone: (name, total) => `${name} count completed: ${total.toLocaleString()}`,
    leaderboardCountError: (msg) => `Province count error: ${msg}`,
    lbRegionCol: 'Province/Region',
    lbDensity: 'Density',
    lbType: 'Type',
    lbMosquePrayer: 'Mosque+Prayer Room',
    lbSource: 'Source',
    lbCity: 'City',
    lbAccuracy: 'Accuracy',
    lbNote: 'Note',
    lbMosque: 'Mosques',
    lbAvgShort: 'Avg.Dev.',
    lbTotalRegions: 'Province/Region',
    lbTotalMosquesPrayer: 'Total Mosque+Prayer Room',
    lbTopRegion: 'Top Region',
    lbAvgRegionCount: 'Avg. Regional Count',
    lbAnalysed: 'Analyzed',
    lbTotalMosques: 'Total Mosques',
    lbAvgAccuracy: 'Avg. Accuracy',
    lbUpdated: (date) => `Last update: ${new Date(date).toLocaleDateString('en-US')}`,
    lbEmptyCity: 'No cities yet — add one from above!',
    lbEmptyRegion: 'No cities found in this region',
    lbExample: 'Example: Istanbul, Cairo, Karachi, Jakarta',
    lbAdminType: 'Province/State',
    locatingCoords: 'Fetching coordinates...',
    loadingMosques: 'Loading mosques...',
    processingMosques: (n) => `Processing ${n} mosques...`,
    addedToRanking: (city, pctText) => `${city} added to ranking — ${pctText}`,
    dataInsufficient: 'insufficient data'
  } : {
    statusCorrect: 'Doğru Yön',
    statusWrong: 'Sapma Var',
    statusUnknown: 'Veri Yok',
    yesLikely: 'Evet (olası)',
    no: 'Hayır',
    detailMethod: 'Hesaplama yöntemi',
    detailKaaba: 'Kabe yönü (büyük daire)',
    detailBaseAxis: 'Bina ekseni (ham)',
    detailFinalAxis: 'Nihai eksen',
    detailDeviation: 'Kıble sapması',
    detailFusion: 'Füzyon güveni',
    detailModel: 'Model güven puanı',
    detailInteriorCount: 'İç kanıt adedi',
    detailConverted: 'Dönüştürülmüş yapı',
    detailAssessment: 'Değerlendirme',
    detailBuildDate: 'İnşaat tarihi',
    assessPerfect: 'Mükemmel (<5°)',
    assessAcceptable: 'Kabul edilebilir',
    assessFix: 'Düzeltilmeli',
    methodEdge: 'Kenar Analizi (PCA)',
    methodHybrid: 'Hibrit (Bina + İç Mekan)',
    methodInterior: 'İç Mekan Kanıtı',
    methodFused: 'Birleşik',
    tagsNotFound: 'Etiket bulunamadı',
    tagsTitle: (n) => `OSM Etiketleri (${n})`,
    wikiRead: (lang) => `Wikipedia'da oku (${lang}) →`,
    interiorSearching: 'İç mekan görselleri aranıyor...',
    interiorNotFound: 'Otomatik iç mekan görseli bulunamadı. URL ile manuel kanıt ekleyebilirsiniz.',
    interiorGalleryAlt: (name, i) => `${name || 'Cami'} iç mekan fotoğrafı ${i + 1}`,
    interiorSaved: (count, ts) => `Kaydedilmiş iç mekan kanıtı: ${count} · Son güncelleme: ${new Date(ts).toLocaleString('tr-TR')}`,
    interiorNone: 'Henüz iç mekan yön kanıtı kaydedilmedi.',
    confidence: 'Güven',
    manualEntry: 'manuel giriş',
    delete: 'Sil',
    evidenceEmpty: 'Kanıt listesi boş.',
    manualAxis: 'Manuel aks',
    score: 'Skor',
    ready: 'Hazır',
    interiorSavedToast: 'İç mekan kanıtı kaydedildi, analiz güncellendi',
    interiorRemovedToast: 'İç mekan kanıtı kaldırıldı',
    explainBadges: 'Kalite Rozetleri',
    explainMethod: 'Nihai yöntem',
    explainFusion: 'Füzyon güveni',
    explainGeom: 'Geometri karmaşıklığı',
    explainEvidence: 'Kanıt sayısı',
    explainRawAxis: 'Ham eksen',
    explainInteriorAxis: 'İç eksen',
    explainConversionHint: 'Dönüşüm ipucu',
    explainAiModeration: 'AI manuel moderasyon',
    explainConversionProof: 'Dönüşüm kanıtı',
    explainAiNotes: 'AI notları',
    showOnMap: 'Haritada Göster',
    findName: 'İsmi Bul',
    viewOnOsm: "OSM'de Gör",
    editOnOsm: "OSM'de Düzenle",
    copyCoords: 'Koordinat Kopyala',
    coordsCopied: 'Koordinat kopyalandı',
    resolvingName: 'İsim kaynakları karşılaştırılıyor...',
    nameUpdated: (name) => `İsim güncellendi: ${name}`,
    nameVerified: (name) => `İsim doğrulandı: ${name}`,
    nameNotFound: 'Ek kaynaklarda kesin isim bulunamadı',
    nameResolveFailed: (msg) => `İsim çözümleme başarısız: ${msg}`,
    sensorDenied: 'Sensör izni verilmedi',
    sensorFailed: 'Sensör izni alınamadı',
    compassDevice: 'Cihaz yönü',
    compassQibla: 'Kıble yönü',
    compassDiff: 'Anlık fark',
    compassSync: 'Harita senkronu',
    compassLoc: 'Konum',
    on: 'Açık',
    off: 'Kapalı',
    totalMosques: 'Toplam cami',
    dataCoverage: 'Veri kapsama',
    avgDeviation: 'Ort. sapma',
    lowConfidence: 'Düşük güven',
    likelyConverted: 'Dönüştürülmüş olası',
    unnamed: 'İsimsiz',
    manualPending: 'Manuel beklemede',
    queueEmpty: 'Kuyruk boş',
    noHistory: 'Geçmiş yok',
    leadSubject: 'Kıble Dedektörü B2B / White-Label Talebi',
    leadName: 'Ad Soyad',
    leadCompany: 'Kurum',
    leadEmail: 'E-posta',
    leadNeed: 'İhtiyaç',
    leadNote: 'Not: Talep web formundan oluşturuldu.',
    copied: 'Kopyalandı',
    copy: 'Kopyala',
    jsonDownloaded: 'JSON indirildi',
    csvDownloaded: "CSV indirildi — Excel'de açabilirsiniz",
    geojsonDownloaded: 'GeoJSON indirildi',
    reportOpened: 'Rapor yeni sekmede açıldı',
    leaderboardProvincePlaceholder: 'İl/Eyalet yaz... (örn: Konya Province, Türkiye)',
    leaderboardCityPlaceholder: 'Şehir ekle... (örn: Konya, Cairo, Lahore)',
    leaderboardFetchCount: '+ Sayımı Çek',
    leaderboardAnalyze: '+ Analiz Et',
    leaderboardSearchingBoundary: (q) => `"${q}" sınırı aranıyor...`,
    leaderboardBoundaryFound: 'Sınır bulundu, sayı çekiliyor...',
    leaderboardBoundaryMissing: 'İl/eyalet bulunamadı',
    leaderboardBoundaryUnreadable: 'Alan sınırı okunamadı',
    leaderboardCountResult: (name, total) => `${name}: ${total.toLocaleString()} kayıt`,
    leaderboardCountDone: (name, total) => `${name} sayımı tamamlandı: ${total.toLocaleString()}`,
    leaderboardCountError: (msg) => `İl sayımı hatası: ${msg}`,
    lbRegionCol: 'İl/Bölge',
    lbDensity: 'Yoğunluk',
    lbType: 'Tür',
    lbMosquePrayer: 'Cami+Mescit',
    lbSource: 'Kaynak',
    lbCity: 'Şehir',
    lbAccuracy: 'Doğruluk',
    lbNote: 'Not',
    lbMosque: 'Cami',
    lbAvgShort: 'Ort.Sap.',
    lbTotalRegions: 'İl/Bölge',
    lbTotalMosquesPrayer: 'Toplam Cami+Mescit',
    lbTopRegion: 'En Yüksek Bölge',
    lbAvgRegionCount: 'Ort. Bölge Sayısı',
    lbAnalysed: 'Analiz Edildi',
    lbTotalMosques: 'Toplam Cami',
    lbAvgAccuracy: 'Ort. Doğruluk',
    lbUpdated: (date) => `Son güncelleme: ${new Date(date).toLocaleDateString('tr-TR')}`,
    lbEmptyCity: 'Henüz şehir yok — yukarıdan bir şehir ekleyin!',
    lbEmptyRegion: 'Bu bölgede şehir bulunamadı',
    lbExample: 'Örnek: İstanbul, Cairo, Karachi, Jakarta',
    lbAdminType: 'İl/State',
    locatingCoords: 'Koordinatlar alınıyor...',
    loadingMosques: 'Camiler yükleniyor...',
    processingMosques: (n) => `${n} cami işleniyor...`,
    addedToRanking: (city, pctText) => `${city} sıralamaya eklendi — ${pctText}`,
    dataInsufficient: 'veri yetersiz'
  };
}

const TR_EN_REPLACERS = [
  [/Kıble Dedektörü/g, 'Qibla Detector'],
  [/\bAra\b/g, 'Search'],
  [/Bina Yönü Analizi/g, 'Building Orientation Analysis'],
  [/Şehir \/ cami ara\.\.\./g, 'Search city / mosque...'],
  [/Şehir veya cami ara/g, 'Search city or mosque'],
  [/Şehir adı\.\.\./g, 'City name...'],
  [/Şehir ara\.\.\./g, 'Search city...'],
  [/Cami adı ara\.\.\./g, 'Search mosque name...'],
  [/Bu alanda ara/g, 'Search in this area'],
  [/Bu alanı tara/g, 'Search this area'],
  [/Canlı yükleniyor/g, 'Live loading'],
  [/Canlı güncel/g, 'Live updated'],
  [/Canlı hazır/g, 'Live ready'],
  [/Tolerans/g, 'Tolerance'],
  [/Cami Listesi/g, 'Mosque List'],
  [/Açıklama/g, 'Legend'],
  [/Kıble yönünde/g, 'Aligned with Qibla'],
  [/Sapma var/g, 'Deviation present'],
  [/Gerçek kıble yönü/g, 'True Qibla direction'],
  [/Bina kıble duvarı/g, 'Building Qibla wall'],
  [/Binanın gerçek baktığı yön/g, 'Building true facing axis'],
  [/Kabe'ye büyük daire \(doğru\)/g, 'Great-circle to Kaaba (true)'],
  [/Yükleniyor\.\.\./g, 'Loading...'],
  [/İptal/g, 'Cancel'],
  [/Harita yükleniyor\.\.\./g, 'Loading map...'],
  [/Leaflet\.js başlatılıyor/g, 'Initializing Leaflet.js'],
  [/Klavye kısayolları/g, 'Keyboard shortcuts'],
  [/Şehir karşılaştır/g, 'Compare cities'],
  [/Küresel sıralama/g, 'Global ranking'],
  [/Küresel Kıble Sıralaması/g, 'Global Qibla Ranking'],
  [/Harita/g, 'Map'],
  [/Analiz/g, 'Analysis'],
  [/Eylemler/g, 'Actions'],
  [/Sistem/g, 'System'],
  [/Araçlar/g, 'Tools'],
  [/Tümünü Temizle/g, 'Clear All'],
  [/Tümü/g, 'All'],
  [/Türkiye/g, 'Turkey'],
  [/Orta Doğu/g, 'Middle East'],
  [/Güney Asya/g, 'South Asia'],
  [/Diğer/g, 'Other'],
  [/Doğruluk %/g, 'Accuracy %'],
  [/Cami Sayısı/g, 'Mosque Count'],
  [/Ort\. Sapma/g, 'Avg. Deviation'],
  [/Şehir Adı/g, 'City Name'],
  [/Tarihsel Dönem Analizi/g, 'Historical Period Analysis'],
  [/Osmanlı/g, 'Ottoman'],
  [/Şehir A/g, 'City A'],
  [/Şehir B/g, 'City B'],
  [/Şehir\/ilçe adı girin\.\.\./g, 'Enter city/district name...'],
  [/Yükle/g, 'Load'],
  [/Kaldır/g, 'Remove'],
  [/İlçe modu/g, 'District mode'],
  [/Isı haritası/g, 'Heatmap'],
  [/Skor kartı/g, 'Score card'],
  [/Şehir Analizi/g, 'City Analysis'],
  [/İl\/State Sayımı/g, 'Province/State Count'],
  [/Sıralama/g, 'Ranking'],
  [/Sırala:/g, 'Sort:'],
  [/\bSırala\b/g, 'Sort'],
  [/Doğruluk/g, 'Accuracy'],
  [/Karşılaştır/g, 'Compare'],
  [/Konum/g, 'Location'],
  [/Pusula/g, 'Compass'],
  [/Takip/g, 'Follow'],
  [/Yakın/g, 'Nearby'],
  [/Gelir/g, 'Revenue'],
  [/Kopyalandı/g, 'Copied'],
  [/Filtreyi Kaldır/g, 'Clear Filter'],
  [/Bir şehir arayın/g, 'Search for a city'],
  [/Bırakınca yenilenecek/g, 'Release to refresh'],
  [/Koordinat Kopyala/g, 'Copy Coordinates'],
  [/Haritada Göster/g, 'Show on Map'],
  [/İsmi Bul/g, 'Find Name'],
  [/OSM'de Gör/g, 'View on OSM'],
  [/OSM'de Düzenle/g, 'Edit on OSM'],
  [/İç Mekan Kanıtı/g, 'Interior Evidence'],
  [/İç Mekan Yönünü Kaydet/g, 'Save Interior Direction'],
  [/Manuel Aks Düzeltme/g, 'Manual Axis Correction'],
  [/Haritada Aks Çiz/g, 'Draw Axis on Map'],
  [/Hazır/g, 'Ready'],
  [/Doğru/g, 'Correct'],
  [/Sapma/g, 'Deviation'],
  [/Veri Yok/g, 'No Data'],
  [/Kabe/g, 'Kaaba'],
  [/Kıble/g, 'Qibla'],
  [/Şehir/g, 'City'],
  [/İlçe/g, 'District'],
  [/Camii/g, 'Mosque'],
  [/Cami/g, 'Mosque'],
  [/bulunamadı/g, 'not found'],
  [/aranıyor/g, 'searching'],
  [/yükleniyor/g, 'loading'],
  [/yakınınızda/g, 'near you'],
  [/Küresel Sonuçlar/g, 'Global Results'],
  [/Geçmiş Aramalar ve Analizler/g, 'Recent Searches and Analyses'],
  [/Yakınınızdakiler/g, 'Nearby'],
  [/Henüz veri yüklenmedi/g, 'No data loaded yet'],
  [/için sonuç bulunamadı/g, 'no results found for'],
  [/Dış kaynakta aranıyor/g, 'Searching external sources'],
  [/Önce haritadan veri yüklenmeli/g, 'Load map data first'],
  [/öneri yok/g, 'no suggestions'],
  [/Önce bir cami seçin/g, 'Select a mosque first'],
  [/Konum alınamadı/g, 'Location unavailable'],
  [/Konum desteği yok/g, 'Location is not supported'],
  [/Ana sayfa sıfırlandı/g, 'Home reset'],
  [/Outdoor mod aktif/g, 'Outdoor mode enabled'],
  [/Outdoor mod kapatıldı/g, 'Outdoor mode disabled'],
  [/Rehberler/g, 'Guides'],
  [/Kıble Rehberleri/g, 'Qibla Guides'],
  [/Şehir rehberleri/g, 'City guides'],
  [/Kıble nasıl hesaplanır\?/g, 'How is qibla calculated?'],
  [/Şehir bazlı kıble yönü rehberleri/g, 'City-based qibla direction guides'],
  [/Veri kaynakları/g, 'Data sources'],
  [/Metodoloji/g, 'Methodology']
];

function i18nTranslateText(input) {
  if (currentLang !== 'en') return String(input ?? '');
  let out = String(input ?? '');
  TR_EN_REPLACERS.forEach(([rx, rep]) => {
    out = out.replace(rx, rep);
  });
  return out;
}

function i18nProcessNodeTree(root) {
  if (!root) return;
  const walker = document.createTreeWalker(root, NodeFilter.SHOW_TEXT, {
    acceptNode(node) {
      const p = node.parentElement;
      if (!p) return NodeFilter.FILTER_REJECT;
      if (p.closest('script,style,noscript,code,pre')) return NodeFilter.FILTER_REJECT;
      if (!node.nodeValue || !node.nodeValue.trim()) return NodeFilter.FILTER_REJECT;
      return NodeFilter.FILTER_ACCEPT;
    }
  });
  let n = walker.nextNode();
  while (n) {
    if (typeof n.__i18nBaseText === 'undefined') n.__i18nBaseText = n.nodeValue;
    n.nodeValue = currentLang === 'en' ? i18nTranslateText(n.__i18nBaseText) : n.__i18nBaseText;
    n = walker.nextNode();
  }
  root.querySelectorAll?.('[placeholder],[title],[data-tip],[aria-label]').forEach((el) => {
    ['placeholder', 'title', 'data-tip', 'aria-label'].forEach((attr) => {
      if (!el.hasAttribute(attr)) return;
      const baseKey = '__i18nBaseAttr_' + attr.replace(/-/g, '_');
      if (typeof el[baseKey] === 'undefined') el[baseKey] = el.getAttribute(attr);
      const base = el[baseKey];
      el.setAttribute(attr, currentLang === 'en' ? i18nTranslateText(base) : base);
    });
  });
}

let i18nObserver = null;
let i18nMutationTimer = 0;
function ensureI18nObserver() {
  if (i18nObserver) return;
  i18nObserver = new MutationObserver((mutations) => {
    if (currentLang !== 'en') return;
    if (i18nMutationTimer) clearTimeout(i18nMutationTimer);
    i18nMutationTimer = setTimeout(() => {
      mutations.forEach((m) => {
        m.addedNodes?.forEach((node) => {
          if (node.nodeType === 1) i18nProcessNodeTree(node);
          else if (node.nodeType === 3 && node.parentElement) i18nProcessNodeTree(node.parentElement);
        });
      });
      i18nProcessNodeTree(document.body);
    }, 40);
  });
  i18nObserver.observe(document.body, { childList: true, subtree: true });
}

function applyI18nStaticUi() {
  const t = I18N_STATIC[currentLang] || I18N_STATIC.tr;
  const isEn = currentLang === 'en';
  document.title = t.pageTitle;
  const setText = (sel, val) => { const el = document.querySelector(sel); if (el) el.textContent = val; };
  const setPh = (sel, val) => { const el = document.querySelector(sel); if (el) el.placeholder = val; };
  const setTextAt = (sel, idx, val) => {
    const el = document.querySelectorAll(sel)?.[idx];
    if (el) el.textContent = val;
  };
  setText('.logo-title', t.logoTitle);
  setText('.logo-sub', t.logoSub);
  setPh('#city-input', t.cityOrMosquePlaceholder);
  setPh('#mob-quick-city', t.cityOnlyPlaceholder);
  setPh('#mob-city-input', t.cityOrMosquePlaceholder);
  setPh('#mosque-search', t.mosqueSearchPlaceholder);
  setText('#search-btn', currentLang === 'en' ? 'Search' : 'Ara');
  setText('#search-area-btn', t.searchArea);
  setText('#ov-cancel', t.cancel);
  setText('#ov-text', t.loading);
  setVpStatus(vpStatus);
  setTextAt('.nav-group-title', 0, t.headerMap);
  setTextAt('.nav-group-title', 1, t.headerAnalysis);
  setTextAt('.nav-group-title', 2, t.headerActions);
  setTextAt('.nav-group-title', 3, t.headerSystem);
  setTextAt('.ns-group-label', 0, t.sidebarMap);
  setTextAt('.ns-group-label', 1, t.sidebarAnalysis);
  setTextAt('.ns-group-label', 2, t.sidebarTools);
  setText('#btn-dark', t.layerDark);
  setText('#btn-sat', t.layerSatellite);
  setText('#btn-osm', t.layerMap);
  setText('#btn-district', ` ${t.district}`);
  setText('#btn-heat', t.heat);
  setText('#btn-score', t.score);
  setText('#btn-compare', isEn ? 'Compare' : 'Karşılaştır');
  setText('#btn-history', isEn ? 'History' : 'Tarih');
  setText('#btn-lb', isEn ? 'Ranking' : 'Sıralama');
  setText('#loc-btn', isEn ? 'Location' : 'Konum');
  setText('#btn-compass', t.compass);
  setText('#btn-follow', t.follow);
  setText('#btn-nearby', t.nearby);
  setText('#btn-biz', t.revenue);
  setText('#btn-lab', t.lab);
  setText('#btn-outdoor', t.outdoor);
  setText('#ns-btn-dark .ns-label', t.layerDark);
  setText('#ns-btn-sat .ns-label', t.layerSatellite);
  setText('#ns-btn-osm .ns-label', t.layerMap);
  setText('#ns-btn-district .ns-label', t.district);
  setText('#ns-btn-loc .ns-label', t.location);
  setText('#ns-btn-compass .ns-label', t.compass);
  setText('#ns-btn-follow .ns-label', t.follow);
  setText('#ns-btn-nearby .ns-label', t.nearby);
  setText('#ns-btn-export .ns-label', t.export);
  setText('#ns-btn-lab .ns-label', t.lab);
  setText('#ns-btn-outdoor .ns-label', t.outdoor);
  setText('#ns-btn-heat .ns-label', t.heat);
  setText('#ns-btn-score .ns-label', t.score);
  setText('#ns-btn-compare .ns-label', isEn ? 'Compare' : 'Karşılaştır');
  setText('#ns-btn-history .ns-label', isEn ? 'History' : 'Tarih');
  setText('#ns-btn-lb .ns-label', isEn ? 'Ranking' : 'Sıralama');
  setText('#ns-link-guides .ns-label', t.sidebarGuides);
  setText('#ns-link-method .ns-label', t.guidesMethod);
  setText('#ns-link-about .ns-label', t.guidesAbout);
  setTextAt('.mob-drawer-section-lbl', 0, t.sidebarMap);
  setTextAt('.mob-drawer-section-lbl', 1, t.sidebarAnalysis);
  setTextAt('.mob-drawer-section-lbl', 2, t.headerActions);
  setTextAt('.mob-drawer-section-lbl', 3, t.headerSystem);
  setTextAt('.mob-drawer-section-lbl', 4, t.sidebarGuides);
  setText('#mob-btn-dark span:last-child', t.layerDark);
  setText('#mob-btn-sat span:last-child', t.layerSatellite);
  setText('#mob-btn-osm span:last-child', t.layerMap);
  setText('#mob-btn-district span:last-child', t.district);
  setText('#mob-btn-heat span:last-child', t.heat);
  setText('#mob-btn-score span:last-child', t.score);
  setTextAt('.mob-drawer-btn span:last-child', 6, isEn ? 'Compare' : 'Karşılaştır');
  setTextAt('.mob-drawer-btn span:last-child', 7, isEn ? 'History' : 'Tarih');
  setTextAt('.mob-drawer-btn span:last-child', 8, isEn ? 'Ranking' : 'Sıralama');
  setText('#mob-btn-follow span:last-child', t.follow);
  setText('#mob-btn-outdoor span:last-child', t.outdoor);
  setText('#mob-link-guides span:last-child', t.guidesCity);
  setText('#mob-link-method span:last-child', t.guidesMethod);
  setText('#mob-link-about span:last-child', t.guidesAbout);
  setText('.mob-search-row button', currentLang === 'en' ? 'Search' : 'Ara');
  setText('#mob-fab-dark', ` ${t.layerDark}`);
  setText('#mob-fab-sat', ` ${t.layerSatellite}`);
  setText('#mob-fab-osm', ` ${t.layerMap}`);
  document.querySelectorAll('.creator-kicker').forEach((el) => { el.textContent = t.creatorKicker; });
  document.querySelectorAll('.creator-context').forEach((el) => {
    const link = el.querySelector('a');
    el.textContent = `${t.creatorContext} `;
    if (link) el.appendChild(link);
  });
  setText('.seo-links-title', t.seoGuidesTitle);
  setText('#seo-link-guides', t.seoGuidesLink);
  setText('#seo-link-method', t.seoMethodLink);
  setText('#seo-link-about', t.seoAboutLink);
  setText('#seo-link-sources', t.seoSourcesLink);
  setText('#s-pct-lbl', t.accuracyPct);
  setText('#s-covered-lbl', t.mosquesWithData);
  setText('#data-source-chip', t.dataSource);
  setText('#exp-footer-copy', t.exportCredit);
  setText('.sc-pct-lbl', t.scoreAccuracy);
  setTextAt('.sc-stat-lbl', 0, t.scoreAligned);
  setTextAt('.sc-stat-lbl', 1, t.scoreDeviation);
  setTextAt('.sc-stat-lbl', 2, t.scoreNoData);
  setTextAt('.sc-stat-lbl', 3, t.scoreAvg);
  setTextAt('.sc-stat-lbl', 4, t.scoreMax);
  setTextAt('.sc-stat-lbl', 5, t.scoreMin);
  setTextAt('.sc-bw-label', 0, t.scoreBest);
  setTextAt('.sc-bw-label', 1, t.scoreWorst);
  const scTolerance = document.querySelector('.sc-tolerance');
  if (scTolerance) {
    const tolText = document.getElementById('sc-tol-val')?.textContent || '15°';
    scTolerance.innerHTML = `${t.scoreTolerancePrefix} <span id="sc-tol-val">${tolText}</span> ${t.scoreToleranceSuffix}`;
  }
  setTextAt('.sb-mini-title', 0, t.sidebarMiniScore);
  setText('#sb-mini-sub', t.sidebarMiniWaiting);
  setTextAt('.sb-mini-title', 1, t.sidebarHalfTitle);
  setTextAt('.sb-half-row span', 0, t.sidebarTotal);
  setTextAt('.sb-half-row span', 1, t.sidebarAccuracy);
  setTextAt('.sb-half-row span', 2, t.sidebarAvg);
  setTextAt('.sb-half-row span', 3, t.sidebarMax);
  setText('#project-context-kicker', t.projectContextKicker);
  setText('#project-context-title', t.projectContextTitle);
  setText('#project-context-copy', t.projectContextCopy);
  setText('#project-context-method', t.projectContextMethod);
  setText('#project-context-editorial', t.projectContextEditorial);
  const scopeLabel = document.querySelector('.ms-scope-lbl b');
  if (scopeLabel) scopeLabel.textContent = t.scopeSearch;
  const mosqueListEl = document.querySelector('.sb-head-left span') || document.querySelector('#sb-head span');
  if (mosqueListEl) mosqueListEl.textContent = t.mosqueList;
  const legendTitle = Array.from(document.querySelectorAll('.legend > div')).find((el) => (el.textContent || '').trim().match(/Açıklama|Legend/i));
  if (legendTitle) legendTitle.textContent = t.legend;
}

function syncSeoInternalLinks() {
  const isEn = currentLang === 'en';
  const guidesHref = isEn ? '/en/qibla-direction/' : '/tr/kible-yonu/';
  const methodHref = isEn ? '/en/how-qibla-is-calculated/' : '/tr/kible-nasil-hesaplanir/';
  const aboutHref = isEn ? '/en/about/' : '/tr/hakkinda/';
  const sourcesHref = isEn ? '/en/data-sources/' : '/tr/veri-kaynaklari/';
  const setHref = (id, href) => { const el = document.getElementById(id); if (el) el.setAttribute('href', href); };
  setHref('ns-link-guides', guidesHref);
  setHref('ns-link-method', methodHref);
  setHref('ns-link-about', aboutHref);
  setHref('mob-link-guides', guidesHref);
  setHref('mob-link-method', methodHref);
  setHref('mob-link-about', aboutHref);
  setHref('seo-link-guides', guidesHref);
  setHref('seo-link-method', methodHref);
  setHref('seo-link-about', aboutHref);
  setHref('seo-link-sources', sourcesHref);
  setHref('intro-link-method', methodHref);
}

function focusPrimarySearch() {
  const input = document.getElementById('city-input');
  if (!input) return;
  try {
    input.focus({ preventScroll:true });
    input.select?.();
  } catch {
    input.focus();
  }
}

function updateIntroCardVisibility() {
  const card = document.getElementById('intro-card');
  if (!card) return;
  const dismissed = safeStorageGet(INTRO_DISMISSED_KEY, '') === '1';
  card.classList.toggle('is-hidden', dismissed);
}

function dismissIntroCard(persist = true) {
  if (persist) safeStorageSet(INTRO_DISMISSED_KEY, '1');
  document.getElementById('intro-card')?.classList.add('is-hidden');
}

function syncIntroCardCopy() {
  const t = INTRO_COPY[currentLang] || INTRO_COPY.tr;
  const setText = (id, text) => {
    const el = document.getElementById(id);
    if (el) el.textContent = text;
  };
  setText('intro-card-eyebrow', t.eyebrow);
  setText('intro-card-title', t.title);
  setText('intro-card-copy', t.copy);
  setText('intro-card-meta', t.meta);
  setText('intro-card-primary', t.primary);
  document.getElementById('intro-card-close')?.setAttribute('aria-label', t.close);
}

function syncLangUrlPath() {
  if (location.pathname.includes('/tools/')) return;
  try {
    const targetPath = currentLang === 'en' ? '/en/' : '/tr/';
    const url = new URL(window.location.href);
    const params = new URLSearchParams(url.search);
    params.delete('hl');
    params.delete('lang');
    const cleanQuery = params.toString();
    const next = `${targetPath}${cleanQuery ? '?' + cleanQuery : ''}${url.hash || ''}`;
    if (url.pathname !== targetPath || url.search !== (cleanQuery ? '?' + cleanQuery : '')) {
      history.replaceState(null, '', next);
    }
  } catch {}
}

function setLang(lang, silent=false) {
  currentLang = lang === 'en' ? 'en' : 'tr';
  safeStorageSet(LANG_KEY, currentLang);
  const t = I18N[currentLang];
  document.documentElement.lang = currentLang;
  const tt = (id, txt, prop='textContent') => { const el = document.getElementById(id); if (el) el[prop] = txt; };
  tt('search-btn', t.searchBtn);
  tt('btn-heat', t.toolsHeat);
  tt('btn-score', t.toolsScore);
  tt('btn-compare', t.toolsCompare);
  tt('btn-history', t.toolsHistory);
  tt('btn-lb', t.toolsRank);
  tt('loc-btn', t.toolsLoc);
  tt('btn-export', t.toolsExport);
  tt('btn-biz', t.toolsBiz);
  tt('btn-lab', t.toolsLab);
  tt('btn-compass', t.toolsCompass);
  tt('btn-follow', t.toolsFollow);
  tt('btn-nearby', t.toolsNearby);
  tt('btn-outdoor', t.toolsOutdoor);
  const cityInput = document.getElementById('city-input');
  if (cityInput) cityInput.placeholder = t.searchPlaceholder;
  const logo = document.querySelector('.logo-title');
  if (logo) logo.textContent = t.title;
  applyI18nStaticUi();
  i18nProcessNodeTree(document.body);
  ensureI18nObserver();
  document.getElementById('lang-tr')?.classList.toggle('active', currentLang==='tr');
  document.getElementById('lang-en')?.classList.toggle('active', currentLang==='en');
  if (typeof syncNavProxyStates === 'function') syncNavProxyStates();
  syncSeoInternalLinks();
  syncIntroCardCopy();
  updateIntroCardVisibility();
  syncLangUrlPath();
  if (dpOpen && window._lastClickedMosque) populateDetailPanel(window._lastClickedMosque);
  if (!silent) toast(currentLang==='tr' ? 'Dil Türkçe' : 'Language set to English', 1400);
}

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

function parseFirstYearFromText(raw) {
  const txt = String(raw || '').trim();
  if (!txt) return null;
  const m = txt.match(/\b(1[0-9]{3}|20[0-9]{2})\b/);
  if (!m) return null;
  const y = Number(m[1]);
  return Number.isFinite(y) ? y : null;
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

function deriveHistoricalPeriod(year) {
  const isEn = currentLang === 'en';
  if (!Number.isFinite(year)) return { period:'', ruler:'' };
  if (year >= 1923) return { period: isEn ? 'Republic Period' : 'Cumhuriyet Dönemi', ruler: isEn ? 'Republic of Turkey' : 'Türkiye Cumhuriyeti' };
  if (year >= 1299 && year <= 1922) {
    return { period: isEn ? 'Ottoman Period' : 'Osmanlı Dönemi', ruler: deriveOttomanRulerByYear(year) || (isEn ? 'Ottoman Empire' : 'Osmanlı İmparatorluğu') };
  }
  if (year >= 1071 && year < 1299) return { period: isEn ? 'Seljuk / Beylik Period' : 'Selçuklu / Beylikler Dönemi', ruler:'' };
  return { period: isEn ? 'Early Islamic Period' : 'Erken İslam Dönemi', ruler:'' };
}

function cleanIdentityValue(v) {
  const s = String(v || '').trim();
  if (!s) return '';
  if (/^(yes|no|unknown|none|null)$/i.test(s)) return '';
  return s;
}

function pickTag(tags = {}, keys = []) {
  for (const k of keys) {
    const v = cleanIdentityValue(tags[k]);
    if (v) return v;
  }
  return '';
}

function parseWikiTag(wikiTag = '') {
  const raw = String(wikiTag || '').trim();
  if (!raw) return null;
  if (!raw.includes(':')) return { lang:'tr', title: raw.replace(/_/g, ' ').trim() };
  const [langRaw, ...rest] = raw.split(':');
  const lang = String(langRaw || 'tr').trim().toLowerCase() || 'tr';
  const title = rest.join(':').replace(/_/g, ' ').trim();
  if (!title) return null;
  return { lang, title };
}

async function fetchWikidataIdFromWikipediaTag(wikiTag = '') {
  try {
    const parsed = parseWikiTag(wikiTag);
    if (!parsed) return '';
    const { lang, title } = parsed;
    const api = `https://${lang}.wikipedia.org/w/api.php?action=query&titles=${encodeURIComponent(title)}&prop=pageprops&ppprop=wikibase_item&format=json&origin=*`;
    const r = await fetch(api);
    if (!r.ok) return '';
    const d = await r.json();
    const pages = Object.values(d?.query?.pages || {});
    const qid = String(pages?.[0]?.pageprops?.wikibase_item || '').trim().toUpperCase();
    return /^Q\d+$/.test(qid) ? qid : '';
  } catch {
    return '';
  }
}

function extractWikidataYear(entity = {}, pids = []) {
  for (const pid of pids) {
    const claims = entity?.claims?.[pid] || [];
    for (const claim of claims) {
      const val = claim?.mainsnak?.datavalue?.value;
      if (!val || typeof val !== 'object') continue;
      const t = String(val.time || '');
      const m = t.match(/^([+-]?\d{1,6})-/);
      if (!m) continue;
      const y = Number(m[1]);
      if (Number.isFinite(y) && y > 0) return y;
    }
  }
  return null;
}

function extractWikidataEntityIds(entity = {}, pid = '', limit = 4) {
  const claims = entity?.claims?.[pid] || [];
  const ids = [];
  for (const claim of claims) {
    const id = String(claim?.mainsnak?.datavalue?.value?.id || '').toUpperCase();
    if (!/^Q\d+$/.test(id)) continue;
    if (!ids.includes(id)) ids.push(id);
    if (ids.length >= limit) break;
  }
  return ids;
}

async function resolveWikidataEntityLabels(ids = [], limit = 3) {
  const picked = [];
  for (const id of ids.slice(0, limit)) {
    const lbl = await fetchWikidataLabel(id);
    if (lbl && !picked.includes(lbl)) picked.push(lbl);
  }
  return picked.join(', ');
}

function buildIdentitySearchQueries(m, tags = {}) {
  const city = String(
    tags['addr:city'] || tags['addr:town'] || tags['is_in:city'] || m?.searchMeta?.city || currentCity || ''
  ).trim();
  const base = String(m?.name || '').trim();
  if (!base) return [];
  const q = [];
  if (city) q.push(`${base} ${city} camii`);
  q.push(`${base} camii`);
  q.push(base);
  return [...new Set(q)].slice(0, 3);
}

function tokenizeIdentityText(text) {
  return normalize(trLower(String(text || '')))
    .split(/[^a-z0-9ığüşöçâêîû]+/i)
    .map(s => s.trim())
    .filter(s => s.length >= 3);
}

function identityNameSimilarity(a = '', b = '') {
  const A = new Set(tokenizeIdentityText(a));
  const B = new Set(tokenizeIdentityText(b));
  if (!A.size || !B.size) return 0;
  let hit = 0;
  A.forEach(t => { if (B.has(t)) hit++; });
  return hit / Math.max(1, Math.min(A.size, B.size));
}

function scoreWikidataSearchHit(hit = {}, m, tags = {}) {
  const label = String(hit?.label || '').toLowerCase();
  const desc = String(hit?.description || '').toLowerCase();
  const text = `${label} ${desc}`;
  const name = String(m?.name || '').toLowerCase().trim();
  const city = String(tags['addr:city'] || tags['addr:town'] || m?.searchMeta?.city || currentCity || '').toLowerCase().trim();

  let s = 0;
  if (name && label.includes(name)) s += 50;
  if (name && desc.includes(name)) s += 18;
  if (city && text.includes(city)) s += 22;
  if (/(mosque|cami|camii|mescit|mescid|masjid|dzamija|džamija)/i.test(text)) s += 35;
  if (/(religious|ibadet|place of worship|osmanlı|ottoman)/i.test(text)) s += 8;
  return s;
}

async function searchWikidataQidByName(m, tags = {}) {
  const queries = buildIdentitySearchQueries(m, tags);
  if (!queries.length) return '';
  const rawName = String(m?.name || '').trim();
  const city = String(tags['addr:city'] || tags['addr:town'] || m?.searchMeta?.city || currentCity || '').trim();
  // Güvenlik freni: şehir bilgisi yoksa ve isim kısa/jenerikse uzak eşleşmeleri alma.
  if (!city && tokenizeIdentityText(rawName).length < 2) return '';
  for (const query of queries) {
    for (const lang of ['tr', 'en']) {
      try {
        const api = `https://www.wikidata.org/w/api.php?action=wbsearchentities&search=${encodeURIComponent(query)}&language=${lang}&uselang=${lang}&type=item&limit=8&format=json&origin=*`;
        const r = await fetch(api);
        if (!r.ok) continue;
        const d = await r.json();
        const hits = Array.isArray(d?.search) ? d.search : [];
        if (!hits.length) continue;
        const ranked = hits
          .map(hit => ({ hit, score: scoreWikidataSearchHit(hit, m, tags) }))
          .sort((a, b) => b.score - a.score);
        if (ranked[0]?.score >= 55) {
          const id = String(ranked[0].hit?.id || '').toUpperCase();
          const topLabel = String(ranked[0].hit?.label || '');
          const sim = identityNameSimilarity(rawName, topLabel);
          if (/^Q\d+$/.test(id) && sim >= 0.5) return id;
        }
      } catch {}
    }
  }
  return '';
}

async function resolveMosqueWikidataQid(m, tags = {}) {
  const fromTag = String(tags.wikidata || '').trim().toUpperCase();
  if (/^Q\d+$/.test(fromTag)) return fromTag;
  const fromWiki = await fetchWikidataIdFromWikipediaTag(tags.wikipedia || '');
  if (fromWiki) return fromWiki;
  return await searchWikidataQidByName(m, tags);
}

async function fetchWikidataIdentity(qid = '') {
  const id = String(qid || '').trim().toUpperCase();
  if (!/^Q\d+$/.test(id)) return null;
  try {
    const api = `https://www.wikidata.org/w/api.php?action=wbgetentities&ids=${encodeURIComponent(id)}&props=claims&format=json&origin=*`;
    const r = await fetch(api);
    if (!r.ok) return null;
    const d = await r.json();
    const ent = d?.entities?.[id];
    if (!ent) return null;

    const year = extractWikidataYear(ent, ['P571', 'P1619', 'P729']);
    const architect = await resolveWikidataEntityLabels(extractWikidataEntityIds(ent, 'P84', 3), 3);
    const patron = await resolveWikidataEntityLabels([...extractWikidataEntityIds(ent, 'P88', 2), ...extractWikidataEntityIds(ent, 'P859', 2)], 3);
    const style = await resolveWikidataEntityLabels(extractWikidataEntityIds(ent, 'P149', 3), 3);
    const denomination = await resolveWikidataEntityLabels([...extractWikidataEntityIds(ent, 'P140', 2), ...extractWikidataEntityIds(ent, 'P3075', 2)], 3);
    const operator = await resolveWikidataEntityLabels([...extractWikidataEntityIds(ent, 'P137', 2), ...extractWikidataEntityIds(ent, 'P127', 2)], 3);

    return { qid:id, year, architect, patron, style, denomination, operator };
  } catch {
    return null;
  }
}

function withTimeout(promise, ms = 2400, fallback = null) {
  return Promise.race([
    Promise.resolve(promise).catch(() => fallback),
    new Promise(resolve => setTimeout(() => resolve(fallback), ms))
  ]);
}

async function buildMosqueIdentity(m, tags = {}) {
  const buildRaw = pickTag(tags, ['start_date', 'building:start_date', 'construction_date', 'opening_date']);
  const osmYear = parseFirstYearFromText(buildRaw);
  const restoration = pickTag(tags, ['renovated', 'restoration_date', 'ref:restoration']);
  const osmArchitect = pickTag(tags, ['architect', 'architect:tr', 'architect:en', 'building:architect']);
  const osmPatron = pickTag(tags, ['patron', 'builder', 'founder', 'sponsor', 'dedicated_to']);
  const osmStyle = pickTag(tags, ['architectural_style', 'building:style', 'style']);
  const osmDenomination = pickTag(tags, ['denomination', 'religion']);
  const osmOperator = pickTag(tags, ['operator', 'owner']);

  const qid = await withTimeout(resolveMosqueWikidataQid(m, tags), 2200, '');
  const wd = qid ? await withTimeout(fetchWikidataIdentity(qid), 2800, null) : null;
  const bestYear = wd?.year || osmYear || null;
  const derived = deriveHistoricalPeriod(bestYear);
  const merged = {
    yearText: wd?.year ? String(wd.year) : (buildRaw || (osmYear ? String(osmYear) : '')),
    architect: wd?.architect || osmArchitect,
    patron: wd?.patron || osmPatron,
    style: wd?.style || osmStyle,
    denomination: wd?.denomination || osmDenomination,
    operator: wd?.operator || osmOperator,
    restoration,
    era: pickTag(tags, ['historic:period', 'period']) || derived.period,
    ruler: pickTag(tags, ['ruler', 'dynasty']) || derived.ruler,
    source: wd?.qid ? `Wikidata (${wd.qid}), OSM` : 'OSM',
    wikidataQid: wd?.qid || qid || '',
    wikipediaTag: String(tags.wikipedia || '').trim()
  };

  const archQid = pickTag(tags, ['architect:wikidata']);
  const patronQid = pickTag(tags, ['patron:wikidata']);
  const [archLbl, patronLbl] = await Promise.all([
    (!merged.architect && archQid) ? withTimeout(fetchWikidataLabel(archQid), 1400, '') : Promise.resolve(''),
    (!merged.patron && patronQid) ? withTimeout(fetchWikidataLabel(patronQid), 1400, '') : Promise.resolve('')
  ]);
  if (!merged.architect && archLbl) merged.architect = archLbl;
  if (!merged.patron && patronLbl) merged.patron = patronLbl;
  return merged;
}

function buildBaseMosqueIdentity(tags = {}) {
  const buildRaw = pickTag(tags, ['start_date', 'building:start_date', 'construction_date', 'opening_date']);
  const osmYear = parseFirstYearFromText(buildRaw);
  const derived = deriveHistoricalPeriod(osmYear);
  return {
    yearText: buildRaw || (osmYear ? String(osmYear) : ''),
    architect: pickTag(tags, ['architect', 'architect:tr', 'architect:en', 'building:architect']),
    patron: pickTag(tags, ['patron', 'builder', 'founder', 'sponsor', 'dedicated_to']),
    style: pickTag(tags, ['architectural_style', 'building:style', 'style']),
    denomination: pickTag(tags, ['denomination', 'religion']),
    operator: pickTag(tags, ['operator', 'owner']),
    restoration: pickTag(tags, ['renovated', 'restoration_date', 'ref:restoration']),
    era: pickTag(tags, ['historic:period', 'period']) || derived.period,
    ruler: pickTag(tags, ['ruler', 'dynasty']) || derived.ruler,
    source: 'OSM',
    wikidataQid: String(tags.wikidata || '').trim().toUpperCase(),
    wikipediaTag: String(tags.wikipedia || '').trim()
  };
}

function renderMosqueIdentityRows(el, merged) {
  const isEn = currentLang === 'en';
  const row = (k, v, cls = '') => `<div class="dp-kunye-row ${cls}"><span class="dp-kunye-k">${escHtml(k)}</span><span class="dp-kunye-v">${escHtml(v || '')}</span></div>`;
  const rowHtml = (k, vHtml, cls = '') => `<div class="dp-kunye-row ${cls}"><span class="dp-kunye-k">${escHtml(k)}</span><span class="dp-kunye-v">${vHtml || ''}</span></div>`;
  const items = [
    [isEn ? 'Construction year' : 'Yapım yılı', merged.yearText],
    [isEn ? 'Architect' : 'Mimar', merged.architect],
    [isEn ? 'Patron / Founder' : 'Banisi / Yaptıran', merged.patron],
    [isEn ? 'Historical period' : 'Tarihsel dönem', merged.era],
    [isEn ? 'Ruler / Reign' : 'Hükümdar dönemi', merged.ruler],
    [isEn ? 'Architectural style' : 'Mimari üslup', merged.style],
    [isEn ? 'Denomination / Religion' : 'Mezhep / Din', merged.denomination],
    [isEn ? 'Operator / Foundation' : 'İşletici / Vakıf', merged.operator],
    [isEn ? 'Restoration' : 'Restorasyon', merged.restoration]
  ].filter(([, v]) => String(v || '').trim());

  if (!items.length) {
    el.innerHTML = row(isEn ? 'Identity' : 'Künye', isEn ? 'No verified data found' : 'Doğrulanmış veri bulunamadı');
    return;
  }

  const srcBits = [];
  const wikiParsed = parseWikiTag(merged.wikipediaTag);
  if (wikiParsed) {
    const wikiUrl = `https://${wikiParsed.lang}.wikipedia.org/wiki/${encodeURIComponent(wikiParsed.title.replace(/\s+/g, '_'))}`;
    srcBits.push(`<a href="${wikiUrl}" target="_blank" rel="noopener">Wikipedia</a>`);
  }
  if (String(merged.wikidataQid || '').trim()) {
    const wdUrl = `https://www.wikidata.org/wiki/${encodeURIComponent(merged.wikidataQid)}`;
    srcBits.push(`<a href="${wdUrl}" target="_blank" rel="noopener">Wikidata (${escHtml(merged.wikidataQid)})</a>`);
  }
  srcBits.push('OSM');

  const htmlRows = items.map(([k, v]) => row(k, v));
  htmlRows.push(rowHtml('Kaynak', srcBits.join(' · ')));
  el.innerHTML = htmlRows.join('');
}

async function renderMosqueIdentity(m, tags = {}, token = 0) {
  const el = document.getElementById('dp-kunye');
  if (!el) return;
  const baseIdentity = buildBaseMosqueIdentity(tags);
  renderMosqueIdentityRows(el, baseIdentity);
  const cacheKey = `${m?.id || ''}|${String(tags.wikidata || '')}|${String(tags.wikipedia || '')}|${String(m?.name || '')}`;
  let merged = mosqueIdentityCache.get(cacheKey);
  if (merged && Number.isFinite(merged._cachedAt) && (Date.now() - merged._cachedAt) > MOSQUE_IDENTITY_TTL_MS) {
    mosqueIdentityCache.delete(cacheKey);
    merged = null;
  }
  if (merged) {
    if (token && token !== dpPopulateToken) return;
    if (window._lastClickedMosque?.id !== m.id) return;
    renderMosqueIdentityRows(el, merged);
    return;
  }

  let task = mosqueIdentityInFlight.get(cacheKey);
  if (!task) {
    task = buildMosqueIdentity(m, tags).finally(() => mosqueIdentityInFlight.delete(cacheKey));
    mosqueIdentityInFlight.set(cacheKey, task);
  }
  task.then((resolved) => {
    if (!resolved || typeof resolved !== 'object') return;
    resolved._cachedAt = Date.now();
    mosqueIdentityCache.set(cacheKey, resolved);
    saveMosqueIdentityCache();
    if (token && token !== dpPopulateToken) return;
    if (window._lastClickedMosque?.id !== m.id) return;
    renderMosqueIdentityRows(el, resolved);
  }).catch(() => {});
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
  const interior = getInteriorEvidenceList(m);
  if (interior.length) {
    const local = weightedAxisMean180(interior.map(ev => ({ axis:ev.axis, weight:Math.max(0.2, Number(ev.confidence)||0.6) })));
    if (local.axis !== null) candidates.push({ axis:local.axis, weight:0.55 + 0.45*local.reliability, label:'interior' });
  }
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

function getDisplayAxis(m) {
  if (analysisLayerMode === 'raw') return m.baseAxis ?? null;
  if (analysisLayerMode === 'interior') return getInteriorAxis(m);
  return m.axis;
}

const interiorPhotoCache = new Map();
function looksInteriorText(t) {
  return /(interior|inside|prayer|hall|mihrab|musalla|mushalla|iç|ic mekan|salah|namaz)/i.test(String(t || ''));
}

async function fetchCommonsInteriorByCategory(catName) {
  if (!catName) return [];
  const clean = String(catName).replace(/^Category:/i,'').trim();
  const api = `https://commons.wikimedia.org/w/api.php?action=query&list=categorymembers&cmtitle=Category:${encodeURIComponent(clean)}&cmnamespace=6&cmlimit=40&format=json&origin=*`;
  const r = await fetch(api);
  const d = await r.json();
  const files = (d?.query?.categorymembers || []).filter(x => looksInteriorText(x.title));
  if (!files.length) return [];
  const titles = files.slice(0,8).map(x=>x.title).join('|');
  const api2 = `https://commons.wikimedia.org/w/api.php?action=query&titles=${encodeURIComponent(titles)}&prop=imageinfo&iiprop=url&format=json&origin=*`;
  const r2 = await fetch(api2); const d2 = await r2.json();
  const pages = d2?.query?.pages || {};
  return Object.values(pages).map(p => p?.imageinfo?.[0]?.url).filter(Boolean);
}

async function fetchCommonsInteriorBySearch(term) {
  const q = `${term} mosque interior`;
  const api = `https://commons.wikimedia.org/w/api.php?action=query&generator=search&gsrsearch=${encodeURIComponent(q)}&gsrnamespace=6&gsrlimit=10&prop=imageinfo&iiprop=url&format=json&origin=*`;
  const r = await fetch(api); const d = await r.json();
  const pages = d?.query?.pages || {};
  return Object.values(pages)
    .filter(p => looksInteriorText(p.title))
    .map(p => p?.imageinfo?.[0]?.url)
    .filter(Boolean);
}

async function resolveInteriorPhotos(m) {
  const key = getMosqueKey(m);
  if (interiorPhotoCache.has(key)) return interiorPhotoCache.get(key);
  const out = [];
  try {
    const wm = m.tags?.wikimedia_commons || '';
    if (/^Category:/i.test(wm)) {
      const a = await fetchCommonsInteriorByCategory(wm);
      a.forEach(url => out.push({ url, source:'commons-category' }));
    }
  } catch {}
  try {
    const b = await fetchCommonsInteriorBySearch(m.name || '');
    b.forEach(url => out.push({ url, source:'commons-search' }));
  } catch {}
  const uniq = [];
  const seen = new Set();
  for (const p of out) {
    if (!p?.url || seen.has(p.url)) continue;
    seen.add(p.url);
    uniq.push(p);
    if (uniq.length >= 8) break;
  }
  interiorPhotoCache.set(key, uniq);
  return uniq;
}

function qiblaAngle(lat,lng){
  const p1=toRad(lat),p2=toRad(KAABA.lat),dl=toRad(KAABA.lng-lng);
  return(toDeg(Math.atan2(Math.sin(dl)*Math.cos(p2),Math.cos(p1)*Math.sin(p2)-Math.sin(p1)*Math.cos(p2)*Math.cos(dl)))+360)%360;
}

function greatCircleM(lat1,lng1,lat2,lng2){
  const R=6371000;
  const p1=toRad(lat1),p2=toRad(lat2),dp=toRad(lat2-lat1),dl=toRad(lng2-lng1);
  const a=Math.sin(dp/2)**2+Math.cos(p1)*Math.cos(p2)*Math.sin(dl/2)**2;
  return R*2*Math.atan2(Math.sqrt(a),Math.sqrt(1-a));
}
function greatCircleKm(lat1,lng1,lat2,lng2){ return greatCircleM(lat1,lng1,lat2,lng2)/1000; }

function greatCirclePoints(lat1,lng1,lat2,lng2,n=100){
  // Slerp-based great circle interpolation
  const p1=toRad(lat1),l1=toRad(lng1),p2=toRad(lat2),l2=toRad(lng2);
  // Convert to cartesian
  const cart=([p,l])=>[Math.cos(p)*Math.cos(l),Math.cos(p)*Math.sin(l),Math.sin(p)];
  const A=cart([p1,l1]),B=cart([p2,l2]);
  const dot=A[0]*B[0]+A[1]*B[1]+A[2]*B[2];
  const omega=Math.acos(Math.min(1,Math.max(-1,dot)));
  const pts=[];
  for(let i=0;i<=n;i++){
    const t=i/n;
    const s=Math.sin(omega)>1e-10 ? 1/Math.sin(omega) : 1;
    const sa=Math.sin((1-t)*omega)*s, sb=Math.sin(t*omega)*s;
    const x=sa*A[0]+sb*B[0], y=sa*A[1]+sb*B[1], z=sa*A[2]+sb*B[2];
    const lat=toDeg(Math.atan2(z,Math.sqrt(x*x+y*y)));
    const lng=toDeg(Math.atan2(y,x));
    pts.push([lat,lng]);
  }
  return pts;
}

function bearing(lat1,lng1,lat2,lng2){
  const p1=toRad(lat1),p2=toRad(lat2),dl=toRad(lng2-lng1);
  return(toDeg(Math.atan2(Math.sin(dl)*Math.cos(p2),Math.cos(p1)*Math.sin(p2)-Math.sin(p1)*Math.cos(p2)*Math.cos(dl)))+360)%360;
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

function destination(lat,lng,bearing,distM){
  const R=6371000,d=distM/R,t=toRad(bearing),p1=toRad(lat),l1=toRad(lng);
  const sp2=Math.sin(p1)*Math.cos(d)+Math.cos(p1)*Math.sin(d)*Math.cos(t);
  const p2=Math.asin(sp2);
  return{lat:toDeg(p2),lng:toDeg(l1+Math.atan2(Math.sin(t)*Math.sin(d)*Math.cos(p1),Math.cos(d)-Math.sin(p1)*sp2))};
}

function closestDirection(axisDeg,targetBearing){
  const d1=axisDeg,d2=(axisDeg+180)%360;
  const a1=Math.min(Math.abs(((d1-targetBearing)+360)%360),Math.abs(((d1-targetBearing)-360)%360));
  const a2=Math.min(Math.abs(((d2-targetBearing)+360)%360),Math.abs(((d2-targetBearing)-360)%360));
  return a1<=a2?d1:d2;
}

function isArabicText(s) {
  return /[\u0600-\u06FF]/.test(String(s || ''));
}

function uniqNonEmpty(vals) {
  const out = [];
  const seen = new Set();
  for (const v of vals || []) {
    const t = String(v || '').trim();
    if (!t) continue;
    const k = trLower(t);
    if (seen.has(k)) continue;
    seen.add(k);
    out.push(t);
  }
  return out;
}

function pickLocalizedMosqueNames(m, tags = {}) {
  const trCands = uniqNonEmpty([m?.nameTr, tags['name:tr'], tags['official_name:tr'], tags['alt_name:tr']]);
  const enCands = uniqNonEmpty([tags['name:en'], tags['official_name:en'], tags['alt_name:en']]);
  const arCands = uniqNonEmpty([m?.nameAr, tags['name:ar']]);
  const generic = uniqNonEmpty([m?.name, tags.name, tags.official_name, tags.int_name, tags.alt_name]);
  const latinGeneric = generic.filter(x => !isArabicText(x));

  const primaryPool = currentLang === 'en'
    ? [...enCands, ...latinGeneric, ...trCands, ...generic, ...arCands]
    : [...trCands, ...latinGeneric, ...enCands, ...generic, ...arCands];
  const primary = primaryPool[0] || m?.name || (currentLang === 'en' ? `Unnamed Mosque #${m?.id ?? '?'}` : `İsimsiz Cami #${m?.id ?? '?'}`);

  const arName = arCands.find(x => trLower(x) !== trLower(primary)) || '';
  return { primary, arName };
}

// ══════════════════════════════════════════════════════════════
//  UI
// ══════════════════════════════════════════════════════════════
function makePopup(m){
  const tags = m.tags || {};
  const names = pickLocalizedMosqueNames(m, tags);
  const s=m.status==='correct'
    ? `<span style="color:#4ade80"> ${currentLang === 'en' ? 'Aligned' : 'Doğru yön'}</span>`
    : m.status==='wrong'
      ? `<span style="color:#f87171"> ${currentLang === 'en' ? 'Deviation present' : 'Sapma var'}</span>`
      : `<span style="color:#fbbf24"> ${currentLang === 'en' ? 'No data' : 'Veri yok'}</span>`;
  const meth=
    m.method==='edge-analysis'?(currentLang === 'en' ? 'Edge analysis' : 'Kenar analizi'):
    m.method==='osm-tag'?(currentLang === 'en' ? 'OSM tag' : 'OSM etiketi'):
    m.method==='hybrid-interior'?(currentLang === 'en' ? 'Hybrid (interior + building)' : 'Hibrit (iç mekan+bina)'):
    m.method==='interior-only'?(currentLang === 'en' ? 'Interior evidence' : 'İç mekan kanıtı'):
    m.method==='fused'?(currentLang === 'en' ? 'Fused' : 'Birleşik'):
    '—';
  const dist=greatCircleKm(m.lat,m.lng,KAABA.lat,KAABA.lng).toFixed(0);
  // Store mosque in global registry so popup button can find it by id
  window._popupRegistry = window._popupRegistry || {};
  window._popupRegistry[getMosqueKey(m)] = m;
  return`<div class="p-name">${escHtml(names.primary)}</div>
    <div class="p-row"><span class="p-k">${currentLang === 'en' ? 'Status' : 'Durum'}</span><span class="p-v">${s}</span></div>
    <div class="p-row"><span class="p-k">${currentLang === 'en' ? 'Confidence' : 'Güven'}</span><span class="p-v">${m.confidence ?? '—'}/100</span></div>
    <div class="p-row"><span class="p-k">${currentLang === 'en' ? 'Qibla angle' : 'Kıble açısı'}</span><span class="p-v">${m.qibla.toFixed(1)}°</span></div>
    ${m.axis!==null?`<div class="p-row"><span class="p-k">${currentLang === 'en' ? 'Building axis' : 'Bina yönü'}</span><span class="p-v">${m.axis.toFixed(1)}°</span></div>`:''}
    <div class="p-row"><span class="p-k">${currentLang === 'en' ? 'Deviation' : 'Sapma'}</span><span class="p-v">${m.diff!==null?m.diff.toFixed(1)+'°':'—'}</span></div>
    ${m.convertedFrom?.converted?`<div class="p-row"><span class="p-k">${currentLang === 'en' ? 'Building history' : 'Yapı geçmişi'}</span><span class="p-v" style="color:#fbbf24">${currentLang === 'en' ? 'May be converted' : 'Dönüştürülmüş olabilir'}</span></div>`:''}
    <div class="p-row"><span class="p-k">${currentLang === 'en' ? 'Distance to Kaaba' : 'Kabe mesafesi'}</span><span class="p-v">${dist} km</span></div>
    <div class="p-method">${currentLang === 'en' ? 'Method' : 'Yöntem'}: ${meth}</div>`;
}

// Store last clicked for popup button
let _lastClickedMosque = null;

// Called by popup button — looks up mosque by id from registry or mosqueDB
function animateFromPopup(id) {
  const key = String(id || '');
  const m = mosqueDB.get(key)
         || [...mosqueDB.values()].find(x => getMosqueKey(x) === key || String(x.id) === key);
  if (!m) { console.warn('animateFromPopup: mosque not found', id); return; }
  map.closePopup();
  // Small delay to let popup close before animating
  setTimeout(() => handleMosqueClick(m), 80);
}

function handleMosqueClick(m, source = 'map') {
  window._lastClickedMosque = m;
  document.querySelectorAll('.m-item').forEach(el=>el.classList.remove('active'));
  const el=document.getElementById('mi-'+getMosqueKey(m));
  if(el){el.classList.add('active');el.scrollIntoView({block:'nearest',behavior:'smooth'});}
  if (source === 'list' && map && Number.isFinite(m?.lat) && Number.isFinite(m?.lng)) {
    const targetZoom = Math.max(map.getZoom() || 15, 16);
    if (typeof map.flyTo === 'function') {
      map.flyTo([m.lat, m.lng], targetZoom, { duration: 0.75, easeLinearity: 0.2 });
    } else {
      map.setView([m.lat, m.lng], targetZoom, { animate: true });
    }
  }
  if (m.status === 'wrong') haptic(20);
  pulseMosqueFocus(m);
  ensureSelectedMosqueVisibleOnMobile(m, { animate:true });
  animateQibla(m);
  openDetailPanel(m);
  hydrateMosqueDetailOnDemand(m);
}

function animateCounter(el, target) {
  const start = parseInt(el.textContent) || 0;
  if (start === target) return;
  const dur = 400, step = 16;
  const steps = dur / step;
  let cur = 0;
  el.classList.add('updated');
  setTimeout(()=>el.classList.remove('updated'), 400);
  const id = setInterval(() => {
    cur++;
    el.textContent = Math.round(start + (target - start) * (cur/steps));
    if (cur >= steps) { el.textContent = target; clearInterval(id); }
  }, step);
}

function updateStats(){
  const vis = getVisibleMosques(0.1);
  if (vis.length) {
    const ok = vis.filter(m=>m.status==='correct').length;
    const withData = vis.filter(m => m.diff !== null).length;
    const pct = withData ? Math.round((ok / withData) * 100) : null;
    animateCounter(document.getElementById('s-total'), vis.length);
    animateCounter(document.getElementById('s-ok'), ok);
    animateCounter(document.getElementById('s-bad'), vis.filter(m=>m.status==='wrong').length);
    animateCounter(document.getElementById('s-unk'), vis.filter(m=>m.status==='unknown').length);
    animateCounter(document.getElementById('s-covered'), withData);
    const pctEl = document.getElementById('s-pct');
    if (pctEl) pctEl.textContent = pct !== null ? `${pct}%` : '—';
  } else {
    ['s-total','s-ok','s-bad','s-unk','s-covered','s-pct'].forEach(id=>{
      const el = document.getElementById(id);
      if (el) el.textContent='—';
    });
  }
  updateSidebarSnapPanels();
}

function getLoadedStats() {
  const all = [...mosqueDB.values()];
  const withData = all.filter(m => m.diff !== null);
  const ok = withData.filter(m => m.diff <= tol);
  const pct = withData.length ? Math.round((ok.length / withData.length) * 100) : null;
  const avg = withData.length ? withData.reduce((s,m)=>s+m.diff,0)/withData.length : null;
  const max = withData.length ? Math.max(...withData.map(m=>m.diff)) : null;
  return { total: all.length, withData: withData.length, pct, avg, max };
}

function drawSidebarRadar(stats) {
  const cv = document.getElementById('sb-radar');
  if (!cv) return;
  const ctx = cv.getContext('2d');
  const W = cv.width, H = cv.height, cx = W/2, cy = H/2, r = 42;
  ctx.clearRect(0,0,W,H);
  for (let ring=1; ring<=3; ring++) {
    ctx.beginPath();
    for (let i=0; i<3; i++) {
      const a = (i/3)*Math.PI*2 - Math.PI/2;
      const x = cx + Math.cos(a)*r*(ring/3);
      const y = cy + Math.sin(a)*r*(ring/3);
      i===0 ? ctx.moveTo(x,y) : ctx.lineTo(x,y);
    }
    ctx.closePath();
    ctx.strokeStyle = '#6a9ec9';
    ctx.lineWidth = 1;
    ctx.stroke();
  }
  const acc = (stats.pct ?? 0) / 100;
  const cov = stats.total ? (stats.withData / stats.total) : 0;
  const dev = stats.avg != null ? Math.max(0, Math.min(1, (90 - stats.avg) / 90)) : 0;
  const vals = [acc, cov, dev];
  ctx.beginPath();
  for (let i=0; i<3; i++) {
    const a = (i/3)*Math.PI*2 - Math.PI/2;
    const x = cx + Math.cos(a)*r*vals[i];
    const y = cy + Math.sin(a)*r*vals[i];
    i===0 ? ctx.moveTo(x,y) : ctx.lineTo(x,y);
  }
  ctx.closePath();
  ctx.fillStyle = 'rgba(201,168,76,.18)';
  ctx.fill();
  ctx.strokeStyle = '#c9a84c';
  ctx.lineWidth = 2;
  ctx.stroke();
}

function updateSidebarSnapPanels() {
  if (window.innerWidth > 768) return;
  const stats = getLoadedStats();
  const city = currentCity || '—';
  const miniCity = document.getElementById('sb-mini-city');
  const miniScore = document.getElementById('sb-mini-score');
  const miniSub = document.getElementById('sb-mini-sub');
  if (miniCity) miniCity.textContent = city;
  if (miniScore) miniScore.textContent = stats.pct != null ? `${stats.pct}%` : '—';
  if (miniSub) miniSub.textContent = stats.total ? `${stats.total} cami · tolerans ${tol}°` : 'Veri bekleniyor';
  const st = (id,v) => { const el=document.getElementById(id); if (el) el.textContent = v; };
  st('sb-m-total', stats.total ? stats.total.toLocaleString() : '—');
  st('sb-m-pct', stats.pct != null ? `${stats.pct}%` : '—');
  st('sb-m-avg', stats.avg != null ? `${stats.avg.toFixed(1)}°` : '—');
  st('sb-m-max', stats.max != null ? `${stats.max.toFixed(1)}°` : '—');
  drawSidebarRadar(stats);
}

function rankVisibleMosquesByQuery(list, q) {
  const qLow = trLower(q || '');
  const qNorm = normalize(qLow);
  const words = qLow.split(/\s+/).filter(w => w.length > 0);
  return [...(list || [])]
    .map(m => {
      const s = msMosqueScore(m, qLow, qNorm, words);
      const p = computeMosquePopularityScore(m);
      const d = computeMosqueProximityScore(m);
      return { m, rank: s + p + d, s, p, d };
    })
    .filter(x => x.s > 0)
    .sort((a,b) => b.rank - a.rank || b.p - a.p || b.s - a.s)
    .map(x => x.m);
}

function updateList(visible){
  const el=document.getElementById('mosque-list');
  if(!visible.length){el.innerHTML=`<div class="empty"><div class="empty-icon"></div><div>${currentLang === 'en' ? 'No mosques found' : 'Cami bulunamadı'}</div></div>`;document.getElementById('sb-count').textContent='';return;}
  document.getElementById('sb-count').textContent=visible.length;
  const hasQuery = !!(mosqueFilter && mosqueFilter.trim().length > 1);
  const sorted = hasQuery
    ? rankVisibleMosquesByQuery(visible, mosqueFilter)
    : [...visible].sort((a,b)=>({wrong:0,unknown:1,correct:2}[a.status]-{wrong:0,unknown:1,correct:2}[b.status]));
  const frag=document.createDocumentFragment();
  if (hasQuery) {
    const grouped = new Map();
    for (const m of sorted) {
      const key = getSearchProvinceLabel(m);
      if (!grouped.has(key)) grouped.set(key, []);
      grouped.get(key).push(m);
    }
    [...grouped.entries()]
      .sort((a,b) => b[1].length - a[1].length || a[0].localeCompare(b[0], 'tr'))
      .forEach(([province, items]) => {
        const hdr = document.createElement('div');
        hdr.className = 'm-group-hdr';
        hdr.textContent = `${province} (${items.length})`;
        frag.appendChild(hdr);
        items.forEach((m,i) => {
          const col=m.status==='correct'?'#4ade80':m.status==='wrong'?'#f87171':'#fbbf24';
          const statusClass = m.status === 'correct' ? 'correct' : (m.status === 'wrong' ? 'deviated' : 'nodata');
          const div=document.createElement('div');
          div.className=`m-item ${statusClass}`;div.id='mi-'+getMosqueKey(m);
          div.style.animationDelay = Math.min(i*18, 300)+'ms';
          const convMark = m.convertedFrom?.converted ? ' →' : '';
          div.innerHTML=`<div class="m-dot" style="background:${col};box-shadow:0 0 4px ${col}"></div>
            <div class="m-info"><div class="m-name">${escHtml(m.name)}${convMark}</div>
            <div class="m-sub">${escHtml(getMosqueHierarchyLine(m))}</div></div>
            <div class="m-diff ms-deviation ${statusClass}" style="color:${col}">${m.diff!==null?m.diff.toFixed(1)+'°':'—'}</div>`;
          div.onclick=()=>handleMosqueClick(m,'list');
          frag.appendChild(div);
        });
      });
  } else {
    sorted.forEach((m,i)=>{
      const col=m.status==='correct'?'#4ade80':m.status==='wrong'?'#f87171':'#fbbf24';
      const statusClass = m.status === 'correct' ? 'correct' : (m.status === 'wrong' ? 'deviated' : 'nodata');
      const div=document.createElement('div');
      div.className=`m-item ${statusClass}`;div.id='mi-'+getMosqueKey(m);
      div.style.animationDelay = Math.min(i*18, 300)+'ms';
      const convMark = m.convertedFrom?.converted ? ' →' : '';
      div.innerHTML=`<div class="m-dot" style="background:${col};box-shadow:0 0 4px ${col}"></div>
        <div class="m-info"><div class="m-name">${escHtml(m.name)}${convMark}</div>
        <div class="m-sub">Kıble:${m.qibla.toFixed(1)}°${m.axis!==null?' | Bina:'+m.axis.toFixed(1)+'°':''}</div></div>
        <div class="m-diff ms-deviation ${statusClass}" style="color:${col}">${m.diff!==null?m.diff.toFixed(1)+'°':'—'}</div>`;
      div.onclick=()=>handleMosqueClick(m,'list');
      frag.appendChild(div);
    });
  }
  el.innerHTML='';el.appendChild(frag);
}

function recompute(){
  if(!mosqueDB.size) return;
  mosqueDB.forEach(m=>applyAxisFusion(m));
  renderAll();
  if(heatVisible) refreshHeatmap();
  if(scoreCardVisible) updateScoreCard();
  // Re-render comparison with updated tolerance
  const overlay = document.getElementById('cmp-overlay');
  if(overlay && overlay.classList.contains('show')) renderCompare();
  // History: reset period cache so next enrichWithPeriod re-runs (tol change affects correct/wrong)
  if(typeof historyModeActive !== 'undefined' && historyModeActive) {
    renderHistoryModal();
  }
}

// ══════════════════════════════════════════════════════════════
//  HEATMAP (Adım 2)
// ══════════════════════════════════════════════════════════════
async function loadLeafletHeat() {
  if(window.L && L.heatLayer) return; // already loaded
  return new Promise((res,rej)=>{
    const s=document.createElement('script');
    s.src='https://unpkg.com/leaflet.heat@0.2.0/dist/leaflet-heat.js';
    s.onload=res; s.onerror=rej;
    document.head.appendChild(s);
  });
}

async function toggleHeatmap() {
  const btn = document.getElementById('btn-heat');
  if(heatVisible){
    // Turn off
    if(heatLayer){ try{map.removeLayer(heatLayer);}catch{} heatLayer=null; }
    heatVisible=false;
    btn.classList.remove('active');
    return;
  }
  // Turn on
  try {
    await loadLeafletHeat();
  } catch {
    toast(currentLang === 'en' ? 'Heatmap could not be loaded' : 'Isı haritası yüklenemedi',4000); return;
  }
  heatVisible=true;
  btn.classList.add('active');
  refreshHeatmap();
}

function refreshHeatmap(){
  if(!heatVisible || !window.L || !L.heatLayer) return;
  if(heatLayer){ try{map.removeLayer(heatLayer);}catch{} heatLayer=null; }

  const bounds = map.getBounds().pad(0.15);
  const points = [];

  [...mosqueDB.values()]
    .filter(m=>bounds.contains([m.lat,m.lng]) && m.diff!==null)
    .forEach(m=>{
      // Intensity: normalize diff to 0-1 range (0°=cool, 90°=hot)
      // We want to show WHERE sapma is concentrated — high diff = hot
      const intensity = Math.min(m.diff / 45, 1.0);
      points.push([m.lat, m.lng, intensity]);
    });

  if(!points.length) return;

  heatLayer = L.heatLayer(points, {
    radius: 35,
    blur: 25,
    maxZoom: 17,
    max: 1.0,
    gradient: {
      0.0: '#1a3a2a',   // very dark green (perfect)
      0.2: '#4ade80',   // green (good)
      0.4: '#fbbf24',   // amber (marginal)
      0.7: '#f87171',   // red (bad)
      1.0: '#dc2626'    // deep red (very bad)
    }
  }).addTo(map);
  heatLayer.bringToFront();
}

// Auto-refresh heatmap when map moves
// (wired into loadViewport → renderAll)

// ══════════════════════════════════════════════════════════════
//  SCORE CARD (Adım 2)
// ══════════════════════════════════════════════════════════════
function toggleScoreCard() {
  scoreCardVisible = !scoreCardVisible;
  const card = document.getElementById('score-card');
  const btn = document.getElementById('btn-score');
  card.classList.toggle('show', scoreCardVisible);
  btn.classList.toggle('active', scoreCardVisible);
  if(scoreCardVisible) updateScoreCard();
}

function updateScoreCard(){
  const bounds = map.getBounds().pad(0.1);
  const visible = [...mosqueDB.values()].filter(m=>bounds.contains([m.lat,m.lng]));
  const withData = visible.filter(m=>m.diff!==null);
  const correct = visible.filter(m=>m.status==='correct');
  const wrong   = visible.filter(m=>m.status==='wrong');
  const unknown = visible.filter(m=>m.status==='unknown');

  const total = withData.length;
  const pct = total > 0 ? Math.round((correct.length / total) * 100) : null;

  // City name
  document.getElementById('sc-city').textContent = currentCity;
  document.getElementById('sc-tol-val').textContent = tol+'°';

  // Percentage
  document.getElementById('sc-pct').textContent = pct !== null ? pct+'%' : '—';

  // Grade
  const gradeEl = document.getElementById('sc-grade');
  let grade='—', gradeClass='';
  if(pct!==null){
    if(pct>=85){grade='A — Mükemmel';gradeClass='A';}
    else if(pct>=65){grade='B — İyi';gradeClass='B';}
    else if(pct>=45){grade='C — Orta';gradeClass='C';}
    else{grade='D — Zayıf';gradeClass='D';}
  }
  gradeEl.textContent=grade;
  gradeEl.className='sc-grade'+(gradeClass?' '+gradeClass:'');

  // Stats
  document.getElementById('sc-ok').textContent  = correct.length;
  document.getElementById('sc-bad').textContent = wrong.length;
  document.getElementById('sc-unk').textContent = unknown.length;

  if(withData.length){
    const diffs = withData.map(m=>m.diff);
    const avg = diffs.reduce((a,b)=>a+b,0)/diffs.length;
    const maxD = Math.max(...diffs);
    const minD = Math.min(...diffs);
    document.getElementById('sc-avg').textContent = avg.toFixed(1)+'°';
    document.getElementById('sc-max').textContent = maxD.toFixed(1)+'°';
    document.getElementById('sc-min').textContent = minD.toFixed(1)+'°';

    // Best (smallest diff) and worst (largest diff) with data
    const sorted = [...withData].sort((a,b)=>a.diff-b.diff);
    document.getElementById('sc-best').textContent  = sorted[0].name+' ('+sorted[0].diff.toFixed(1)+'°)';
    document.getElementById('sc-worst').textContent = sorted[sorted.length-1].name+' ('+sorted[sorted.length-1].diff.toFixed(1)+'°)';
  } else {
    ['sc-avg','sc-max','sc-min','sc-best','sc-worst'].forEach(id=>document.getElementById(id).textContent='—');
  }

  // Donut chart (canvas)
  drawDonut(correct.length, wrong.length, unknown.length, pct);
}

function drawDonut(ok, bad, unk, pct){
  const canvas = document.getElementById('sc-donut');
  const ctx = canvas.getContext('2d');
  const cx=55, cy=55, r=44, inner=30;
  ctx.clearRect(0,0,110,110);

  const total = ok+bad+unk;
  if(!total){ 
    ctx.beginPath(); ctx.arc(cx,cy,r,0,Math.PI*2); 
    ctx.strokeStyle='#6a9ec9'; ctx.lineWidth=14; ctx.stroke(); 
    return; 
  }

  const slices = [
    { val:ok,  color:'#4ade80' },
    { val:bad, color:'#f87171' },
    { val:unk, color:'#fbbf24' }
  ].filter(s=>s.val>0);

  let angle = -Math.PI/2;
  for(const s of slices){
    const sweep = (s.val/total) * Math.PI*2;
    ctx.beginPath();
    ctx.moveTo(cx,cy);
    ctx.arc(cx,cy,r,angle,angle+sweep);
    ctx.closePath();
    ctx.fillStyle = s.color+'33'; // very subtle fill
    ctx.fill();
    // Arc stroke (thick ring)
    ctx.beginPath();
    ctx.arc(cx,cy,r-7, angle, angle+sweep);
    ctx.strokeStyle = s.color;
    ctx.lineWidth = 13;
    ctx.lineCap = 'butt';
    ctx.stroke();
    angle += sweep;
  }

  // Gap lines between slices
  ctx.strokeStyle='#164773';
  ctx.lineWidth=2;
  angle=-Math.PI/2;
  for(const s of slices){
    const sweep=(s.val/total)*Math.PI*2;
    ctx.beginPath();
    ctx.moveTo(cx+Math.cos(angle)*(r-14), cy+Math.sin(angle)*(r-14));
    ctx.lineTo(cx+Math.cos(angle)*r, cy+Math.sin(angle)*r);
    ctx.stroke();
    angle+=sweep;
  }
}

// ══════════════════════════════════════════════════════════════
//  MOSQUE SEARCH
// ══════════════════════════════════════════════════════════════
let mosqueFilter = '';        // active filter query
let msDropdownIdx = -1;       // keyboard navigation index
let cityDropdownIdx = -1;
let citySuggestController = null;
let citySuggestSeq = 0;
let msGeoProbePending = false;
let msGeoProbeAt = 0;
let msScopeViewportOnly = true;
let msRemoteLookupPending = false;
let msRemoteLookupKey = '';
const msRemoteLookupMissAt = new Map();
const LANDMARK_ALIAS_GROUPS = [
  { key:'sultanahmet', aliases:['sultanahmet camii','sultan ahmet camii','sultan ahmed mosque','blue mosque','the blue mosque','sultanahmet mosque'] },
  { key:'ayasofya', aliases:['ayasofya','ayasofya camii','hagia sophia','aya sofya'] },
  { key:'fatih', aliases:['fatih camii','fatih mosque','fatih mosque istanbul'] },
  { key:'suleymaniye', aliases:['suleymaniye camii','süleymaniye camii','suleymaniye mosque'] },
  { key:'eyup_sultan', aliases:['eyup sultan camii','eyüp sultan camii','eyup sultan mosque'] },
  { key:'selimiye_edirne', aliases:['selimiye camii edirne','selimiye mosque edirne','edirne selimiye'] },
  { key:'ulu_cami_bursa', aliases:['bursa ulu camii','ulu cami bursa','grand mosque of bursa'] },
  { key:'kocatepe', aliases:['kocatepe camii','kocatepe mosque'] },
  { key:'camlica', aliases:['camlica camii','çamlıca camii','buyuk camlica camii','büyük çamlıca camii'] },
  { key:'nabawi', aliases:['mescid-i nebevi','masjid an nabawi','al-masjid an-nabawi','prophets mosque','prophet mosque medina'] },
  { key:'aqsa', aliases:['mescid-i aksa','masjid al aqsa','al-aqsa mosque','aqsa mosque'] },
  { key:'hassan_ii', aliases:['hassan ii mosque','hassan 2 mosque','cami hassan ii'] },
  { key:'sheikh_zayed', aliases:['sheikh zayed grand mosque','sheikh zayed mosque','zayed grand mosque'] },
  { key:'badshahi', aliases:['badshahi mosque','badshahi masjid'] },
  { key:'faisal_islamabad', aliases:['faisal mosque','faisal masjid islamabad'] },
  { key:'istiqlal_jakarta', aliases:['istiqlal mosque','masjid istiqlal'] },
  { key:'putra', aliases:['putra mosque','masjid putra'] },
  { key:'national_malaysia', aliases:['national mosque malaysia','masjid negara'] },
  { key:'baiturrahman', aliases:['baiturrahman grand mosque','masjid raya baiturrahman'] },
  { key:'blue_mosque_yerevan', aliases:['blue mosque yerevan','gok jami yerevan','gök cami yerevan'] }
];
const LANDMARK_ALIAS_COMPILED = LANDMARK_ALIAS_GROUPS.map(g => ({
  key: g.key,
  aliasesNorm: [...new Set((g.aliases || []).map(a => normalize(trLower(a))).filter(Boolean))]
}));
const msRemoteMetaByRef = new Map();
const PLACE_SUGGEST_CACHE = new Map();

function uniqueNameList(arr) {
  const out = [];
  const seen = new Set();
  for (const raw of arr || []) {
    const v = String(raw || '').trim();
    if (!v) continue;
    const key = trLower(v);
    if (seen.has(key)) continue;
    seen.add(key);
    out.push(v);
  }
  return out;
}

function findAliasGroupsForQuery(qNorm) {
  if (!qNorm) return [];
  const out = new Set();
  for (const g of LANDMARK_ALIAS_COMPILED) {
    for (const a of g.aliasesNorm) {
      if (a === qNorm || a.startsWith(qNorm) || qNorm.startsWith(a) || a.includes(` ${qNorm}`) || qNorm.includes(` ${a}`)) {
        out.add(g.key);
        break;
      }
    }
  }
  return [...out];
}

function gatherMosqueNameVariants(m) {
  const tags = m?.tags || {};
  const wikipediaTitle = (typeof tags.wikipedia === 'string' && tags.wikipedia.includes(':'))
    ? tags.wikipedia.split(':').slice(1).join(':').replace(/_/g, ' ').trim()
    : '';
  const wdLabel = tags.wikidata ? wikidataLabelCache.get(String(tags.wikidata).toUpperCase()) : null;
  return uniqueNameList([
    m?.name, m?.nameTr, m?.nameAr,
    tags['name'], tags['name:tr'], tags['name:en'], tags['name:ar'],
    tags['official_name'], tags['short_name'], tags['alt_name'], tags['old_name'],
    tags['loc_name'], tags['int_name'], tags['operator'], wikipediaTitle, wdLabel
  ]);
}

function buildSearchIndexForMosque(m) {
  if (!m) return;
  const variants = gatherMosqueNameVariants(m);
  const namesLow = variants.map(v => trLower(v));
  const namesNorm = namesLow.map(v => normalize(v));
  const tokenSet = new Set();
  for (const n of namesLow) {
    const toks = n.split(/[^a-z0-9ığüşöçâêîû]+/i).filter(t => t.length > 1);
    for (const t of toks) {
      tokenSet.add(t);
      tokenSet.add(normalize(t));
    }
  }
  const aliasGroups = [];
  for (const g of LANDMARK_ALIAS_COMPILED) {
    const hit = g.aliasesNorm.some(alias =>
      namesNorm.some(n => n === alias || n.includes(alias) || (n.length >= 8 && alias.includes(n)))
    );
    if (hit) aliasGroups.push(g.key);
  }
  m.searchIndex = {
    variants,
    namesLow,
    namesNorm,
    tokens: [...tokenSet],
    aliasGroups
  };
}

function initMosqueSearch() {
  const input    = document.getElementById('mosque-search');
  const dropdown = document.getElementById('ms-dropdown');
  const clearBtn = document.getElementById('ms-clear');
  const scopeChk = document.getElementById('ms-scope-only');

  let debounceTimer = null;

  input.addEventListener('input', () => {
    const q = input.value; // don't trim yet — let user type spaces
    clearBtn.classList.toggle('show', q.length > 0);
    input.classList.toggle('has-value', q.length > 0);
    msDropdownIdx = -1;

    clearTimeout(debounceTimer);

    if (!q.trim()) {
      dropdown.classList.remove('show');
      if (mosqueFilter) { mosqueFilter = ''; applyMosqueFilter(''); }
      return;
    }

    // Debounce 80ms so rapid typing doesn't stutter
    debounceTimer = setTimeout(() => showMosqueDropdown(q.trim()), 80);
  });

  input.addEventListener('keydown', e => {
    if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
      e.preventDefault();
      e.stopPropagation();
      const items = dropdown.querySelectorAll('.ms-item');
      if (!items.length) return;
      if (e.key === 'ArrowDown') msDropdownIdx = Math.min(msDropdownIdx + 1, items.length - 1);
      else                        msDropdownIdx = Math.max(msDropdownIdx - 1, 0);
      items.forEach((el,i) => el.classList.toggle('focused', i === msDropdownIdx));
      if (items[msDropdownIdx]) items[msDropdownIdx].scrollIntoView({block:'nearest'});
    } else if (e.key === 'Enter') {
      e.preventDefault();
      e.stopPropagation();
      const items = dropdown.querySelectorAll('.ms-item');
      if (msDropdownIdx >= 0 && items[msDropdownIdx]) {
        items[msDropdownIdx].click();
      } else if (input.value.trim()) {
        applyMosqueFilter(input.value.trim());
        dropdown.classList.remove('show');
      }
    } else if (e.key === 'Escape') {
      e.stopPropagation();
      dropdown.classList.remove('show');
      input.blur();
    } else if (e.key === '/') {
      // Don't let global '/' shortcut steal focus when already in mosque-search
      e.stopPropagation();
    }
  });

  document.addEventListener('click', e => {
    if (!e.target.closest('#ms-wrap')) dropdown.classList.remove('show');
  });

  scopeChk?.addEventListener('change', () => {
    msScopeViewportOnly = !!scopeChk.checked;
    const q = input.value.trim();
    if (q) showMosqueDropdown(q);
    const cq = document.getElementById('city-input')?.value?.trim();
    if (cq) showCitySmartDropdown(cq);
  });
}

function initTopSmartSearch() {
  const input = document.getElementById('city-input');
  const dd = document.getElementById('city-smart-dd');
  if (!input || !dd) return;
  let t = null;
  input.addEventListener('input', () => {
    const q = input.value.trim();
    cityDropdownIdx = -1;
    clearTimeout(t);
    if (!q) { showCityFocusDropdown({ inputEl:input, dropdownEl:dd }); return; }
    t = setTimeout(() => showCitySmartDropdown(q, { inputEl:input, dropdownEl:dd }), 300);
  });
  input.addEventListener('focus', () => {
    const q = input.value.trim();
    if (!q) showCityFocusDropdown({ inputEl:input, dropdownEl:dd });
  });
  input.addEventListener('keydown', e => {
    if (!dd.classList.contains('show')) return;
    const items = dd.querySelectorAll('.ms-item');
    if (!items.length) return;
    if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
      e.preventDefault();
      if (e.key === 'ArrowDown') cityDropdownIdx = Math.min(cityDropdownIdx + 1, items.length - 1);
      else cityDropdownIdx = Math.max(cityDropdownIdx - 1, 0);
      items.forEach((el,i) => el.classList.toggle('focused', i === cityDropdownIdx));
      items[cityDropdownIdx]?.scrollIntoView({ block:'nearest' });
    } else if (e.key === 'Escape') {
      closeCitySmartDropdown();
    } else if (e.key === 'Enter') {
      const q = input.value.trim();
      if (!q) {
        e.preventDefault();
        if (cityDropdownIdx < 0) items[0]?.click();
        else items[cityDropdownIdx]?.click();
        return;
      }
      if (isLikelyMosqueQuery(q)) {
        e.preventDefault();
        cityDropdownIdx = -1;
        closeCitySmartDropdown();
        doSearch();
        return;
      }
      if (cityDropdownIdx < 0 && items.length === 1) {
        e.preventDefault();
        items[0]?.click();
        return;
      }
      if (cityDropdownIdx < 0) {
        const best = pickBestCitySuggestionFromDropdown(q, dd);
        if (best) {
          e.preventDefault();
          best.click();
          return;
        }
      }
      if (cityDropdownIdx >= 0) {
        e.preventDefault();
        items[cityDropdownIdx]?.click();
      }
    }
  });
  document.addEventListener('click', e => {
    if (!e.target.closest('.search-box') && !e.target.closest('.mob-bottom-bar') && !e.target.closest('.mob-search-row')) {
      closeCitySmartDropdown();
    }
  });
}

function initMobileSmartSearch() {
  const bindInput = (input, dd, submitFn) => {
    if (!input || !dd) return;
    let t = null;
    const onSelect = input.id === 'mob-city-input' ? () => closeMobDrawer() : null;
    input.addEventListener('input', () => {
      const q = input.value.trim();
      setCitySearchValue(q);
      cityDropdownIdx = -1;
      clearTimeout(t);
      if (!q) { showCityFocusDropdown({ inputEl:input, dropdownEl:dd, onSelect }); return; }
      t = setTimeout(() => showCitySmartDropdown(q, { inputEl:input, dropdownEl:dd, onSelect }), 300);
    });
    input.addEventListener('focus', () => {
      const q = input.value.trim();
      if (!q) showCityFocusDropdown({ inputEl:input, dropdownEl:dd, onSelect });
    });
    input.addEventListener('keydown', e => {
      const items = dd.querySelectorAll('.ms-item');
      if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
        if (!dd.classList.contains('show') || !items.length) return;
        e.preventDefault();
        if (e.key === 'ArrowDown') cityDropdownIdx = Math.min(cityDropdownIdx + 1, items.length - 1);
        else cityDropdownIdx = Math.max(cityDropdownIdx - 1, 0);
        items.forEach((el,i) => el.classList.toggle('focused', i === cityDropdownIdx));
        items[cityDropdownIdx]?.scrollIntoView({ block:'nearest' });
      } else if (e.key === 'Escape') {
        e.preventDefault();
        closeCitySmartDropdown();
        input.blur();
      } else if (e.key === 'Enter') {
        e.preventDefault();
        const q = input.value.trim();
        if (!dd.classList.contains('show') || !items.length) {
          if (q) {
            setCitySearchValue(q);
            submitFn();
          }
          return;
        }
        if (!q) {
          if (cityDropdownIdx < 0) items[0]?.click();
          else items[cityDropdownIdx]?.click();
          return;
        }
        if (isLikelyMosqueQuery(q)) {
          setCitySearchValue(q);
          closeCitySmartDropdown();
          submitFn();
          return;
        }
        if (cityDropdownIdx < 0 && items.length === 1) {
          items[0]?.click();
          return;
        }
        if (cityDropdownIdx < 0) {
          const best = pickBestCitySuggestionFromDropdown(q, dd);
          if (best) {
            best.click();
            return;
          }
        }
        if (cityDropdownIdx >= 0) items[cityDropdownIdx]?.click();
      }
    });
  };

  bindInput(document.getElementById('mob-quick-city'), document.getElementById('mob-city-smart-dd'), mobQuickSearch);
  bindInput(document.getElementById('mob-city-input'), document.getElementById('mob-drawer-city-smart-dd'), mobSearch);
}

function findMosqueByRef(osmType, osmId) {
  const t = normalizeOsmType(osmType);
  const id = String(osmId || '').replace(/\D/g,'');
  if (!id) return null;
  for (const m of mosqueDB.values()) {
    const mt = normalizeOsmType(m.osmType || 'way');
    if (mt === t && String(m.id) === id) return m;
  }
  return null;
}

function setCitySearchValue(v) {
  const val = String(v || '');
  const desktop = document.getElementById('city-input');
  const quick = document.getElementById('mob-quick-city');
  const drawer = document.getElementById('mob-city-input');
  if (desktop) desktop.value = val;
  if (quick) quick.value = val;
  if (drawer) drawer.value = val;
}

function selectCityHistoryEntry(rec) {
  if (!rec || !map) return;
  setCitySearchValue(rec.query || rec.title || '');
  closeCitySmartDropdown();
  if (rec.kind === 'mosque' && rec.osmId) {
    const m = findMosqueByRef(rec.osmType, rec.osmId);
    if (m) {
      selectMosque(m);
      return;
    }
  }
  if (Number.isFinite(rec.lat) && Number.isFinite(rec.lng)) {
    map.flyTo([rec.lat, rec.lng], rec.kind === 'mosque' ? Math.max(map.getZoom() || 15, 16) : 14, { duration:0.6 });
    map.once('moveend', () => scheduleViewportLoad(80));
    if (rec.kind !== 'mosque' && rec.bbox && rec.bbox.every(Number.isFinite)) {
      highlightPlaceBoundary(rec);
    }
    bumpCitySearchHistory(rec);
    return;
  }
  doSearch();
}

function showCityFocusDropdown(opts = {}) {
  const dd = opts.dropdownEl || document.getElementById('city-smart-dd');
  const onSelect = typeof opts.onSelect === 'function' ? opts.onSelect : null;
  if (!dd) return;
  syncMobileSearchDropdownAnchors();
  closeCitySmartDropdown(dd);
  cityDropdownIdx = -1;
  const history = citySearchHistory.slice(0, 8);
  const nearbyMosques = getVisibleMosques(0.1)
    .map(m => ({ m, rank:(computeMosqueProximityScore(m) + computeMosquePopularityScore(m)) }))
    .sort((a,b) => b.rank - a.rank)
    .slice(0, 4)
    .map(x => x.m);
  if (!history.length && !nearbyMosques.length) {
    dd.innerHTML = `<div class="ms-no-result">${currentLang === 'en' ? 'Your search history will appear here' : 'Arama geçmişiniz burada görünecek'}</div>`;
    dd.classList.add('show');
    return;
  }
  const frag = document.createDocumentFragment();
  if (history.length) {
    const hdr = document.createElement('div');
    hdr.className = 'ms-group-hdr';
    hdr.innerHTML = `<span class="ms-group-ic">H</span>Geçmiş Aramalar
      <button class="ms-group-act" type="button">Temizle</button>`;
    const clearBtn = hdr.querySelector('.ms-group-act');
    clearBtn?.addEventListener('click', (e) => {
      e.preventDefault();
      e.stopPropagation();
      clearCitySearchHistory();
      showCityFocusDropdown({ dropdownEl:dd });
    });
    frag.appendChild(hdr);
    history.forEach(rec => {
      const recKey = citySearchHistoryKey(rec);
      const div = document.createElement('div');
      div.className = 'ms-item';
      div.dataset.kind = rec.kind;
      div.dataset.group = 'history';
      div.innerHTML = `
        <div class="ms-item-dot" style="background:${rec.kind === 'mosque' ? '#4ade80' : '#60a5fa'}"></div>
        <div class="ms-item-info">
          <div class="ms-item-name"><span class="ms-item-ic">${rec.kind === 'mosque' ? 'M' : 'P'}</span>${escHtml(rec.title || rec.query)}</div>
          <div class="ms-item-sub">${escHtml(rec.subtitle || 'Son arama')}</div>
        </div>
        <div class="ms-item-diff" style="color:var(--gold)">${Math.max(1, rec.count || 1)}x</div>
        <button class="ms-item-del" type="button" title="${currentLang === 'en' ? 'Delete entry' : 'Kaydı sil'}" aria-label="${currentLang === 'en' ? 'Delete entry' : 'Kaydı sil'}">×</button>`;
      const delBtn = div.querySelector('.ms-item-del');
      delBtn?.addEventListener('click', (e) => {
        e.preventDefault();
        e.stopPropagation();
        removeCitySearchHistoryEntry(recKey);
        showCityFocusDropdown({ dropdownEl:dd });
      });
      div.onclick = () => {
        selectCityHistoryEntry(rec);
        if (onSelect) onSelect(rec);
      };
      frag.appendChild(div);
    });
  }
  if (nearbyMosques.length) {
    const hdr = document.createElement('div');
    hdr.className = 'ms-group-hdr';
    hdr.innerHTML = `<span class="ms-group-ic">N</span>${currentLang === 'en' ? 'Nearby Mosques on the Map' : 'Haritadaki Yakın Camiler'}`;
    frag.appendChild(hdr);
    nearbyMosques.forEach(m => {
      const dist = getUserDistanceLabel(m);
      const div = document.createElement('div');
      div.className = 'ms-item';
      div.dataset.kind = 'mosque';
      div.dataset.group = 'nearby';
      div.innerHTML = `
        <div class="ms-item-dot" style="background:#4ade80"></div>
        <div class="ms-item-info">
          <div class="ms-item-name"><span class="ms-item-ic">M</span>${escHtml(m.name)}</div>
          <div class="ms-item-sub">${escHtml(getMosqueHierarchyLine(m))}</div>
        </div>
        <div class="ms-item-diff" style="color:var(--gold)">${escHtml(dist || (currentLang === 'en' ? 'nearby' : 'yakın'))}</div>`;
      div.onclick = () => {
        selectMosque(m);
        if (onSelect) onSelect(m);
      };
      frag.appendChild(div);
    });
  }
  dd.innerHTML = '';
  dd.appendChild(frag);
  dd.classList.add('show');
}

function pickBestCitySuggestionFromDropdown(q, dd = null) {
  dd = dd || document.getElementById('city-smart-dd');
  if (!dd) return null;
  const items = [...dd.querySelectorAll('.ms-item')];
  if (!items.length) return null;
  if (items.length === 1) return items[0];
  const qLow = trLower(String(q || '').trim());
  const qNorm = normalize(qLow);
  const words = qNorm.split(/\s+/).filter(Boolean);
  let best = null;
  let bestScore = -1;
  for (const it of items) {
    const nameEl = it.querySelector('.ms-item-name');
    const name = trLower((nameEl?.textContent || '').trim());
    const norm = normalize(name);
    let s = 0;
    if (name === qLow) s += 220;
    else if (norm === qNorm) s += 200;
    else if (name.startsWith(qLow)) s += 160;
    else if (norm.startsWith(qNorm)) s += 145;
    else if (name.includes(qLow)) s += 120;
    else if (norm.includes(qNorm)) s += 95;
    const matchedWords = words.filter(w => norm.includes(w)).length;
    s += matchedWords * 20;
    if (it.dataset.kind === 'mosque') s += 16;
    if (it.dataset.group === 'history') s += 10;
    if (it.dataset.group === 'nearby') s += 6;
    if (s > bestScore) {
      bestScore = s;
      best = it;
    }
  }
  return bestScore >= 110 ? best : null;
}

// Scoring function for a single mosque against query
function msMosqueScore(m, qLow, qNorm, words) {
  if (!m.searchIndex) buildSearchIndexForMosque(m);
  const names = m.searchIndex?.namesLow || [trLower(m.name || '')];
  const namesNorm = m.searchIndex?.namesNorm || names.map(n => normalize(n));
  const tokenSet = new Set(m.searchIndex?.tokens || []);
  const mosqueAliasGroups = new Set(m.searchIndex?.aliasGroups || []);
  const queryAliasGroups = findAliasGroupsForQuery(qNorm);
  const genericWords = new Set(['cami','camii','mescit','mescid','mosque','masjid']);
  const normalizedWords = words.map(w => normalize(trLower(w || ''))).filter(Boolean);
  const strongWords = normalizedWords.filter(w => w.length > 1 && !genericWords.has(w));

  let best = 0;
  for (const n of names) {
    const nn = normalize(n);
    if      (n === qLow)                                       best = Math.max(best, 100);
    else if (n.startsWith(qLow))                               best = Math.max(best, 85);
    else if (n.split(/\s+/).some(w => w === qLow))             best = Math.max(best, 80);
    else if (n.split(/\s+/).some(w => w.startsWith(qLow)))     best = Math.max(best, 65);
    else if (n.includes(qLow))                                 best = Math.max(best, 50);
    else if (nn.includes(qNorm))                               best = Math.max(best, 35);
  }

  // Multi-word: all words must appear somewhere in any name
  if (best === 0 && words.length > 1) {
    const baseWords = strongWords.length ? strongWords : normalizedWords;
    const allMatch = baseWords.length && baseWords.every(w =>
      tokenSet.has(w) ||
      namesNorm.some(n => n.includes(w))
    );
    if (allMatch) best = 34;
    else {
      // Partial: at least one strong word must match; generic-only hits are ignored.
      const anyStrongMatch = strongWords.some(w =>
        tokenSet.has(w) || namesNorm.some(n => n.includes(w))
      );
      if (anyStrongMatch) {
        best = 14;
        const hasGenericHit = normalizedWords.some(w => genericWords.has(w));
        if (hasGenericHit) best += 8;
      }
    }
  }

  if (queryAliasGroups.length && mosqueAliasGroups.size) {
    const aliasHit = queryAliasGroups.some(g => mosqueAliasGroups.has(g));
    if (aliasHit) best = Math.max(best, 160);
  }
  if (best > 0 && mosqueAliasGroups.size) {
    best += Math.min(14, mosqueAliasGroups.size * 4);
  }

  return best;
}

function computeMosquePopularityScore(m) {
  const tags = m?.tags || {};
  let score = 0;
  const visitTraffic = getVisitTrafficCount(m);
  const aliasCount = Array.isArray(m?.searchIndex?.aliasGroups) ? m.searchIndex.aliasGroups.length : 0;
  if (aliasCount) score += Math.min(20, aliasCount * 6);
  if (typeof tags.wikipedia === 'string' && tags.wikipedia.trim()) score += 10;
  if (typeof tags.wikidata === 'string' && tags.wikidata.trim()) score += 12;
  if (typeof tags.historic === 'string' && tags.historic.trim()) score += 8;
  if (typeof tags.heritage === 'string' && tags.heritage.trim()) score += 8;
  if (trLower(tags.tourism || '') === 'attraction') score += 6;
  if (trLower(tags.place || '') === 'landmark') score += 6;
  if (!isPlaceholderMosqueName(m?.name) && !isGenericMosqueName(m?.name)) score += 4;
  if (visitTraffic > 0) {
    score += Math.min(36, Math.log10(visitTraffic + 1) * 18);
  }
  if (Number.isFinite(m?.popularityViews) && m.popularityViews > 0) {
    score += Math.min(44, Math.log10(m.popularityViews + 10) * 12);
  }
  return Math.min(84, score);
}

function getMosqueWikiTag(m) {
  const t = m?.tags || {};
  const wiki = String(t.wikipedia || '').trim();
  if (!wiki) return '';
  if (!wiki.includes(':')) return `tr:${wiki}`;
  return wiki;
}

function wikiPopularityCacheKey(wikiTag) {
  return `wiki:${wikiTag}`;
}

function getCachedWikiViews(wikiTag) {
  if (!wikiTag) return null;
  const key = wikiPopularityCacheKey(wikiTag);
  const cached = popularityCache.get(key);
  if (!cached) return null;
  const age = Date.now() - cached.ts;
  if (age > 1000 * 60 * 60 * 24 * 7) return null;
  return cached.views;
}

async function fetchWikiMonthlyViews(wikiTag) {
  const [langRaw, ...titleParts] = wikiTag.split(':');
  const lang = (langRaw || 'tr').trim().toLowerCase();
  const title = titleParts.join(':').trim();
  if (!title) return 0;
  const api = `https://${lang}.wikipedia.org/w/api.php?action=query&titles=${encodeURIComponent(title)}&prop=pageviews&format=json&origin=*`;
  const r = await fetch(api);
  if (!r.ok) return 0;
  const d = await r.json();
  const pages = d?.query?.pages || {};
  const page = Object.values(pages)[0];
  const pv = page?.pageviews || {};
  const vals = Object.values(pv).map(v => Number(v)).filter(Number.isFinite).slice(-30);
  return vals.reduce((s, v) => s + v, 0);
}

async function hydrateMosquePopularity(m) {
  const wikiTag = getMosqueWikiTag(m);
  if (!wikiTag) return 0;
  const cacheHit = getCachedWikiViews(wikiTag);
  if (cacheHit != null) {
    m.popularityViews = cacheHit;
    return cacheHit;
  }
  const key = wikiPopularityCacheKey(wikiTag);
  if (popularityInFlight.has(key)) return m.popularityViews || 0;
  popularityInFlight.add(key);
  try {
    const views = await fetchWikiMonthlyViews(wikiTag);
    if (Number.isFinite(views) && views >= 0) {
      popularityCache.set(key, { views: Math.round(views), ts: Date.now() });
      m.popularityViews = Math.round(views);
      savePopularityCache();
      return m.popularityViews;
    }
  } catch {}
  finally {
    popularityInFlight.delete(key);
  }
  return 0;
}

function queuePopularityHydration(candidates = [], rerender) {
  const list = [...new Set((candidates || []).map(x => x?.m || x).filter(Boolean))]
    .filter(m => getMosqueWikiTag(m))
    .slice(0, 8);
  if (!list.length) return;
  const before = new Map(list.map(m => [getMosqueKey(m), Number(m.popularityViews) || 0]));
  Promise.all(list.map(m => hydrateMosquePopularity(m))).then(() => {
    const changed = list.some(m => {
      const key = getMosqueKey(m);
      const prev = before.get(key) || 0;
      const now = Number(m.popularityViews) || 0;
      return now !== prev;
    });
    if (!changed) return;
    try { if (typeof rerender === 'function') rerender(); } catch {}
  }).catch(() => {});
}

function pickAddressAdmin(address = {}) {
  const city = String(
    address.city || address.town || address.municipality || address.county || address.state_district || ''
  ).trim();
  const province = String(
    address.state || address.province || address.region || address.county || ''
  ).trim();
  const country = String(address.country || '').trim();
  return { city, province, country };
}

function getMosqueAdminBucket(m) {
  const t = m?.tags || {};
  const meta = m?.searchMeta || {};
  const city = String(
    t['addr:city'] || t['addr:town'] || t['is_in:city'] || meta.city || ''
  ).trim();
  const province = String(
    t['addr:province'] || t['addr:state'] || t['is_in:state'] || meta.province || city || currentCity || ''
  ).trim();
  return { city, province, country: String(meta.country || '').trim() };
}

function getSearchProvinceLabel(m) {
  const admin = getMosqueAdminBucket(m);
  const raw = admin.province || admin.city || currentCity || 'Diğer';
  return String(raw).toLocaleUpperCase('tr-TR');
}

function computeMosqueProximityScore(m) {
  if (!userGeoState.enabled || !Number.isFinite(userGeoState.lat) || !Number.isFinite(userGeoState.lng)) return 0;
  const km = greatCircleKm(userGeoState.lat, userGeoState.lng, m.lat, m.lng);
  if (!Number.isFinite(km)) return 0;
  if (km <= 0.25) return 18;
  if (km <= 1) return 14;
  if (km <= 3) return 10;
  if (km <= 8) return 6;
  if (km <= 20) return 3;
  return 0;
}

function computeMosqueDistanceKm(m) {
  if (!userGeoState.enabled || !Number.isFinite(userGeoState.lat) || !Number.isFinite(userGeoState.lng)) return Infinity;
  const km = greatCircleKm(userGeoState.lat, userGeoState.lng, m.lat, m.lng);
  return Number.isFinite(km) ? km : Infinity;
}

function computeMosqueImportanceScore(m) {
  const imp = Number(m?.searchMeta?.importance);
  if (!Number.isFinite(imp) || imp <= 0) return 0;
  return Math.max(0, Math.min(24, imp * 28));
}

function msEditDistance(a, b) {
  const s = String(a || '');
  const t = String(b || '');
  if (!s) return t.length;
  if (!t) return s.length;
  const dp = Array.from({ length: s.length + 1 }, () => new Array(t.length + 1).fill(0));
  for (let i = 0; i <= s.length; i++) dp[i][0] = i;
  for (let j = 0; j <= t.length; j++) dp[0][j] = j;
  for (let i = 1; i <= s.length; i++) {
    for (let j = 1; j <= t.length; j++) {
      const c = s[i - 1] === t[j - 1] ? 0 : 1;
      dp[i][j] = Math.min(
        dp[i - 1][j] + 1,
        dp[i][j - 1] + 1,
        dp[i - 1][j - 1] + c
      );
    }
  }
  return dp[s.length][t.length];
}

function suggestClosestMosqueQuery(qNorm) {
  if (!qNorm || qNorm.length < 3 || !mosqueDB.size) return null;
  let best = null;
  let bestDist = Infinity;
  for (const m of mosqueDB.values()) {
    if (!m.searchIndex) buildSearchIndexForMosque(m);
    const names = m.searchIndex?.namesNorm || [];
    for (const n of names) {
      if (!n || n.length < 3) continue;
      const d = msEditDistance(qNorm, n);
      if (d < bestDist) {
        bestDist = d;
        best = m.name || n;
      }
      if (bestDist === 1) break;
    }
    if (bestDist === 1) break;
  }
  if (!best) return null;
  const maxAllowed = Math.max(1, Math.floor(qNorm.length * 0.34));
  return bestDist <= maxAllowed ? best : null;
}

function applySuggestedMosqueQuery(text) {
  const input = document.getElementById('mosque-search');
  if (!input) return;
  input.value = text;
  input.classList.add('has-value');
  document.getElementById('ms-clear')?.classList.add('show');
  showMosqueDropdown(text);
}

function rankMosqueCandidates(q, limit = 15, opts = {}) {
  const qLow  = trLower(q);
  const qNorm = normalize(qLow);
  const words = qLow.split(/\s+/).filter(w => w.length > 0);
  const strongWords = strongQueryWords(q);
  const ambiguousQuery = isAmbiguousMosqueQuery(q);
  const scopeViewportOnly = typeof opts.scopeViewportOnly === 'boolean' ? opts.scopeViewportOnly : msScopeViewportOnly;
  const bounds = map?.getBounds?.()?.pad?.(0.08) || null;
  const scored = [];
  for (const m of mosqueDB.values()) {
    const textScore = msMosqueScore(m, qLow, qNorm, words);
    if (textScore <= 0) continue;
    if (!m.searchIndex) buildSearchIndexForMosque(m);
    const namesNorm = m.searchIndex?.namesNorm || [normalize(trLower(m.name || ''))];
    if (strongWords.length >= 2) {
      const matchCount = strongWords.filter(w => namesNorm.some(n => n === w || n.includes(w))).length;
      if (matchCount === 0) continue;
      if (matchCount < strongWords.length && textScore < 45) continue;
    }
    const inView = bounds ? bounds.contains([m.lat, m.lng]) : false;
    const popScore = computeMosquePopularityScore(m);
    const proxScore = computeMosqueProximityScore(m);
    const impScore = computeMosqueImportanceScore(m);
    const proxWeight = ambiguousQuery ? 3.2 : 1;
    const viewportBonus = !bounds ? 0 : (inView ? (scopeViewportOnly ? 45 : 18) : (scopeViewportOnly ? -50 : 0));
    const rankScore = textScore + popScore + impScore + (proxScore * proxWeight) + viewportBonus;
    scored.push({ m, s:textScore, p:popScore, d:proxScore, imp:impScore, inView, rank:rankScore });
  }
  const ranked = scopeViewportOnly && bounds
    ? scored.filter(x => x.inView).sort((a,b) => b.rank - a.rank || b.s - a.s)
    : scored.sort((a,b) => b.rank - a.rank || (b.inView - a.inView) || (b.s - a.s));
  return { ranked: ranked.slice(0, limit), qLow, qNorm, words, bounds };
}

function strongQueryWords(query) {
  const generic = new Set(['cami','camii','mescit','mescid','mosque','masjid']);
  return normalize(trLower(query || ''))
    .split(/[^a-z0-9ığüşöçâêîû]+/i)
    .filter(w => w.length > 1 && !generic.has(w));
}

function isAmbiguousMosqueQuery(query) {
  if (!isLikelyMosqueQuery(query)) return false;
  const strong = strongQueryWords(query);
  return strong.length <= 1;
}

function isStrongSmartSelection(query, smart, aliasHints = []) {
  if (!query || !smart?.m) return false;
  if (aliasHints.length && smart.s >= 120) return true;
  if (smart.s < 80) return false;
  if (!smart.m.searchIndex) buildSearchIndexForMosque(smart.m);
  const namesNorm = smart.m.searchIndex?.namesNorm || [normalize(trLower(smart.m.name || ''))];
  const words = strongQueryWords(query);
  if (!words.length) return false;
  return words.every(w => namesNorm.some(n => n === w || n.includes(w)));
}

function toOsmType(v) {
  const t = trLower(String(v || '').trim());
  if (t === 'n' || t === 'node') return 'node';
  if (t === 'w' || t === 'way') return 'way';
  if (t === 'r' || t === 'relation') return 'relation';
  return null;
}

function isLikelyMosqueHit(it) {
  const cls = trLower(it?.class || '');
  const typ = trLower(it?.type || '');
  const disp = trLower(it?.display_name || '');
  const extr = it?.extratags || {};
  const rel = trLower(extr.religion || extr['building:religion'] || extr.denomination || '');
  if (rel && /(muslim|islam|sunni|shia|ibadi)/.test(rel)) return true;
  if (cls === 'amenity' && (typ === 'place_of_worship' || typ === 'mosque')) return true;
  if (cls === 'building' && typ === 'mosque') return true;
  return /\b(cami|camii|mosque|masjid|mescid|mescit|džamija|dzamija)\b/.test(disp);
}

function nominatimViewboxParams(bounds, bounded = true) {
  if (!bounds) return '';
  const left = bounds.getWest().toFixed(6);
  const top = bounds.getNorth().toFixed(6);
  const right = bounds.getEast().toFixed(6);
  const bottom = bounds.getSouth().toFixed(6);
  return `&viewbox=${left},${top},${right},${bottom}${bounded ? '&bounded=1' : ''}`;
}

function normalizeOsmType(raw) {
  const t = String(raw || '').trim().toLowerCase();
  if (t === 'n' || t === 'node') return 'node';
  if (t === 'w' || t === 'way') return 'way';
  if (t === 'r' || t === 'relation') return 'relation';
  return '';
}

function getSuggestCacheKey(q, bounds) {
  const b = bounds
    ? `${bounds.getSouth().toFixed(3)}:${bounds.getWest().toFixed(3)}:${bounds.getNorth().toFixed(3)}:${bounds.getEast().toFixed(3)}`
    : 'global';
  return `${normalize(trLower(q || ''))}|${b}`;
}

function inBoundsSafe(bounds, lat, lng) {
  if (!bounds || !Number.isFinite(lat) || !Number.isFinite(lng)) return false;
  try { return bounds.contains([lat, lng]); } catch { return false; }
}

function textScoreForSuggestion(query, label) {
  const q = normalize(trLower(query || ''));
  const l = normalize(trLower(label || ''));
  if (!q || !l) return 0;
  if (l === q) return 120;
  if (l.startsWith(q)) return 95;
  if (l.includes(` ${q}`)) return 70;
  if (l.includes(q)) return 48;
  return 0;
}

function computeSuggestionScore(item, query, bounds) {
  const text = textScoreForSuggestion(query, item.title || item.subtitle || '');
  const imp = Number.isFinite(item.importance) ? Math.max(0, Math.min(1, item.importance)) * 55 : 0;
  const vp = inBoundsSafe(bounds, item.lat, item.lng) ? 45 : 0;
  let prox = 0;
  if (userGeoState.enabled && Number.isFinite(userGeoState.lat) && Number.isFinite(userGeoState.lng)) {
    const km = greatCircleKm(userGeoState.lat, userGeoState.lng, item.lat, item.lng);
    if (Number.isFinite(km)) prox = Math.max(0, 42 - Math.min(42, km * 3.5));
  }
  const mosqueBoost = item.kind === 'mosque' ? 18 : 0;
  return text + imp + vp + prox + mosqueBoost;
}

async function fetchPhotonPlaceSuggestions(query, bounds, signal) {
  const center = map?.getCenter?.();
  const params = new URLSearchParams({
    q: query,
    limit: '10',
    lang: currentLang === 'en' ? 'en' : 'tr'
  });
  if (center && Number.isFinite(center.lat) && Number.isFinite(center.lng)) {
    params.set('lat', String(center.lat));
    params.set('lon', String(center.lng));
  }
  const url = `https://photon.komoot.io/api/?${params.toString()}`;
  const data = await limitedFetch(url, {}, {
    hostKey:'nominatim',
    minInterval:700,
    retries:1,
    timeoutMs:9000,
    backoffMs:500,
    signal
  }).then(r => r.ok ? r.json() : Promise.reject(new Error(`HTTP ${r.status}`)));
  const features = Array.isArray(data?.features) ? data.features : [];
  return features.map((f) => {
    const p = f?.properties || {};
    const coords = Array.isArray(f?.geometry?.coordinates) ? f.geometry.coordinates : [];
    const lng = Number(coords[0]);
    const lat = Number(coords[1]);
    if (!Number.isFinite(lat) || !Number.isFinite(lng)) return null;
    const name = String(p.name || p.street || p.city || p.state || '').trim();
    const city = String(p.city || p.county || p.district || '').trim();
    const state = String(p.state || '').trim();
    const country = String(p.country || '').trim();
    const osmType = normalizeOsmType(p.osm_type);
    const osmId = String(p.osm_id || '').replace(/\D/g,'');
    const kind = isLikelyMosqueQuery(name) || /(mosque|cami|mescid|mescit|masjid)/i.test(String(p.osm_value || '')) ? 'mosque' : 'place';
    return {
      source:'photon',
      lat, lng,
      title:name || city || state || country || 'Bilinmeyen',
      subtitle:[city, state, country].filter(Boolean).join(', '),
      importance:Number.isFinite(+p.importance) ? +p.importance : 0,
      kind,
      osmType,
      osmId,
      bbox:null
    };
  }).filter(Boolean);
}

async function fetchNominatimPlaceSuggestions(query, bounds, signal) {
  const vb = nominatimViewboxParams(bounds, false);
  const url = `https://nominatim.openstreetmap.org/search?format=jsonv2&limit=10&addressdetails=1&extratags=1&q=${encodeURIComponent(query)}${vb}`;
  const rows = await nominatimFetchJson(url, {'Accept-Language':'tr,en'}, { signal });
  return (rows || []).map((r) => {
    const lat = Number(r.lat), lng = Number(r.lon);
    if (!Number.isFinite(lat) || !Number.isFinite(lng)) return null;
    const parts = String(r.display_name || '').split(',');
    const title = String(parts[0] || r.name || '').trim() || 'Bilinmeyen';
    const subtitle = parts.slice(1,4).map(s => s.trim()).filter(Boolean).join(', ');
    const bbox = Array.isArray(r.boundingbox) && r.boundingbox.length === 4
      ? [Number(r.boundingbox[0]), Number(r.boundingbox[1]), Number(r.boundingbox[2]), Number(r.boundingbox[3])]
      : null;
    const osmType = normalizeOsmType(r.osm_type);
    const osmId = String(r.osm_id || '').replace(/\D/g,'');
    const kind = isLikelyMosqueHit(r) ? 'mosque' : 'place';
    return {
      source:'nominatim',
      lat, lng,
      title,
      subtitle,
      importance:Number.isFinite(+r.importance) ? +r.importance : 0,
      kind,
      osmType,
      osmId,
      bbox
    };
  }).filter(Boolean);
}

async function fetchPlaceSuggestions(query, bounds, signal) {
  const key = getSuggestCacheKey(query, bounds);
  const cached = PLACE_SUGGEST_CACHE.get(key);
  if (cached && (Date.now() - cached.ts) < 45000) return cached.items;
  let photon = [];
  let nom = [];
  try { photon = await fetchPhotonPlaceSuggestions(query, bounds, signal); } catch {}
  try { nom = await fetchNominatimPlaceSuggestions(query, bounds, signal); } catch {}
  const merged = [...photon, ...nom];
  const dedupe = new Map();
  for (const it of merged) {
    const k = it.osmType && it.osmId
      ? `${it.osmType}:${it.osmId}`
      : `${normalize(trLower(it.title))}:${it.lat.toFixed(4)}:${it.lng.toFixed(4)}`;
    if (!dedupe.has(k)) dedupe.set(k, it);
  }
  const out = [...dedupe.values()]
    .map(it => ({ ...it, score:computeSuggestionScore(it, query, bounds) }))
    .sort((a,b) => b.score - a.score)
    .slice(0, 12);
  PLACE_SUGGEST_CACHE.set(key, { ts:Date.now(), items:out });
  return out;
}

async function fetchNominatimMosqueRefs(query, bounds, bounded = true, limit = 12) {
  const vb = nominatimViewboxParams(bounds, bounded);
  const url = `https://nominatim.openstreetmap.org/search?format=jsonv2&limit=${limit}&addressdetails=1&extratags=1&q=${encodeURIComponent(query)}${vb}`;
  const data = await nominatimFetchJson(url, {'Accept-Language':'tr,en'});
  const refs = [];
  for (const it of (data || [])) {
    if (!isLikelyMosqueHit(it)) continue;
    const osmType = toOsmType(it.osm_type);
    const id = String(it.osm_id || '').replace(/\D/g, '');
    if (!osmType || !id) continue;
    const admin = pickAddressAdmin(it.address || {});
    refs.push({
      osmType,
      id,
      city: admin.city,
      province: admin.province,
      country: admin.country,
      displayName: it.display_name || '',
      importance: Number.isFinite(+it.importance) ? +it.importance : 0
    });
  }
  return refs;
}

async function fetchByOsmRefs(refs) {
  const groups = { node:[], way:[], relation:[] };
  for (const r of refs || []) {
    if (!r?.osmType || !r?.id) continue;
    groups[r.osmType]?.push(String(r.id));
  }
  const uniq = t => [...new Set(groups[t])].slice(0, 40);
  const nodes = uniq('node');
  const ways = uniq('way');
  const rels = uniq('relation');
  if (!nodes.length && !ways.length && !rels.length) return [];
  const parts = [];
  if (nodes.length) parts.push(`node(id:${nodes.join(',')});`);
  if (ways.length) parts.push(`way(id:${ways.join(',')});`);
  if (rels.length) parts.push(`relation(id:${rels.join(',')});`);
  const q = `[out:json][timeout:45];(${parts.join('')});out body geom tags center;`;
  return fetchOverpassQuery(q);
}

async function triggerRemoteMosqueLookup(query, qNorm, bounds, opts = {}) {
  if (!query || !qNorm || qNorm.length < 3) return 0;
  if (msRemoteLookupPending && msRemoteLookupKey === qNorm) return 0;
  const missAt = msRemoteLookupMissAt.get(qNorm);
  if (missAt && Date.now() - missAt < 120000) return 0;
  msRemoteLookupPending = true;
  msRemoteLookupKey = qNorm;
  try {
    const refsMap = new Map();
    const boundedRefs = await fetchNominatimMosqueRefs(query, bounds, true, 16).catch(() => []);
    boundedRefs.forEach(r => refsMap.set(`${r.osmType}:${r.id}`, r));

    if (!refsMap.size || !msScopeViewportOnly || opts.preferGlobal) {
      const globalQueries = [...new Set([
        query,
        `${query} camii`,
        `${query} cami`,
        `${query} mosque`,
        `${query} masjid`
      ])];
      for (const gq of globalQueries) {
        const globalRefs = await fetchNominatimMosqueRefs(gq, null, false, 14).catch(() => []);
        globalRefs.forEach(r => refsMap.set(`${r.osmType}:${r.id}`, r));
      }
    }

    if (refsMap.size) {
      refsMap.forEach((r, key) => {
        msRemoteMetaByRef.set(key, {
          city:r.city || '',
          province:r.province || '',
          country:r.country || '',
          displayName:r.displayName || '',
          importance:Number.isFinite(r.importance) ? r.importance : 0
        });
      });
    }

    const elements = refsMap.size ? await fetchByOsmRefs([...refsMap.values()]) : [];
    let added = processElements(elements);
    if (added === 0) {
      const qids = await fetchWikidataQidsByQuery(query, 4);
      for (const qid of qids) {
        const wdEls = await fetchByWikidataQid(qid).catch(() => []);
        added += processElements(wdEls || []);
      }
    }
    if (!added) msRemoteLookupMissAt.set(qNorm, Date.now());
    return added;
  } catch {
    return 0;
  } finally {
    msRemoteLookupPending = false;
    msRemoteLookupKey = '';
  }
}

function getMosqueHierarchyLine(m) {
  const t = m?.tags || {};
  const admin = getMosqueAdminBucket(m);
  const n1 = t['addr:suburb'] || t['addr:neighbourhood'] || t['addr:quarter'] || t['addr:hamlet'] || t['addr:village'] || t['addr:city_district'] || '';
  const n2 = t['addr:district'] || t['addr:township'] || '';
  const n3 = admin.city || '';
  const n4 = admin.province || '';
  const n5 = admin.country || '';
  const parts = [n1, n2, n3, n4, n5].map(x => String(x || '').trim()).filter(Boolean);
  if (parts.length) return parts.join(', ');
  return 'Mahalle / ilçe / şehir bilgisi yok';
}

function getUserDistanceLabel(m) {
  if (!userGeoState.enabled || !Number.isFinite(userGeoState.lat) || !Number.isFinite(userGeoState.lng)) return '';
  const km = greatCircleKm(userGeoState.lat, userGeoState.lng, m.lat, m.lng);
  if (!Number.isFinite(km)) return '';
  if (km < 1) return `${Math.max(50, Math.round(km * 1000))} m`;
  return `${km.toFixed(km < 10 ? 1 : 0)} km`;
}

function buildSearchResultGroups(ranked = [], q = '') {
  const src = [...(ranked || [])];
  if (!src.length) return [];
  const used = new Set();
  const groups = [];

  const history = src
    .map(x => ({ ...x, visit:getVisitTrafficRecord(x.m) }))
    .filter(x => x.visit && x.visit.count > 0)
    .sort((a,b) => (b.visit.ts - a.visit.ts) || (b.visit.count - a.visit.count) || (b.rank - a.rank))
    .slice(0, 6);
  if (history.length) {
    history.forEach(x => used.add(getMosqueKey(x.m)));
    groups.push({ title: currentLang === 'en' ? 'Recent Searches and Analyses' : 'Geçmiş Aramalar ve Analizler', items:history });
  }

  if (userGeoState.enabled && Number.isFinite(userGeoState.lat) && Number.isFinite(userGeoState.lng)) {
    const nearby = src
      .filter(x => !used.has(getMosqueKey(x.m)))
      .map(x => ({ ...x, km:computeMosqueDistanceKm(x.m) }))
      .filter(x => Number.isFinite(x.km))
      .sort((a,b) => a.km - b.km || b.rank - a.rank)
      .slice(0, 3);
    if (nearby.length) {
      nearby.forEach(x => used.add(getMosqueKey(x.m)));
      groups.push({ title: currentLang === 'en' ? 'Nearby Results' : 'Yakınınızdakiler', items:nearby });
    }
  }

  const global = src.filter(x => !used.has(getMosqueKey(x.m)));
  if (global.length) groups.push({ title: currentLang === 'en' ? 'Global Results' : 'Küresel Sonuçlar', items:global });
  return groups;
}

async function probeUserGeoForSearch(currentQuery) {
  if (msGeoProbePending) return;
  if (!navigator.geolocation) return;
  if (Date.now() - msGeoProbeAt < 45000) return;
  msGeoProbePending = true;
  try {
    if (navigator.permissions?.query) {
      const perm = await navigator.permissions.query({ name:'geolocation' });
      if (perm.state !== 'granted') return;
    } else if (!userGeoState.enabled) {
      return;
    }
    const pos = await getCurrentPositionAsync({ enableHighAccuracy:false, timeout:4500, maximumAge:300000 });
    setUserGeoState(pos.coords.latitude, pos.coords.longitude, true);
    const inputVal = document.getElementById('mosque-search')?.value?.trim();
    if (inputVal && inputVal === currentQuery) showMosqueDropdown(inputVal);
  } catch {
    // Silent fail: dropdown should continue without distance.
  } finally {
    msGeoProbeAt = Date.now();
    msGeoProbePending = false;
  }
}

function showMosqueDropdown(q) {
  const dropdown = document.getElementById('ms-dropdown');
  probeUserGeoForSearch(q);

  if (!mosqueDB || !mosqueDB.size) {
    dropdown.innerHTML = `<div class="ms-no-result">${currentLang === 'en' ? 'No data loaded yet — search for a city' : 'Henüz veri yüklenmedi — bir şehir arayın'}</div>`;
    dropdown.classList.add('show');
    return;
  }

  const { ranked, qNorm, bounds } = rankMosqueCandidates(q, 24);
  const top = ranked;
  const ambiguousQuery = isAmbiguousMosqueQuery(q);
  queuePopularityHydration(top, () => {
    const qNow = document.getElementById('mosque-search')?.value?.trim();
    if (qNow === q) showMosqueDropdown(q);
  });
  if (ambiguousQuery && top.length > 0 && top.length < 18 && !msRemoteLookupPending) {
    triggerRemoteMosqueLookup(q, qNorm, bounds, { preferGlobal:true }).then(added => {
      const cur = document.getElementById('mosque-search')?.value?.trim();
      if (cur === q && added > 0) showMosqueDropdown(q);
    }).catch(() => {});
  }

  if (!top.length) {
    const scopeMsg = msScopeViewportOnly ? ' (mevcut harita alanında)' : '';
    const alt = suggestClosestMosqueQuery(qNorm);
    dropdown.innerHTML = `<div class="ms-no-result">"${escHtml(q)}" için sonuç bulunamadı${scopeMsg}${
      alt ? `<br><button class="ms-suggest-btn" onclick="applySuggestedMosqueQuery('${escHtml(alt).replace(/'/g, '&#39;')}')">Bunu mu demek istediniz: ${escHtml(alt)}?</button>` : ''
    }<br><span style="opacity:.75">Dış kaynakta aranıyor...</span></div>`;
    dropdown.classList.add('show');
    triggerRemoteMosqueLookup(q, qNorm, bounds, { preferGlobal: !msScopeViewportOnly }).then(added => {
      const current = document.getElementById('mosque-search')?.value?.trim();
      if (current !== q) return;
      if (added > 0) {
        showMosqueDropdown(q);
        return;
      }
      const scopeMsg2 = msScopeViewportOnly ? ' (mevcut harita alanında)' : '';
      const alt2 = suggestClosestMosqueQuery(qNorm);
      dropdown.innerHTML = `<div class="ms-no-result">"${escHtml(q)}" için sonuç bulunamadı${scopeMsg2}${
        alt2 ? `<br><button class="ms-suggest-btn" onclick="applySuggestedMosqueQuery('${escHtml(alt2).replace(/'/g, '&#39;')}')">Bunu mu demek istediniz: ${escHtml(alt2)}?</button>` : ''
      }</div>`;
      dropdown.classList.add('show');
    });
    return;
  }

  const frag = document.createDocumentFragment();
  const groups = buildSearchResultGroups(top, q);
  for (const group of groups) {
    const hdr = document.createElement('div');
    hdr.className = 'ms-group-hdr';
    hdr.textContent = group.title;
    frag.appendChild(hdr);
    group.items.sort((a,b) => b.rank - a.rank || b.p - a.p || b.s - a.s);
    group.items.forEach(({m, p, d, inView}) => {
      const col = m.status==='correct'?'#4ade80':m.status==='wrong'?'#f87171':'#fbbf24';
      const addressLine = getMosqueHierarchyLine(m);
      const userDistance = getUserDistanceLabel(m);
      const rightBadge = userDistance ? `${userDistance} yakınınızda` : (m.diff!==null ? m.diff.toFixed(1)+'°' : '—');
      const badges = [];
      if (p >= 14) badges.push(`<span class="ms-badge pop">${currentLang === 'en' ? 'Popular' : 'Popüler'}</span>`);
      if (d >= 10) badges.push(`<span class="ms-badge near">${currentLang === 'en' ? 'Nearby' : 'Yakında'}</span>`);
      if (inView) badges.push(`<span class="ms-badge view">${currentLang === 'en' ? 'In this area' : 'Bu bölgede'}</span>`);
      if (/Recent Searches and Analyses|Geçmiş Aramalar ve Analizler/.test(group.title)) badges.push(`<span class="ms-badge near">${currentLang === 'en' ? 'Recent' : 'Geçmiş'}</span>`);
      const div = document.createElement('div');
      div.className = 'ms-item';
      div.innerHTML = `
        <div class="ms-item-dot" style="background:${col};box-shadow:0 0 4px ${col}"></div>
        <div class="ms-item-info">
          <div class="ms-item-name">${highlightMatch(m.name, q)}</div>
          <div class="ms-item-sub">${escHtml(addressLine)}</div>
          ${badges.length ? `<div class="ms-badges">${badges.join('')}</div>` : ''}
          <div class="ms-item-sub meta">Kıble:${m.qibla.toFixed(1)}°${m.diff!==null?' | '+m.diff.toFixed(1)+'° sapma':''}</div>
        </div>
        <div class="ms-item-diff" style="color:${userDistance ? 'var(--gold)' : col}">${escHtml(rightBadge)}</div>`;
      div.onclick = () => selectMosque(m);
      frag.appendChild(div);
    });
  }

  // "Filter all" footer
  const total = ranked.length;
  if (total > 0) {
    const footer = document.createElement('div');
    footer.style.cssText = 'padding:7px 12px;font-size:10px;color:var(--muted);cursor:pointer;border-top:1px solid var(--border);text-align:center;';
    footer.textContent = `"${q}" — ${total} sonuç — tümünü listede filtrele →`;
    footer.onmouseenter = () => footer.style.color = 'var(--gold)';
    footer.onmouseleave = () => footer.style.color = 'var(--muted)';
    footer.onclick = () => { applyMosqueFilter(q); dropdown.classList.remove('show'); };
    frag.appendChild(footer);
  }

  dropdown.innerHTML = '';
  dropdown.appendChild(frag);
  dropdown.classList.add('show');
}

function closeCitySmartDropdown(activeDropdown = null) {
  const list = [
    document.getElementById('city-smart-dd'),
    document.getElementById('mob-city-smart-dd'),
    document.getElementById('mob-drawer-city-smart-dd')
  ].filter(Boolean);
  if (!list.length) return;
  list.forEach(dd => {
    if (activeDropdown && dd === activeDropdown) return;
    dd.classList.remove('show');
  });
  cityDropdownIdx = -1;
  if (citySuggestController) {
    try { citySuggestController.abort(); } catch {}
    citySuggestController = null;
  }
}

function clearPlaceBoundaryHighlight() {
  if (!placeBoundaryLayer || !map) return;
  try { map.removeLayer(placeBoundaryLayer); } catch {}
  placeBoundaryLayer = null;
}

function osmTypeToNominatimToken(osmType) {
  const t = normalizeOsmType(osmType);
  if (t === 'node') return 'N';
  if (t === 'way') return 'W';
  if (t === 'relation') return 'R';
  return '';
}

async function highlightPlaceBoundary(item) {
  if (!map || !item || item.kind === 'mosque') { clearPlaceBoundaryHighlight(); return; }
  clearPlaceBoundaryHighlight();
  const token = osmTypeToNominatimToken(item.osmType);
  const id = String(item.osmId || '').replace(/\D/g, '');
  if (!token || !id) return;
  try {
    const url = `https://nominatim.openstreetmap.org/lookup?format=jsonv2&polygon_geojson=1&osm_ids=${token}${id}`;
    const rows = await nominatimFetchJson(url, {'Accept-Language':'tr,en'});
    const geo = rows?.[0]?.geojson;
    if (!geo) return;
    placeBoundaryLayer = L.geoJSON(geo, {
      style: {
        color: '#c9a84c',
        weight: 2,
        opacity: 0.9,
        fillColor: '#c9a84c',
        fillOpacity: 0.08
      }
    }).addTo(map);
    try {
      const b = placeBoundaryLayer.getBounds?.();
      if (b?.isValid?.()) map.fitBounds(b.pad(0.12));
    } catch {}
  } catch {}
}

function selectPlaceSuggestion(item) {
  if (!item || !map) return;
  setCitySearchValue(item.title || '');
  bumpCitySearchHistory({
    query: item.title || '',
    title: item.title || '',
    subtitle: item.subtitle || '',
    kind: item.kind || 'place',
    lat: item.lat,
    lng: item.lng,
    osmType: item.osmType,
    osmId: item.osmId,
    bbox: item.bbox
  });
  closeCitySmartDropdown();
  const isMosque = item.kind === 'mosque';
  const zoom = isMosque ? 17 : 14;
  if (Array.isArray(item.bbox) && item.bbox.length === 4 && item.bbox.every(Number.isFinite) && !isMosque) {
    const s = item.bbox[0], n = item.bbox[1], w = item.bbox[2], e = item.bbox[3];
    if (Math.abs(n - s) > 0.001 && Math.abs(e - w) > 0.001) map.fitBounds([[s, w], [n, e]]);
    else map.flyTo([item.lat, item.lng], zoom, { duration:0.6 });
  } else {
    map.flyTo([item.lat, item.lng], zoom, { duration:0.6 });
  }
  map.once('moveend', () => scheduleViewportLoad(80));
  if (isMosque) {
    clearPlaceBoundaryHighlight();
    const q = item.title || document.getElementById('city-input').value.trim();
    if (q) {
      document.getElementById('mosque-search').value = q;
      document.getElementById('mosque-search').classList.add('has-value');
      document.getElementById('ms-clear').classList.add('show');
      applyMosqueFilter(q);
    }
  } else {
    highlightPlaceBoundary(item);
  }
}

function citySuggestionGroupId(title = '') {
  const t = trLower(title);
  if (t.includes('geçmiş')) return 'history';
  if (t.includes('yakın')) return 'nearby';
  return 'global';
}

function citySuggestionIcon(kind = '', groupId = 'global') {
  if (groupId === 'history') return 'H';
  if (kind === 'mosque') return 'M';
  return 'P';
}

async function showCitySmartDropdown(q, opts = {}) {
  const dd = opts.dropdownEl || document.getElementById('city-smart-dd');
  const inputEl = opts.inputEl || document.getElementById('city-input');
  const onSelect = typeof opts.onSelect === 'function' ? opts.onSelect : null;
  if (!dd) return;
  syncMobileSearchDropdownAnchors();
  closeCitySmartDropdown(dd);
  if (!q || q.length < 2) { closeCitySmartDropdown(); return; }
  if (isLikelyMosqueQuery(q) && !mosqueDB.size) {
    dd.innerHTML = `<div class="ms-no-result">${currentLang === 'en' ? 'Load map data first' : 'Önce haritadan veri yüklenmeli'}</div>`;
    dd.classList.add('show');
    return;
  }
  if (!isLikelyMosqueQuery(q)) {
    if (citySuggestController) {
      try { citySuggestController.abort(); } catch {}
    }
    citySuggestController = new AbortController();
    const seq = ++citySuggestSeq;
    const signal = citySuggestController.signal;
    const bounds = map?.getBounds?.()?.pad?.(0.08) || null;
    dd.innerHTML = `<div class="ms-no-result">${currentLang === 'en' ? `"${escHtml(q)}" is being searched...` : `"${escHtml(q)}" aranıyor...`}</div>`;
    dd.classList.add('show');
    let items = [];
    try {
      items = await fetchPlaceSuggestions(q, bounds, signal);
    } catch (err) {
      if (err?.name === 'AbortError') return;
    }
    if (seq !== citySuggestSeq) return;
    if (!items.length) {
      dd.innerHTML = `<div class="ms-no-result">${currentLang === 'en' ? `No suggestions for "${escHtml(q)}"` : `"${escHtml(q)}" için öneri yok`}</div>`;
      dd.classList.add('show');
      return;
    }
    const frag = document.createDocumentFragment();
    const recents = [];
    const nearby = [];
    const global = [];
    for (const it of items) {
      const dist = computeMosqueDistanceKm(it);
      const rec = { ...it, dist };
      const localHist = it.osmType && it.osmId
        ? getVisitTrafficRecord({ osmType:it.osmType, id:it.osmId })
        : null;
      if (localHist && localHist.count > 0) recents.push(rec);
      else if (Number.isFinite(dist) && dist < 8) nearby.push(rec);
      else global.push(rec);
    }
    const groups = [
      { title: currentLang === 'en' ? 'Recent Searches and Analyses' : 'Geçmiş Aramalar ve Analizler', items:recents.slice(0,4) },
      { title: currentLang === 'en' ? 'Nearby Results' : 'Yakınınızdakiler', items:nearby.slice(0,4) },
      { title: currentLang === 'en' ? 'Global Results' : 'Küresel Sonuçlar', items:global.slice(0,8) }
    ].filter(g => g.items.length);
    groups.forEach((g) => {
      const groupId = citySuggestionGroupId(g.title);
      const hdr = document.createElement('div');
      hdr.className = 'ms-group-hdr';
      hdr.innerHTML = `<span class="ms-group-ic">${groupId === 'history' ? 'H' : groupId === 'nearby' ? 'N' : 'G'}</span>${escHtml(g.title)}`;
      frag.appendChild(hdr);
      g.items.forEach((it) => {
        const rightBadge = Number.isFinite(it.dist) ? `${getUserDistanceLabel(it)} ${currentLang === 'en' ? 'away' : 'yakınınızda'}` : '—';
        const dotCol = it.kind === 'mosque' ? '#4ade80' : '#60a5fa';
        const icon = citySuggestionIcon(it.kind, groupId);
        const div = document.createElement('div');
        div.className = 'ms-item';
        div.dataset.kind = it.kind || 'place';
        div.dataset.group = groupId;
        div.innerHTML = `
          <div class="ms-item-dot" style="background:${dotCol};box-shadow:0 0 4px ${dotCol}"></div>
          <div class="ms-item-info">
            <div class="ms-item-name"><span class="ms-item-ic">${icon}</span>${highlightMatch(it.title, q)}</div>
            <div class="ms-item-sub">${escHtml(it.subtitle || '')}</div>
          </div>
          <div class="ms-item-diff" style="color:var(--gold)">${escHtml(rightBadge)}</div>`;
        div.onclick = () => {
          selectPlaceSuggestion(it);
          if (onSelect) onSelect(it);
        };
        frag.appendChild(div);
      });
    });
    dd.innerHTML = '';
    dd.appendChild(frag);
    dd.classList.add('show');
    return;
  }
  const { ranked, qNorm, bounds } = rankMosqueCandidates(q, 24, { scopeViewportOnly:false });
  queuePopularityHydration(ranked, () => {
    const cur = inputEl?.value?.trim();
    if (cur === q) showCitySmartDropdown(q, { inputEl, dropdownEl:dd, onSelect });
  });
  if (!ranked.length) {
    dd.innerHTML = `<div class="ms-no-result">${currentLang === 'en' ? `No suggestions for "${escHtml(q)}"` : `"${escHtml(q)}" için öneri yok`}</div>`;
    dd.classList.add('show');
    triggerRemoteMosqueLookup(q, qNorm, bounds, { preferGlobal:true }).then(added => {
      const cur = inputEl?.value?.trim();
      if (cur !== q || added <= 0) return;
      showCitySmartDropdown(q, { inputEl, dropdownEl:dd, onSelect });
    });
    return;
  }
  const frag = document.createDocumentFragment();
  const groups = buildSearchResultGroups(ranked, q);
  for (const group of groups) {
    const groupId = citySuggestionGroupId(group.title);
    const hdr = document.createElement('div');
    hdr.className = 'ms-group-hdr';
    hdr.innerHTML = `<span class="ms-group-ic">${groupId === 'history' ? 'H' : groupId === 'nearby' ? 'N' : 'G'}</span>${escHtml(group.title)}`;
    frag.appendChild(hdr);
    group.items.sort((a,b) => b.rank - a.rank || b.p - a.p || b.s - a.s);
    group.items.forEach(({m, p, d, inView}) => {
      const col = m.status==='correct'?'#4ade80':m.status==='wrong'?'#f87171':'#fbbf24';
      const addressLine = getMosqueHierarchyLine(m);
      const userDistance = getUserDistanceLabel(m);
      const rightBadge = userDistance ? `${userDistance} yakınınızda` : (m.diff!==null ? m.diff.toFixed(1)+'°' : '—');
      const badges = [];
      if (p >= 14) badges.push(`<span class="ms-badge pop">${currentLang === 'en' ? 'Popular' : 'Popüler'}</span>`);
      if (d >= 10) badges.push(`<span class="ms-badge near">${currentLang === 'en' ? 'Nearby' : 'Yakında'}</span>`);
      if (inView) badges.push(`<span class="ms-badge view">${currentLang === 'en' ? 'In this area' : 'Bu bölgede'}</span>`);
      if (/Recent Searches and Analyses|Geçmiş Aramalar ve Analizler/.test(group.title)) badges.push(`<span class="ms-badge near">${currentLang === 'en' ? 'Recent' : 'Geçmiş'}</span>`);
      const div = document.createElement('div');
      div.className = 'ms-item';
      div.dataset.kind = 'mosque';
      div.dataset.group = groupId;
      div.innerHTML = `
        <div class="ms-item-dot" style="background:${col};box-shadow:0 0 4px ${col}"></div>
        <div class="ms-item-info">
          <div class="ms-item-name"><span class="ms-item-ic">M</span>${highlightMatch(m.name, q)}</div>
          <div class="ms-item-sub">${escHtml(addressLine)}</div>
          ${badges.length ? `<div class="ms-badges">${badges.join('')}</div>` : ''}
        </div>
        <div class="ms-item-diff" style="color:${userDistance ? 'var(--gold)' : col}">${escHtml(rightBadge)}</div>`;
      div.onclick = () => {
        setCitySearchValue(m.name);
        closeCitySmartDropdown();
        selectMosque(m);
        if (onSelect) onSelect(m);
      };
      frag.appendChild(div);
    });
  }
  dd.innerHTML = '';
  dd.appendChild(frag);
  dd.classList.add('show');
}

// Navigate to mosque on map + highlight
function selectMosque(m) {
  gaTrack('mosque_select', {
    mosque_name: m?.name || '',
    city: m?.searchMeta?.city || m?.city || '',
    status: m?.status || '',
    deviation_deg: Number.isFinite(m?.diff) ? Number(m.diff.toFixed(2)) : -1
  });
  bumpVisitTrafficCount(m);
  bumpCitySearchHistory({
    query: m.name,
    title: m.name,
    subtitle: getMosqueHierarchyLine(m),
    kind: 'mosque',
    lat: m.lat,
    lng: m.lng,
    osmType: m.osmType || 'way',
    osmId: m.id
  });
  const dropdown = document.getElementById('ms-dropdown');
  dropdown.classList.remove('show');
  setCitySearchValue(m.name);
  closeCitySmartDropdown();
  const targetZoom = Math.max(map.getZoom(), 17);
  mosqueFilter = '';
  document.getElementById('ms-banner').classList.remove('show');
  map.once('moveend', () => {
    scheduleViewportLoad(80);
    setTimeout(() => handleMosqueClick(m), 120);
  });
  if (typeof map.flyTo === 'function') map.flyTo([m.lat, m.lng], targetZoom, { duration:0.65 });
  else map.setView([m.lat, m.lng], targetZoom, { animate:true });
}

// Filter the sidebar list + show banner
function applyMosqueFilter(q) {
  mosqueFilter = q;
  const banner  = document.getElementById('ms-banner');
  const visible = getVisibleMosques(0.1);

  if (!q) {
    banner.classList.remove('show');
    updateList(visible);
    return;
  }

  const filtered = rankVisibleMosquesByQuery(visible, q);

  document.getElementById('ms-banner-text').textContent = currentLang === 'en' ? `"${q}" — ${filtered.length} results` : `"${q}" — ${filtered.length} sonuç`;
  banner.classList.add('show');
  updateList(filtered);
}

function clearMosqueSearch() {
  document.getElementById('mosque-search').value = '';
  document.getElementById('mosque-search').classList.remove('has-value');
  document.getElementById('ms-clear').classList.remove('show');
  document.getElementById('ms-dropdown').classList.remove('show');
  mosqueFilter = '';
  document.getElementById('ms-banner').classList.remove('show');
  // Restore full list
  if (mosqueDB.size && map) {
    const visible = getVisibleMosques(0.1);
    updateList(visible);
  }
}

// Highlight matching substrings (supports multi-word)
function highlightMatch(name, q) {
  if (!q || !name) return escHtml(name || '');
  const words = trLower(q).split(/\s+/).filter(w => w.length > 1);
  if (!words.length) return escHtml(name);

  // Build a char-level "highlight" map
  const lower = trLower(name);
  const marked = new Uint8Array(name.length); // 1 = highlighted

  for (const w of words) {
    let pos = 0;
    while (pos < lower.length) {
      const idx = lower.indexOf(w, pos);
      if (idx < 0) break;
      for (let i = idx; i < Math.min(idx + w.length, name.length); i++) marked[i] = 1;
      pos = idx + 1;
    }
    // Normalized fallback
    if (!marked.some(Boolean)) {
      const normName = normalize(lower);
      const normW    = normalize(w);
      let p = 0;
      while (p < normName.length) {
        const idx = normName.indexOf(normW, p);
        if (idx < 0) break;
        for (let i = idx; i < Math.min(idx + normW.length, name.length); i++) marked[i] = 1;
        p = idx + 1;
      }
    }
  }

  // Build output string from mark map
  let out = '', inMark = false;
  for (let i = 0; i < name.length; i++) {
    if (marked[i] && !inMark) { out += '<mark>'; inMark = true; }
    if (!marked[i] && inMark) { out += '</mark>'; inMark = false; }
    out += escHtml(name[i]);
  }
  if (inMark) out += '</mark>';
  return out || escHtml(name);
}

// Turkish-aware lowercase (fixes İ→i, I→ı issues)
function trLower(s) {
  return s.replace(/İ/g,'i').replace(/I/g,'ı')
          .replace(/Ğ/g,'ğ').replace(/Ü/g,'ü')
          .replace(/Ş/g,'ş').replace(/Ö/g,'ö')
          .replace(/Ç/g,'ç').toLowerCase();
}

// Normalize Turkish chars for fuzzy matching (ı→i, ğ→g etc.)
function normalize(s) {
  return s.replace(/ı/g,'i').replace(/ğ/g,'g').replace(/ü/g,'u')
          .replace(/ş/g,'s').replace(/ö/g,'o').replace(/ç/g,'c')
          .replace(/İ/g,'i').replace(/Ğ/g,'g').replace(/Ü/g,'u')
          .replace(/Ş/g,'s').replace(/Ö/g,'o').replace(/Ç/g,'c');
}

// ── Status indicators
function setVpStatus(status) {
  vpStatus = status;
  const dot = document.getElementById('vp-dot');
  const label = document.getElementById('vp-label');
  const badge = document.getElementById('live-vp-badge') || document.querySelector('.vp-status');
  const messages = {
    idle: ['Canlı hazır', 'Live ready'],
    loading: ['Canlı yükleniyor', 'Live loading'],
    done: ['Canlı güncel', 'Live updated'],
    partial: ['Bazı bölgeler yüklenemedi', 'Some areas could not load'],
    error: ['Veri alınamadı', 'Could not load data']
  };
  for (const state of Object.keys(messages)) {
    dot?.classList.toggle(state, state === status);
    badge?.classList.toggle(state, state === status);
  }
  if (label) label.textContent = messages[status][currentLang === 'en' ? 1 : 0];
}
function updateCacheUI(visible = getVisibleMosques()){
  const count = tileCache.size;
  const cacheEl = document.getElementById('cache-count');
  if (cacheEl) cacheEl.textContent = count;
  const metaEl = document.getElementById('vp-meta');
  if (!metaEl) return;
  if (istanbulSnapshotDate && visible.some(m => m.snapshot)) {
    const date = new Intl.DateTimeFormat(currentLang === 'en' ? 'en-GB' : 'tr-TR', {
      day:'numeric', month:'short', timeZone:'Europe/Istanbul'
    }).format(istanbulSnapshotDate);
    metaEl.textContent = currentLang === 'en' ? `OSM snapshot · ${date}` : `OSM kaydı · ${date}`;
  } else {
    metaEl.textContent = `Cache: ${count} tile`;
  }
}
function showMini(t){ document.getElementById('mini-text').textContent=i18nTranslateText(t); document.getElementById('mini-loader').classList.add('show'); }
function hideMini(){ document.getElementById('mini-loader').classList.remove('show'); }

function setOv(show,text='',sub=''){
  document.getElementById('overlay').style.display=show?'flex':'none';
  if(show){
    document.getElementById('ov-text').textContent=i18nTranslateText(text);
    document.getElementById('ov-sub').textContent=i18nTranslateText(sub);
  }
  syncSearchCancelUi();
}
function toast(msg,ms=5000){
  const t=document.getElementById('toast');
  t.textContent=i18nTranslateText(msg);
  t.classList.add('show');
  if (/(hata|error||başarısız|failed)/i.test(String(msg || ''))) haptic(10);
  setTimeout(()=>t.classList.remove('show'),ms);
}

// ══════════════════════════════════════════════════════════════
//  SEARCH & LOAD
// ══════════════════════════════════════════════════════════════
async function doSearch(){
  if(!map) return;
  const v=document.getElementById('city-input').value.trim();
  if(!v) return;
  gaTrack('search_submit', {
    query: v,
    query_len: v.length,
    is_mosque_query: isLikelyMosqueQuery(v),
    lang: currentLang
  });
  if (activeSearchController) cancelActiveSearch({ silent:true });
  const searchCtrl = new AbortController();
  activeSearchController = searchCtrl;
  const searchSignal = searchCtrl.signal;
  syncSearchCancelUi();
  closeCitySmartDropdown();
  const mq = document.getElementById('mob-quick-city');
  if (mq) mq.value = v;
  const mosqueMode = isLikelyMosqueQuery(v);
  const aliasHints = findAliasGroupsForQuery(normalize(trLower(v)));
  const smart = rankMosqueCandidates(v, 1, { scopeViewportOnly:false }).ranked[0] || null;
  if (!mosqueMode && smart && isStrongSmartSelection(v, smart, aliasHints)) {
    selectMosque(smart.m);
    return;
  }
  const direct = parseDirectMosqueQuery(v);
  try{
    throwIfAborted(searchSignal);
    clearDistrictSelection(true);
    updateDistrictUi();
    if (mosqueMode && !direct) {
      const local = rankMosqueCandidates(v, 250, { scopeViewportOnly:false }).ranked;
      if (local.length) {
        document.getElementById('mosque-search').value = v;
        document.getElementById('mosque-search').classList.add('has-value');
        document.getElementById('ms-clear').classList.add('show');
        applyMosqueFilter(v);
        showMosqueDropdown(v);
        queuePopularityHydration(local, () => {
          if (mosqueFilter === v) applyMosqueFilter(v);
          const qNow = document.getElementById('mosque-search')?.value?.trim();
          if (qNow === v) showMosqueDropdown(v);
        });
        toast(currentLang === 'en' ? `${local.length} mosques listed for "${v}"` : `"${v}" için ${local.length} cami listelendi`, 2200);
        setOv(false);
        return;
      }
      setOv(true, currentLang === 'en' ? `Searching "${v}"...` : `"${v}" aranıyor...`, currentLang === 'en' ? 'Scanning external sources for mosque data' : 'Cami verisi dış kaynaklarda taranıyor');
      const added = await triggerRemoteMosqueLookup(v, normalize(trLower(v)), map?.getBounds?.(), { preferGlobal:true });
      throwIfAborted(searchSignal);
      if (added > 0) {
        const found = rankMosqueCandidates(v, 250, { scopeViewportOnly:false }).ranked;
        if (found.length) {
          document.getElementById('mosque-search').value = v;
          document.getElementById('mosque-search').classList.add('has-value');
          document.getElementById('ms-clear').classList.add('show');
          applyMosqueFilter(v);
          showMosqueDropdown(v);
          queuePopularityHydration(found, () => {
            if (mosqueFilter === v) applyMosqueFilter(v);
            const qNow = document.getElementById('mosque-search')?.value?.trim();
            if (qNow === v) showMosqueDropdown(v);
          });
          toast(currentLang === 'en' ? `${found.length} mosques listed for "${v}"` : `"${v}" için ${found.length} cami listelendi`, 2400);
          setOv(false);
          return;
        }
      }
      setOv(false);
    }
    if (direct) {
      setOv(true, currentLang === 'en' ? `Searching "${v}"...` : `"${v}" aranıyor...`, currentLang === 'en' ? 'Direct record lookup' : 'Doğrudan kayıt sorgusu');
      tileCache.clear(); updateCacheUI();
      tileModeCache.clear();
      mosqueDB.clear();
      renderLayers.forEach(l=>{ try{map.removeLayer(l);}catch{} }); renderLayers=[];
      const items = direct.type === 'osm'
        ? await fetchByOsmId(direct.osmType, direct.id, { signal:searchSignal })
        : await fetchByWikidataQid(direct.qid, { signal:searchSignal });
      throwIfAborted(searchSignal);
      processElements(items || []);
      if (mosqueDB.size) {
        const first = [...mosqueDB.values()][0];
        map.setView([first.lat, first.lng], 18);
        renderAll();
        triggerAggressiveNameEnrichment();
        setTimeout(() => handleMosqueClick(first), 120);
        toast(currentLang === 'en' ? `${mosqueDB.size} records found` : `${mosqueDB.size} kayıt bulundu`, 2500);
      } else {
        toast(currentLang === 'en' ? 'No records found in the direct lookup' : 'Doğrudan sorguda kayıt bulunamadı', 3500);
      }
      setOv(false);
      return;
    }

    const t = uiCopy();
    setOv(true, currentLang === 'en' ? `Searching "${v}"...` : `"${v}" aranıyor...`, t.locatingCoords);
    const loc=await geocode(v, { signal:searchSignal });
    throwIfAborted(searchSignal);
    bumpCitySearchHistory({
      query: v,
      title: v,
      subtitle: currentLang === 'en' ? 'City/region search' : 'Şehir/Bölge araması',
      kind: mosqueMode ? 'mosque' : 'place',
      lat: loc.lat,
      lng: loc.lng,
      bbox: loc.bbox
    });
    currentCity = v;
    if (mosqueMode) {
      map.setView([loc.lat,loc.lng], 17);
    } else if (loc.bbox && loc.bbox.length === 4 && loc.bbox.every(Number.isFinite)) {
      const s = loc.bbox[0], n = loc.bbox[1], w = loc.bbox[2], e = loc.bbox[3];
      if (Math.abs(n-s) > 0.001 && Math.abs(e-w) > 0.001) map.fitBounds([[s,w],[n,e]]);
      else map.setView([loc.lat,loc.lng],14);
    } else {
      map.setView([loc.lat,loc.lng],14);
    }
    searchAreaAnchor = { lat:loc.lat, lng:loc.lng };
    hideSearchAreaButton();
    // Clear cache for fresh city load
    tileCache.clear(); updateCacheUI();
    tileModeCache.clear();
    mosqueDB.clear();
    renderLayers.forEach(l=>{ try{map.removeLayer(l);}catch{} }); renderLayers=[];
    if(heatLayer){ try{map.removeLayer(heatLayer);}catch{} heatLayer=null; }
    // İlk viewport yüklemesi
    setOv(true, currentLang === 'en' ? `Loading "${v}"...` : `"${v}" yükleniyor...`, currentLang === 'en' ? 'Fetching mosques in the map view' : 'Harita görünümündeki camiler alınıyor');
    await loadViewport({
      signal: searchSignal,
      batchSize: 12,
      concurrency: 3,
      queryMode: 'lite',
      fetchPolicy: { retries:0, timeoutMs:45000, backoffMs:550, minInterval:500, endpointLimit:2, signal: searchSignal }
    });
    throwIfAborted(searchSignal);

    if (mosqueMode && !mosqueDB.size) {
      // Spesifik cami adı aramasında dar çevrede yoğun dene
      const near = await fetchCityFallback(loc.lat, loc.lng, { signal:searchSignal });
      throwIfAborted(searchSignal);
      if (near.length) {
        processElements(near);
        renderAll();
      }
    }

    // Fallback: görünümde hiç veri gelmezse şehir merkezi etrafında genişleyerek dene.
    if (!mosqueDB.size) {
      setOv(true, currentLang === 'en' ? `Broader search for "${v}"...` : `"${v}" için geniş arama...`, currentLang === 'en' ? 'Scanning a wider area and alternative tags' : 'Farklı etiketler ve daha geniş alan taranıyor');
      const fallback = await fetchCityFallback(loc.lat, loc.lng, { signal:searchSignal });
      throwIfAborted(searchSignal);
      if (fallback.length) {
        processElements(fallback);
        renderAll();
      }
    }

    // Sorgu bir cami adıysa en iyi eşleşmeyi odakla
    if (mosqueMode && mosqueDB.size) {
      const best = findBestMosqueByName(v);
      if (best) {
        map.setView([best.lat, best.lng], Math.max(map.getZoom(), 17), {animate:true});
        setTimeout(() => handleMosqueClick(best), 140);
      }
    }
    if (mosqueDB.size) triggerAggressiveNameEnrichment();

    setOv(false);
    if (!mosqueDB.size) {
      toast(currentLang === 'en' ? 'No mosque data was found on OSM for this city. Check the spelling or country name.' : 'Bu şehir için OSM üzerinde cami verisi bulunamadı. Yazımı/ülke adını kontrol edin.', 7000);
    } else {
      haptic(20);
      toast(currentLang === 'en' ? `${mosqueDB.size} mosque records loaded` : `${mosqueDB.size} cami kaydı yüklendi`, 2800);
      saveSnapshot();
    }
    updateHashFromMap();
  } catch(e){
    if (e?.name === 'AbortError') {
      setOv(false);
      return;
    }
    setOv(false);
    toast((currentLang === 'en' ? 'Error: ' : 'Hata: ') + e.message,7000);
    console.error(e);
  } finally {
    if (activeSearchController === searchCtrl) {
      activeSearchController = null;
      syncSearchCancelUi();
    }
  }
}

function geoErrorMessage(err) {
  if (!err || typeof err.code !== 'number') return currentLang === 'en' ? 'Location unavailable' : 'Konum alınamadı';
  if (err.code === 1) return currentLang === 'en' ? 'Location permission is disabled. Enable it in the browser.' : 'Konum izni kapalı. Tarayıcıdan konum iznini açın.';
  if (err.code === 2) return currentLang === 'en' ? 'Location source unavailable (GPS/network).' : 'Konum kaynağı bulunamadı (GPS/ağ).';
  if (err.code === 3) return currentLang === 'en' ? 'Location request timed out.' : 'Konum isteği zaman aşımına uğradı.';
  return currentLang === 'en' ? 'Location unavailable' : 'Konum alınamadı';
}

function getCurrentPositionAsync(options) {
  return new Promise((resolve, reject) => {
    navigator.geolocation.getCurrentPosition(resolve, reject, options);
  });
}

function watchPositionFirstFixAsync(options = {}, hardTimeoutMs = 22000) {
  return new Promise((resolve, reject) => {
    let done = false;
    const finish = (fn, payload) => {
      if (done) return;
      done = true;
      try { navigator.geolocation.clearWatch(watchId); } catch {}
      clearTimeout(timer);
      fn(payload);
    };
    const watchId = navigator.geolocation.watchPosition(
      pos => finish(resolve, pos),
      err => {
        if (err?.code === 1) finish(reject, err);
      },
      options
    );
    const timer = setTimeout(() => finish(reject, { code:3, message:'watch timeout' }), hardTimeoutMs);
  });
}

async function useMyLocation(opts = {}){
  const showToast = opts.showToast !== false;
  const zoom = Number.isFinite(opts.zoom) ? opts.zoom : 14;
  const source = opts.source || 'manual';
  if(!navigator.geolocation){
    if (showToast) toast('Konum desteklenmiyor');
    return false;
  }
  try {
    let pos = null;
    try {
      pos = await getCurrentPositionAsync({ enableHighAccuracy:true, timeout:12000, maximumAge:120000 });
    } catch (e1) {
      // Fallback: lower accuracy but wider timeout works better on some mobile networks.
      if (e1?.code === 2 || e1?.code === 3) {
        try {
          pos = await getCurrentPositionAsync({ enableHighAccuracy:false, timeout:22000, maximumAge:600000 });
        } catch {
          // Last fallback: wait for first watchPosition fix.
          pos = await watchPositionFirstFixAsync({ enableHighAccuracy:false, maximumAge:0, timeout:15000 }, 24000);
        }
      } else {
        throw e1;
      }
    }
    if(!map) return false;
    setUserGeoState(pos.coords.latitude, pos.coords.longitude, true);
    gaTrack('location_enable', {
      granted: 1,
      source,
      lat: Number(pos.coords.latitude.toFixed(4)),
      lng: Number(pos.coords.longitude.toFixed(4))
    });
    map.setView([pos.coords.latitude,pos.coords.longitude],zoom);
    tileCache.clear(); tileModeCache.clear(); mosqueDB.clear();
    renderLayers.forEach(l=>{ try{map.removeLayer(l);}catch{} }); renderLayers=[];
    updateCacheUI();
    await loadViewport();
    if (showToast && source === 'manual') toast(currentLang === 'en' ? 'Location detected' : 'Konum tespit edildi', 1800);
    return true;
  } catch (err) {
    gaTrack('location_enable', {
      granted: 0,
      source,
      error_code: Number(err?.code || 0)
    });
    if (source === 'auto' && err?.code === 1) safeStorageSet(GEO_PROMPT_KEY, 'denied');
    if (showToast) toast(geoErrorMessage(err), 3600);
    return false;
  }
}

async function resetToHome() {
  if (!map) return;
  try {
    if (followState.enabled) stopFollowLock(true);
    if (dpOpen) closeDetailPanel();
    closeMobDrawer?.();
    clearMosqueSearch?.();
    clearDistrictSelection?.(true);
    districtState.enabled = false;
    updateDistrictUi?.();
    hideQiblaPanel?.();
    map.closePopup();
    document.getElementById('city-input').value = '';
    const mq = document.getElementById('mob-quick-city');
    if (mq) mq.value = '';
    currentCity = '';
    tileCache.clear();
    tileModeCache.clear();
    mosqueDB.clear();
    renderLayers.forEach(l=>{ try{map.removeLayer(l);}catch{} });
    renderLayers = [];
    if(heatLayer){ try{map.removeLayer(heatLayer);}catch{} heatLayer=null; }
    updateCacheUI();
    _hashUpdating = true;
    if (!location.pathname.includes('/tools/')) history.replaceState(null, '', location.pathname);
    map.setView([41.015, 28.979], 13, { animate:false });
    _hashUpdating = false;
    clearTimeout(vpDebounceTimer);
    showIstanbulSnapshot();
    scheduleViewportLoad(280);
    toast(currentLang === 'en' ? 'Home view reset' : 'Ana sayfa sıfırlandı', 1800);
  } catch {}
}

function toggleOutdoorMode() {
  uiState.outdoor = !uiState.outdoor;
  document.body.classList.toggle('outdoor-mode', uiState.outdoor);
  document.getElementById('btn-outdoor')?.classList.toggle('active', uiState.outdoor);
  document.getElementById('mob-btn-outdoor')?.classList.toggle('active', uiState.outdoor);
  safeStorageSet(OUTDOOR_KEY, uiState.outdoor ? '1' : '0');
  toast(uiState.outdoor ? (currentLang === 'en' ? 'Outdoor mode enabled' : 'Outdoor mod aktif') : (currentLang === 'en' ? 'Outdoor mode disabled' : 'Outdoor mod kapatıldı'), 1800);
}

function updateFollowUi() {
  document.getElementById('btn-follow')?.classList.toggle('active', followState.enabled);
  document.getElementById('mob-btn-follow')?.classList.toggle('active', followState.enabled);
}

function stopFollowLock(silent = false) {
  if (followState.watchId != null && navigator.geolocation) {
    navigator.geolocation.clearWatch(followState.watchId);
  }
  followState.watchId = null;
  followState.enabled = false;
  updateFollowUi();
  if (!silent) toast(currentLang === 'en' ? 'Follow lock disabled' : 'Takip kilidi kapatıldı', 1800);
}

function startFollowLock() {
  if (!navigator.geolocation) { toast(currentLang === 'en' ? 'Location is not supported' : 'Konum desteği yok', 2200); return; }
  if (followState.enabled) return;
  followState.enabled = true;
  updateFollowUi();
  followState.watchId = navigator.geolocation.watchPosition(pos => {
    if (!map) return;
    followState.lastFixAt = Date.now();
    const lat = pos.coords.latitude;
    const lng = pos.coords.longitude;
    setUserGeoState(lat, lng, true);
    const z = Math.max(16, map.getZoom() || 16);
    map.setView([lat, lng], z, { animate:false });
  }, () => {
    stopFollowLock(true);
    toast(currentLang === 'en' ? 'Location could not be obtained for follow mode' : 'Takip için konum alınamadı', 2600);
  }, { enableHighAccuracy:true, maximumAge:5000, timeout:12000 });
  toast(currentLang === 'en' ? 'Follow lock active: manual panning disables it' : 'Takip kilidi aktif: manuel kaydırınca kapanır', 2200);
}

function toggleFollowLock() {
  if (followState.enabled) stopFollowLock();
  else startFollowLock();
}

function toggleMapCompassSync() {
  uiState.mapSyncWithCompass = !uiState.mapSyncWithCompass;
  if (!uiState.mapSyncWithCompass && uiState.liveMapCompass) uiState.liveMapCompass = false;
  document.getElementById('btn-map-sync')?.classList.toggle('active', uiState.mapSyncWithCompass);
  if (!uiState.mapSyncWithCompass) applyMapHeadingRotation(null);
  toast(uiState.mapSyncWithCompass ? (currentLang === 'en' ? 'Compass-map sync enabled' : 'Pusula-harita senkronu aktif') : (currentLang === 'en' ? 'Compass-map sync disabled' : 'Pusula-harita senkronu kapalı'), 1800);
  updateCompassFabUi();
}

function applyMapHeadingRotation(heading) {
  if (!map) return;
  const paneNames = ['tilePane', 'overlayPane', 'shadowPane', 'markerPane', 'popupPane'];
  paneNames.forEach(name => {
    const pane = map[name] || map['_' + name];
    if (!pane || !pane.style) return;
    const raw = pane.style.transform || '';
    const base = raw.replace(/\s?rotate\([^)]*\)/g, '');
    if (!uiState.mapSyncWithCompass || heading == null) {
      pane.style.transform = base;
      return;
    }
    pane.style.transform = `${base} rotate(${-heading.toFixed(1)}deg)`;
  });
}

function isCompassModalOpen() {
  return document.getElementById('cmps-overlay')?.classList.contains('show');
}

function updateCompassFabUi() {
  document.getElementById('compass-fab')?.classList.toggle('active', !!uiState.liveMapCompass);
}

async function toggleLiveMapCompass() {
  if (uiState.liveMapCompass) {
    uiState.liveMapCompass = false;
    uiState.mapSyncWithCompass = false;
    document.getElementById('btn-map-sync')?.classList.remove('active');
    applyMapHeadingRotation(null);
    if (!isCompassModalOpen()) stopCompass();
    updateCompassFabUi();
    toast(currentLang === 'en' ? 'Live compass mode disabled' : 'Canlı pusula modu kapatıldı', 1600);
    return;
  }
  const granted = await requestCompassPermission();
  if (!granted) {
    uiState.liveMapCompass = false;
    uiState.mapSyncWithCompass = false;
    updateCompassFabUi();
    return;
  }
  uiState.liveMapCompass = true;
  uiState.mapSyncWithCompass = true;
  document.getElementById('btn-map-sync')?.classList.add('active');
  updateCompassFabUi();
  toast(currentLang === 'en' ? 'Live compass mode enabled' : 'Canlı pusula modu aktif', 1600);
}

async function loadNearbyCitySuggestions(showToastMsg = true) {
  const list = document.getElementById('city-suggest-list');
  if (!list) return;
  if (!navigator.geolocation) {
    if (showToastMsg) toast(currentLang === 'en' ? 'Location support is unavailable for nearby city suggestions' : 'Yakın şehir önerileri için konum desteği yok', 2600);
    return;
  }
  try {
    const pos = await new Promise((res, rej) => navigator.geolocation.getCurrentPosition(res, rej, { enableHighAccuracy:false, timeout:9000, maximumAge:150000 }));
    const lat = pos.coords.latitude, lng = pos.coords.longitude;
    const probes = [
      [lat, lng], [lat + 0.28, lng], [lat - 0.28, lng], [lat, lng + 0.35], [lat, lng - 0.35]
    ];
    const out = [];
    const seen = new Set();
    for (const [la, ln] of probes) {
      const url = `https://nominatim.openstreetmap.org/reverse?lat=${la}&lon=${ln}&format=jsonv2&zoom=10&addressdetails=1`;
      let d = null;
      try { d = await nominatimFetchJson(url, {'Accept-Language':'tr,en'}); } catch {}
      const a = d?.address || {};
      const cands = [a.city, a.town, a.county, a.state, a.village].filter(Boolean);
      for (const c of cands) {
        const k = trLower(String(c));
        if (seen.has(k)) continue;
        seen.add(k);
        out.push(String(c));
      }
    }
    list.innerHTML = out.slice(0, 10).map(x => `<option value="${escHtml(x)}"></option>`).join('');
    if (showToastMsg) toast(out.length ? (currentLang === 'en' ? `Nearby city suggestions updated (${out.length})` : `Yakın şehir önerileri güncellendi (${out.length})`) : (currentLang === 'en' ? 'No nearby city suggestions found' : 'Yakın şehir önerisi bulunamadı'), 2300);
  } catch {
    if (showToastMsg) toast(currentLang === 'en' ? 'Nearby city suggestions could not be loaded' : 'Yakın şehir önerisi alınamadı', 2200);
  }
}

async function refreshCurrentViewport() {
  if (!map || !mosqueDB.size) return;
  if (uiState.pullRefreshing) return;
  uiState.pullRefreshing = true;
  const ind = document.getElementById('sb-pull-indicator');
  if (ind) { ind.textContent = currentLang === 'en' ? 'Refreshing...' : 'Yenileniyor...'; ind.classList.add('show','visible'); }
  tileCache.clear();
  tileModeCache.clear();
  updateCacheUI();
  const refreshed = await loadViewport();
  recompute();
  if (ind) {
    setTimeout(() => {
      ind.classList.remove('visible');
      setTimeout(() => ind.classList.remove('show'), 180);
      ind.textContent = currentLang === 'en' ? 'Release to refresh' : 'Bırakınca yenilenecek';
    }, 380);
  }
  uiState.pullRefreshing = false;
  if (refreshed) toast(currentLang === 'en' ? 'Data refreshed' : 'Veriler güncellendi', 1600);
}

function initSidebarPullToRefresh() {
  const listEl = document.getElementById('mosque-list');
  const ind = document.getElementById('sb-pull-indicator');
  if (!listEl || !ind) return;
  let sy = 0, pulling = false;
  listEl.addEventListener('touchstart', e => {
    if (window.innerWidth > 768) return;
    if (listEl.scrollTop > 0) return;
    sy = e.touches[0].clientY;
    pulling = true;
  }, {passive:true});
  listEl.addEventListener('touchmove', e => {
    if (!pulling) return;
    const dy = e.touches[0].clientY - sy;
    if (dy > 8) {
      ind.classList.add('show');
      ind.classList.toggle('visible', dy > 34);
      ind.textContent = dy > 76 ? (currentLang === 'en' ? 'Release to refresh' : 'Bırakınca yenilenecek') : (currentLang === 'en' ? 'Pull down...' : 'Aşağı çek...');
    }
  }, {passive:true});
  listEl.addEventListener('touchend', async e => {
    if (!pulling) return;
    const dy = e.changedTouches[0].clientY - sy;
    pulling = false;
    if (dy > 76) await refreshCurrentViewport();
    else {
      ind.classList.remove('visible');
      setTimeout(() => ind.classList.remove('show'), 160);
      ind.textContent = currentLang === 'en' ? 'Release to refresh' : 'Bırakınca yenilenecek';
    }
  }, {passive:true});
}

function setSidebarSnap(vh) {
  const sb = document.querySelector('.sidebar');
  if (!sb || window.innerWidth > 768) return;
  uiState.sheetSnap = Math.max(MOBILE_SHEET_SNAP.min, Math.min(MOBILE_SHEET_SNAP.full, vh));
  sb.style.setProperty('--sheet-snap', uiState.sheetSnap);
  const snapState = uiState.sheetSnap <= 30 ? 'min' : uiState.sheetSnap <= 72 ? 'half' : 'full';
  sb.setAttribute('data-snap', snapState);
  mobileSheetSnapIdx = snapState === 'min' ? 0 : snapState === 'half' ? 1 : 2;
  updateSidebarSnapPanels();
  syncMobileMapLayout();
}

function getMobileSheetVisiblePx() {
  if (window.innerWidth > 768) return 0;
  const sb = document.querySelector('.sidebar');
  if (!sb) return 0;
  const cs = getComputedStyle(sb);
  if (cs.display === 'none' || cs.visibility === 'hidden') return 0;
  return Math.round(window.innerHeight * (uiState.sheetSnap / 100));
}

function ensureSelectedMosqueVisibleOnMobile(m, opts = {}) {
  if (!map || !m || window.innerWidth > 768) return;
  const dp = document.getElementById('dp-panel');
  if (dp?.classList.contains('open')) return;
  const sheetPx = getMobileSheetVisiblePx();
  if (sheetPx < 8) return;
  const zoom = map.getZoom();
  const size = map.getSize();
  const markerPt = map.project([m.lat, m.lng], zoom);
  const centerPt = map.project(map.getCenter(), zoom);
  const markerScreenY = markerPt.y - centerPt.y + (size.y / 2);
  const topOfSheetY = size.y - sheetPx;
  const desiredY = Math.min(size.y * 0.42, Math.max(84, topOfSheetY - 36));
  if (markerScreenY <= topOfSheetY - 18 && markerScreenY >= 52) return;
  const nextCenterPt = L.point(centerPt.x, markerPt.y + (size.y / 2) - desiredY);
  const nextCenter = map.unproject(nextCenterPt, zoom);
  map.panTo(nextCenter, { animate: opts.animate !== false, duration:0.38, noMoveStart:true });
}

function syncMobileMapLayout() {
  if (!map) return;
  if (mobileSheetSyncTimer) clearTimeout(mobileSheetSyncTimer);
  const apply = (animate = false) => {
    const cont = map.getContainer?.();
    if (!cont) return;
    const px = getMobileSheetVisiblePx();
    const changed = Math.abs(px - lastSidebarVisiblePx);
    lastSidebarVisiblePx = px;
    cont.style.setProperty('--mobile-sheet-offset', `${Math.max(74, px + 10)}px`);
    if (window._lastClickedMosque && changed >= 8) {
      ensureSelectedMosqueVisibleOnMobile(window._lastClickedMosque, { animate });
    }
  };
  apply(false);
  mobileSheetSyncTimer = setTimeout(() => apply(true), 320);
}

function initSidebarSnapSheet() {
  const sb = document.querySelector('.sidebar');
  const head = document.getElementById('sb-head-handle');
  if (!sb || !head) return;
  const snaps = [MOBILE_SHEET_SNAP.min, MOBILE_SHEET_SNAP.half, MOBILE_SHEET_SNAP.full];
  mobileSheetSnapIdx = Math.max(0, Math.min(snaps.length - 1, mobileSheetSnapIdx));
  if (window.innerWidth <= 768 && mobileSheetSnapIdx < 1) mobileSheetSnapIdx = 1;
  setSidebarSnap(snaps[mobileSheetSnapIdx]);
  head.onclick = () => {
    if (window.innerWidth > 768) return;
    // Tap should keep the list usable: toggle between half/full, skip min.
    if (mobileSheetSnapIdx >= 2) mobileSheetSnapIdx = 1;
    else mobileSheetSnapIdx = 2;
    setSidebarSnap(snaps[mobileSheetSnapIdx]);
  };
  let sy = 0;
  head.addEventListener('touchstart', e => { sy = e.touches[0].clientY; }, {passive:true});
  head.addEventListener('touchend', e => {
    if (window.innerWidth > 768) return;
    const dy = e.changedTouches[0].clientY - sy;
    if (dy < -30) mobileSheetSnapIdx = Math.min(snaps.length - 1, mobileSheetSnapIdx + 1);
    if (dy > 30) mobileSheetSnapIdx = Math.max(0, mobileSheetSnapIdx - 1);
    setSidebarSnap(snaps[mobileSheetSnapIdx]);
  }, {passive:true});
  if (!initSidebarSnapSheet._boundResize) {
    window.addEventListener('resize', () => syncMobileMapLayout());
    window.addEventListener('orientationchange', () => setTimeout(() => syncMobileMapLayout(), 160));
    initSidebarSnapSheet._boundResize = true;
  }
}

window.addEventListener('DOMContentLoaded', bootstrap);



// ══════════════════════════════════════════════════════════════
//  COMPARISON MODE (Adım 3)
// ══════════════════════════════════════════════════════════════
const compareDBA = new Map();
const compareDBB = new Map();
const compareAreaTotals = { a:null, b:null };
const comparePlaceMeta = { a:null, b:null };
const compareLoaded = { a:false, b:false };

function openCompare() {
  document.getElementById('cmp-overlay').classList.add('show');
  document.getElementById('btn-compare').classList.add('active');
  document.getElementById('cmp-a-name').textContent = comparePlaceMeta.a?.label || '—';
  document.getElementById('cmp-b-name').textContent = comparePlaceMeta.b?.label || '—';
  document.getElementById('cmp-tol').textContent = tol + '°';
  const aInput = document.getElementById('cmp-a-input');
  if (aInput && !aInput.value && currentCity) aInput.value = currentCity;
  if (compareLoaded.a || compareLoaded.b) renderCompare();
}

function closeCompare() {
  document.getElementById('cmp-overlay').classList.remove('show');
  document.getElementById('btn-compare').classList.remove('active');
}

function cmpOverlayClick(e) {
  if (e.target === document.getElementById('cmp-overlay')) closeCompare();
}

function compareLevelLabel(level) {
  return level === 'district'
    ? (currentLang === 'en' ? 'District' : 'İlçe')
    : (currentLang === 'en' ? 'City' : 'Şehir');
}

function scoreCompareGeocode(item, query, level = 'city') {
  const q = trLower(query || '');
  const disp = trLower(item.display_name || '');
  const type = trLower(item.type || '');
  const cls = trLower(item.class || '');
  const addr = item.address || {};
  let s = Number(item.importance || 0) * 100;
  if (disp.includes(q)) s += 20;
  if (disp.startsWith(q + ',')) s += 35;
  if (cls === 'boundary' || cls === 'place') s += 18;
  const cityTypes = new Set(['city','town','village','municipality','county','state','province']);
  const districtTypes = new Set(['district','city_district','borough','suburb','quarter','neighbourhood']);
  if (level === 'district') {
    if (districtTypes.has(type)) s += 65;
    if (addr.city_district || addr.district || addr.suburb || addr.neighbourhood || addr.quarter) s += 24;
  } else {
    if (cityTypes.has(type)) s += 65;
    if (addr.city || addr.town || addr.county || addr.state || addr.province) s += 24;
  }
  return s;
}

function normalizeComparePlace(item, level) {
  const address = item?.address || {};
  const city = address.city || address.town || address.county || address.state || address.province || '';
  const district = address.city_district || address.district || address.suburb || address.neighbourhood || address.quarter || '';
  const levelVal = level || 'city';
  const label = levelVal === 'district'
    ? [district, city].filter(Boolean).join(', ') || (item.display_name || '').split(',').slice(0,2).join(',').trim()
    : city || (item.display_name || '').split(',')[0].trim();
  return {
    query: item.display_name || '',
    level: levelVal,
    label: label || '—',
    city,
    district,
    country: address.country || '',
    lat: +item.lat,
    lng: +item.lon,
    bbox: Array.isArray(item.boundingbox) ? item.boundingbox.map(Number) : null,
    osmType: String(item.osm_type || '').toLowerCase(),
    osmClass: String(item.class || '').toLowerCase(),
    osmId: Number(item.osm_id),
    rawType: String(item.type || '').toLowerCase()
  };
}

async function geocodeComparePlace(name, level = 'city') {
  const url = `https://nominatim.openstreetmap.org/search?q=${encodeURIComponent(name)}&format=jsonv2&limit=12&addressdetails=1`;
  const data = await nominatimFetchJson(url, {'Accept-Language':'tr,en'});
  if (!Array.isArray(data) || !data.length) throw new Error('Yer bulunamadı');
  const ranked = data.map(it => ({ it, s: scoreCompareGeocode(it, name, level) })).sort((a,b) => b.s - a.s);
  return normalizeComparePlace(ranked[0].it, level);
}

function overpassAreaIdFromPlace(place) {
  if (!place || !Number.isFinite(place.osmId)) return null;
  if (place.osmType === 'relation') return 3600000000 + place.osmId;
  if (place.osmType === 'way') return 2400000000 + place.osmId;
  return null;
}

function parseOverpassCountTotal(elements = []) {
  const countEl = (elements || []).find(x => x?.type === 'count') || (elements || [])[0];
  const tags = countEl?.tags || {};
  const direct = Number(tags.total);
  if (Number.isFinite(direct)) return direct;
  const sum = Number(tags.nodes || 0) + Number(tags.ways || 0) + Number(tags.relations || 0);
  return Number.isFinite(sum) ? sum : null;
}

function buildMosqueCountAreaQuery(areaId) {
  return `[out:json][timeout:75];
area(${areaId})->.a;
(
  nwr["amenity"="place_of_worship"]["religion"~"muslim|islam",i](area.a);
  nwr["amenity"="mosque"](area.a);
  nwr["building"="mosque"](area.a);
  nwr["place_of_worship"="mosque"](area.a);
  nwr["mosque"](area.a);
);
out count;`;
}

function buildMosqueCountBboxQuery(s,w,n,e) {
  return `[out:json][timeout:60];
(
  nwr["amenity"="place_of_worship"]["religion"~"muslim|islam",i](${s},${w},${n},${e});
  nwr["amenity"="mosque"](${s},${w},${n},${e});
  nwr["building"="mosque"](${s},${w},${n},${e});
  nwr["place_of_worship"="mosque"](${s},${w},${n},${e});
  nwr["mosque"](${s},${w},${n},${e});
);
out count;`;
}

async function fetchAreaMosqueTotal(place) {
  const areaId = overpassAreaIdFromPlace(place);
  if (areaId) {
    const els = await fetchOverpassQuery(buildMosqueCountAreaQuery(areaId), { retries:1, timeoutMs:30000, minInterval:320, backoffMs:700 });
    const total = parseOverpassCountTotal(els);
    if (Number.isFinite(total)) return total;
  }
  if (Array.isArray(place.bbox) && place.bbox.length === 4) {
    const [s,n,w,e] = place.bbox;
    const els = await fetchOverpassQuery(buildMosqueCountBboxQuery(s,w,n,e), { retries:1, timeoutMs:26000, minInterval:320, backoffMs:700 });
    const total = parseOverpassCountTotal(els);
    if (Number.isFinite(total)) return total;
  }
  return null;
}

// Compute score stats from a Map of mosques
function computeStats(db) {
  const all = [...db.values()];
  const withData = all.filter(m => m.diff !== null);
  const correct  = withData.filter(m => m.diff <= tol);
  const wrong    = withData.filter(m => m.diff > tol);
  const unknown  = all.filter(m => m.diff === null);
  const pct = withData.length ? Math.round(correct.length / withData.length * 100) : null;
  const diffs = withData.map(m => m.diff);
  const avg = diffs.length ? diffs.reduce((a,b)=>a+b,0)/diffs.length : null;
  const max = diffs.length ? Math.max(...diffs) : null;
  const min = diffs.length ? Math.min(...diffs) : null;
  const sorted = [...diffs].sort((a,b)=>a-b);
  const median = sorted.length ? sorted[Math.floor(sorted.length/2)] : null;
  const perfect = withData.filter(m => m.diff < 5).length;
  const grade = pct===null?'—':pct>=85?'A':pct>=65?'B':pct>=45?'C':'D';
  return { all:all.length, withData:withData.length, correct:correct.length, wrong:wrong.length,
           unknown:unknown.length, pct, avg, max, min, median, perfect, grade };
}

function processElementsToCompareMap(elements, outMap) {
  outMap.clear();
  for (const el of elements || []) {
    let lat0 = null, lng0 = null, polyCoords = null;
    if (el.type === 'node') {
      lat0 = el.lat; lng0 = el.lon;
    } else if ((el.type === 'way' || el.type === 'relation') && Array.isArray(el.geometry) && el.geometry.length >= 2) {
      const pts = el.geometry;
      lat0 = pts.reduce((s,p)=>s+p.lat,0)/pts.length;
      lng0 = pts.reduce((s,p)=>s+p.lon,0)/pts.length;
      polyCoords = pts.map(p => [p.lat, p.lon]);
    } else if ((el.type === 'way' || el.type === 'relation') && el.center) {
      lat0 = el.center.lat; lng0 = el.center.lon;
    }
    if (!Number.isFinite(lat0) || !Number.isFinite(lng0)) continue;
    const qibla = qiblaAngle(lat0, lng0);
    let axis = null, diff = null, method = 'none';
    const tags = el.tags || {};
    const dt = tags.direction || tags['building:direction'];
    if (dt && !isNaN(+dt)) {
      axis = (+dt % 180 + 180) % 180;
      diff = angDiff180(qibla % 180, axis);
      method = 'osm-tag';
    } else if (polyCoords && polyCoords.length >= 4) {
      const res = buildingQiblaEdge(polyCoords, qibla);
      if (res) { axis = res.angle; diff = res.diff; method = 'edge-analysis'; }
    }
    outMap.set(`${el.type}:${el.id}`, {
      id: el.id,
      osmType: el.type,
      name: pickNameFromTags(tags) || buildTagsAddressFallbackName(tags, el.id),
      lat: lat0,
      lng: lng0,
      qibla, axis, diff, method,
      status: diff!==null ? (diff<=tol ? 'correct' : 'wrong') : 'unknown'
    });
  }
}

async function fetchCompareSide(side) {
  const input = document.getElementById(`cmp-${side}-input`);
  const levelEl = document.getElementById(`cmp-${side}-level`);
  const statusEl = document.getElementById(`cmp-${side}-status`);
  const nameEl = document.getElementById(`cmp-${side}-name`);
  const btn = document.getElementById(`cmp-${side}-fetch-btn`);
  const v = input?.value?.trim() || '';
  const level = levelEl?.value === 'district' ? 'district' : 'city';
  if (!v || !btn || !statusEl || !nameEl) return;
  const t = uiCopy();

  const mapRef = side === 'a' ? compareDBA : compareDBB;
  btn.disabled = true;
  statusEl.textContent = t.locatingCoords;
  document.getElementById('cmp-progress-wrap').style.display = 'block';
  document.getElementById('cmp-progress-bar').style.width = '10%';
  document.getElementById('cmp-progress-label').textContent = currentLang === 'en' ? `${side.toUpperCase()} · searching "${v}"...` : `${side.toUpperCase()} · "${v}" aranıyor...`;
  document.getElementById('cmp-results').style.display = 'none';

  try {
    const place = await geocodeComparePlace(v, level);
    comparePlaceMeta[side] = place;
    nameEl.textContent = place.label;

    document.getElementById('cmp-progress-bar').style.width = '35%';
    document.getElementById('cmp-progress-label').textContent = currentLang === 'en' ? `${side.toUpperCase()} · calculating total mosque count...` : `${side.toUpperCase()} · Toplam cami sayısı hesaplanıyor...`;

    const totalPromise = fetchAreaMosqueTotal(place).catch(() => null);
    const r = level === 'district' ? 0.022 : 0.036;
    const elements = await fetchBbox(place.lat-r, place.lng-r, place.lat+r, place.lng+r, { retries:1, timeoutMs:22000, backoffMs:650, minInterval:320 });
    document.getElementById('cmp-progress-bar').style.width = '75%';
    document.getElementById('cmp-progress-label').textContent = currentLang === 'en' ? `${side.toUpperCase()} · processing ${elements.length} records...` : `${side.toUpperCase()} · ${elements.length} kayıt işleniyor...`;

    processElementsToCompareMap(elements, mapRef);
    compareAreaTotals[side] = await totalPromise;
    compareLoaded[side] = true;
    statusEl.textContent = currentLang === 'en' ? ` ${compareLevelLabel(level)} loaded · analyzed:${mapRef.size} · total:${compareAreaTotals[side] ?? '—'}` : ` ${compareLevelLabel(level)} yüklendi · analiz:${mapRef.size} · toplam:${compareAreaTotals[side] ?? '—'}`;

    document.getElementById('cmp-progress-bar').style.width = '100%';
    await new Promise(r => setTimeout(r, 280));
    document.getElementById('cmp-progress-wrap').style.display = 'none';
    renderCompare();
  } catch (err) {
    document.getElementById('cmp-progress-wrap').style.display = 'none';
    statusEl.textContent = currentLang === 'en' ? ' Error: ' + err.message : ' Hata: ' + err.message;
    toast(currentLang === 'en' ? 'Error while loading comparison: ' + err.message : 'Karşılaştırma yüklenirken hata: ' + err.message, 5000);
  }
  btn.disabled = false;
}

function clearCompareSide(side) {
  const mapRef = side === 'a' ? compareDBA : compareDBB;
  mapRef.clear();
  compareAreaTotals[side] = null;
  comparePlaceMeta[side] = null;
  compareLoaded[side] = false;
  const nameEl = document.getElementById(`cmp-${side}-name`);
  const statusEl = document.getElementById(`cmp-${side}-status`);
  const input = document.getElementById(`cmp-${side}-input`);
  if (nameEl) nameEl.textContent = '—';
  if (statusEl) statusEl.textContent = '';
  if (input) input.value = '';
  renderCompare();
}

function fillScoreBlock(ab, city, st) {
  document.getElementById(`cmp-${ab}-pct`).textContent  = st.pct!==null ? st.pct+'%' : '—';
  document.getElementById(`cmp-${ab}-label`).textContent = city;
  const g = document.getElementById(`cmp-${ab}-grade`);
  g.textContent = st.grade==='—'?'':
    st.grade==='A'?'A — Mükemmel':st.grade==='B'?'B — İyi':st.grade==='C'?'C — Orta':'D — Zayıf';
  g.className = 'cmp-score-grade'+(st.grade!=='—'?' '+st.grade:'');
  drawSmallDonut(`cmp-${ab}-donut`, st, ab==='a'?'#60a5fa':'#f472b6');
}

function buildBarRow(m) {
  const div = document.createElement('div');
  div.className = 'cmp-bar-row';
  const aVal = m.a ?? 0, bVal = m.b ?? 0;
  const maxVal = Math.max(aVal, bVal, 1);
  const aPct = Math.round(aVal/maxVal*100), bPct = Math.round(bVal/maxVal*100);
  const aWin = m.higherBetter===null ? null : (m.higherBetter ? aVal>=bVal : aVal<=bVal);
  const aC = aWin===null?'rgba(255,255,255,.50)':aWin?'#60a5fa':'#60a5fa66';
  const bC = aWin===null?'rgba(255,255,255,.50)':!aWin?'#f472b6':'#f472b666';
  div.innerHTML = `
    <div class="cmp-bar-label">${m.label}</div>
    <div>
      <div style="font-size:9px;color:rgba(255,255,255,.50);margin-bottom:3px">A: ${m.a!==null&&m.a!==undefined?m.a+(m.unit):'—'}</div>
      <div class="cmp-bar-outer"><div class="cmp-bar-inner" style="width:${aPct}%;background:${aC}">${aPct>20?m.a+(m.unit):''}</div></div>
    </div>
    <div>
      <div style="font-size:9px;color:rgba(255,255,255,.50);margin-bottom:3px">B: ${m.b!==null&&m.b!==undefined?m.b+(m.unit):'—'}</div>
      <div class="cmp-bar-outer"><div class="cmp-bar-inner" style="width:${bPct}%;background:${bC}">${bPct>20?m.b+(m.unit):''}</div></div>
    </div>`;
  return div;
}

function drawSmallDonut(canvasId, st, color) {
  const canvas = document.getElementById(canvasId);
  if (!canvas) return;
  const ctx = canvas.getContext('2d');
  ctx.clearRect(0,0,80,80);
  const cx=40, cy=40, r=34;
  if (!st.withData) {
    ctx.beginPath(); ctx.arc(cx,cy,r,0,Math.PI*2);
    ctx.strokeStyle='#6a9ec9'; ctx.lineWidth=10; ctx.stroke(); return;
  }
  const slices = [
    {val:st.correct, color:color},
    {val:st.wrong,   color:color+'44'},
    {val:st.unknown, color:'#6a9ec9'}
  ].filter(s=>s.val>0);
  let angle = -Math.PI/2;
  const total = st.all;
  for (const s of slices) {
    const sw = (s.val/total)*Math.PI*2;
    ctx.beginPath(); ctx.arc(cx,cy,r,angle,angle+sw);
    ctx.strokeStyle=s.color; ctx.lineWidth=10; ctx.lineCap='butt'; ctx.stroke();
    angle+=sw;
  }
}

function drawRadar(stA, stB) {
  const canvas = document.getElementById('cmp-radar');
  if (!canvas) return;
  const ctx = canvas.getContext('2d');
  ctx.clearRect(0,0,200,200);
  const cx=100, cy=100, r=72;
  // 5 axes: Doğruluk, Mükemmel<5°, Düşük Sapma, Veri Kapsamı, Düşük Maks
  const axes = ['Doğruluk','Mükemmel','Düşük Ort.','Kapsam','Düşük Maks'];
  const n = axes.length;

  function normalize(val, min, max) {
    if (val===null||val===undefined) return 0;
    return Math.max(0, Math.min(1, (val-min)/(max-min)));
  }

  const aScores = [
    normalize(stA.pct,0,100),
    normalize(stA.perfect,0,Math.max(stA.perfect,stB?.perfect??0,1)),
    normalize(stA.avg!==null?90-stA.avg:0,0,90),
    normalize(stA.withData,0,Math.max(stA.withData,stB?.withData??0,1)),
    normalize(stA.max!==null?90-stA.max:0,0,90),
  ];
  const bScores = stB ? [
    normalize(stB.pct,0,100),
    normalize(stB.perfect,0,Math.max(stA.perfect,stB.perfect,1)),
    normalize(stB.avg!==null?90-stB.avg:0,0,90),
    normalize(stB.withData,0,Math.max(stA.withData,stB.withData,1)),
    normalize(stB.max!==null?90-stB.max:0,0,90),
  ] : null;

  // Draw grid rings
  for (let ring=1; ring<=4; ring++) {
    ctx.beginPath();
    for (let i=0; i<n; i++) {
      const angle = (i/n)*Math.PI*2 - Math.PI/2;
      const x = cx + Math.cos(angle)*r*(ring/4);
      const y = cy + Math.sin(angle)*r*(ring/4);
      i===0 ? ctx.moveTo(x,y) : ctx.lineTo(x,y);
    }
    ctx.closePath();
    ctx.strokeStyle = '#6a9ec9'; ctx.lineWidth=1; ctx.stroke();
  }

  // Draw axes
  for (let i=0; i<n; i++) {
    const angle = (i/n)*Math.PI*2 - Math.PI/2;
    ctx.beginPath();
    ctx.moveTo(cx, cy);
    ctx.lineTo(cx+Math.cos(angle)*r, cy+Math.sin(angle)*r);
    ctx.strokeStyle='#6a9ec9'; ctx.lineWidth=1; ctx.stroke();
    // Labels
    const lx = cx+Math.cos(angle)*(r+14), ly = cy+Math.sin(angle)*(r+14);
    ctx.fillStyle='rgba(255,255,255,.50)'; ctx.font='9px Manrope,monospace';
    ctx.textAlign='center'; ctx.textBaseline='middle';
    ctx.fillText(axes[i], lx, ly);
  }

  // Draw city B polygon first (under A)
  if (bScores) {
    ctx.beginPath();
    for (let i=0; i<n; i++) {
      const angle = (i/n)*Math.PI*2 - Math.PI/2;
      const x = cx + Math.cos(angle)*r*bScores[i];
      const y = cy + Math.sin(angle)*r*bScores[i];
      i===0 ? ctx.moveTo(x,y) : ctx.lineTo(x,y);
    }
    ctx.closePath();
    ctx.fillStyle='rgba(244,114,182,.12)'; ctx.fill();
    ctx.strokeStyle='#f472b6'; ctx.lineWidth=2; ctx.stroke();
  }

  // Draw city A polygon
  ctx.beginPath();
  for (let i=0; i<n; i++) {
    const angle = (i/n)*Math.PI*2 - Math.PI/2;
    const x = cx + Math.cos(angle)*r*aScores[i];
    const y = cy + Math.sin(angle)*r*aScores[i];
    i===0 ? ctx.moveTo(x,y) : ctx.lineTo(x,y);
  }
  ctx.closePath();
  ctx.fillStyle='rgba(96,165,250,.12)'; ctx.fill();
  ctx.strokeStyle='#60a5fa'; ctx.lineWidth=2; ctx.stroke();

  // Dots
  [aScores, bScores].forEach((scores, si) => {
    if (!scores) return;
    const col = si===0?'#60a5fa':'#f472b6';
    scores.forEach((v,i) => {
      const angle = (i/n)*Math.PI*2 - Math.PI/2;
      ctx.beginPath();
      ctx.arc(cx+Math.cos(angle)*r*v, cy+Math.sin(angle)*r*v, 3, 0, Math.PI*2);
      ctx.fillStyle=col; ctx.fill();
    });
  });
}

// Re-render comparison when tolerance changes or new data comes
// (called from recompute when modal is open)

function renderCompare() {
  const isEn = currentLang === 'en';
  if (!compareLoaded.a && !compareLoaded.b) {
    document.getElementById('cmp-results').style.display = 'none';
    return;
  }
  const stA = compareLoaded.a ? computeStats(compareDBA) : computeStats(new Map());
  const stB = compareLoaded.b ? computeStats(compareDBB) : null;
  const nameA = comparePlaceMeta.a?.label || 'A';
  const nameB = comparePlaceMeta.b?.label || 'B';

  document.getElementById('cmp-results').style.display = 'flex';
  document.getElementById('cmp-tol').textContent = tol + '°';
  document.getElementById('cmp-a-name').textContent = compareLoaded.a ? nameA : '—';
  document.getElementById('cmp-b-name').textContent = compareLoaded.b ? nameB : '—';

  // ── Score blocks
  fillScoreBlock('a', compareLoaded.a ? nameA : '—', stA);
  fillScoreBlock('b', compareLoaded.b ? nameB : '—', stB || computeStats(new Map()));

  // ── Winner badge
  const badge = document.getElementById('cmp-winner-badge');
  if (stB && stA.pct !== null && stB.pct !== null) {
    const diff = stA.pct - stB.pct;
    if (Math.abs(diff) <= 2)     { badge.textContent = isEn ? ' Tie' : ' Beraberlik';    badge.className = 'cmp-winner-badge tie'; }
    else if (diff > 0)           { badge.textContent = isEn ? ` ${nameA} leads` : ` ${nameA} önde`; badge.className = 'cmp-winner-badge a'; }
    else                         { badge.textContent = isEn ? ` ${nameB} leads` : ` ${nameB} önde`; badge.className = 'cmp-winner-badge b'; }
  } else {
    badge.textContent = compareLoaded.a && !compareLoaded.b ? (isEn ? 'Waiting for B →' : 'B bekleniyor →') : (!compareLoaded.a && compareLoaded.b ? (isEn ? 'Waiting for A →' : 'A bekleniyor →') : '');
    badge.className = 'cmp-winner-badge tie';
  }

  // ── Radar chart
  drawRadar(stA, stB);

  // ── Bar metrics
  const barsEl = document.getElementById('cmp-bars');
  barsEl.innerHTML = '';
  const metrics = [
    { label:isEn?'Accuracy %':'Doğruluk %',   a:stA.pct,     b:stB?.pct,     unit:'%', higherBetter:true  },
    { label:isEn?'Avg. Deviation':'Ort. Sapma',   a:stA.avg!==null?+stA.avg.toFixed(1):null, b:stB?.avg!==null?+stB.avg.toFixed(1):null, unit:'°', higherBetter:false },
    { label:isEn?'Max. Deviation':'Maks. Sapma',  a:stA.max!==null?+stA.max.toFixed(1):null, b:stB?.max!==null?+stB.max.toFixed(1):null, unit:'°', higherBetter:false },
    { label:isEn?'Perfect <5°':'Mükemmel <5°', a:stA.perfect,  b:stB?.perfect, unit:'', higherBetter:true  },
    { label:isEn?'Analyzed Mosques':'Analiz Cami',  a:stA.all,      b:stB?.all,     unit:'', higherBetter:null  },
    { label:isEn?'Total Mosques (OSM Area)':'Toplam Cami (OSM Alan)', a:compareAreaTotals.a, b:compareAreaTotals.b, unit:'', higherBetter:null  },
  ];
  metrics.forEach(m => barsEl.appendChild(buildBarRow(m)));

  // ── Detail table
  const tbl = document.getElementById('cmp-table');
  const fmtPct = v => v!==null&&v!==undefined ? v+'%' : '—';
  const fmtDeg = v => v!==null&&v!==undefined ? v.toFixed(1)+'°' : '—';
  const rows = [
    [isEn?'Region':'Bölge', compareLoaded.a ? nameA : '—', compareLoaded.b ? nameB : '—'],
    [isEn?'Region Type':'Bölge Tipi', comparePlaceMeta.a?.level === 'district' ? (isEn?'District':'İlçe') : (compareLoaded.a ? (isEn?'City':'Şehir') : '—'), comparePlaceMeta.b?.level === 'district' ? (isEn?'District':'İlçe') : (compareLoaded.b ? (isEn?'City':'Şehir') : '—')],
    [isEn?'Total Mosques (OSM Area)':'Toplam Cami (OSM Alan)', compareAreaTotals.a ?? '—', compareAreaTotals.b ?? '—'],
    [isEn?'Analyzed Mosques':'Analiz Cami', stA.all, stB?.all ?? '—'],
    [isEn?'With Data':'Veri Olan', stA.withData, stB?.withData ?? '—'],
    [isEn?'Aligned':'Doğru Yön', stA.correct, stB?.correct ?? '—'],
    [isEn?'Deviation':'Sapma Var', stA.wrong, stB?.wrong ?? '—'],
    [isEn?'No Data':'Veri Yok', stA.unknown, stB?.unknown ?? '—'],
    [isEn?'Accuracy':'Doğruluk', fmtPct(stA.pct), fmtPct(stB?.pct)],
    [isEn?'Grade':'Not', stA.grade, stB?.grade ?? '—'],
    [isEn?'Avg. Deviation':'Ort. Sapma', fmtDeg(stA.avg), fmtDeg(stB?.avg)],
    [isEn?'Median Deviation':'Medyan Sapma', fmtDeg(stA.median), fmtDeg(stB?.median)],
    [isEn?'Min. Deviation':'Min. Sapma', fmtDeg(stA.min), fmtDeg(stB?.min)],
    [isEn?'Max. Deviation':'Maks. Sapma', fmtDeg(stA.max), fmtDeg(stB?.max)],
    [isEn?'Perfect (<5°)':'Mükemmel (<5°)', stA.perfect, stB?.perfect ?? '—'],
  ];

  // Highlight winner in each numeric row
  const numericRows = new Set([isEn?'Total Mosques (OSM Area)':'Toplam Cami', isEn?'With Data':'Veri Olan', isEn?'Aligned':'Doğru Yön', isEn?'Perfect (<5°)':'Mükemmel (<5°)']);
  const lowerBetterRows = new Set([isEn?'Avg. Deviation':'Ort. Sapma', isEn?'Median Deviation':'Medyan Sapma', isEn?'Min. Deviation':'Min. Sapma', isEn?'Max. Deviation':'Maks. Sapma', isEn?'Deviation':'Sapma Var']);

  tbl.innerHTML = `<table class="cmp-tbl">
    <thead>
      <tr>
        <th>${isEn ? 'Metric' : 'Metrik'}</th>
        <th style="color:#60a5fa">A: ${escHtml(compareLoaded.a ? nameA : '—')}</th>
        <th style="color:#f472b6">B: ${escHtml(compareLoaded.b ? nameB : '—')}</th>
      </tr>
    </thead>
    <tbody>
      ${rows.map(([label, va, vb]) => {
        let aStyle = 'color:#e8e4d8', bStyle = 'color:#e8e4d8';
        if (stB) {
          const aNum = parseFloat(va), bNum = parseFloat(vb);
          if (!isNaN(aNum) && !isNaN(bNum) && aNum !== bNum) {
            const aWins = lowerBetterRows.has(label) ? aNum < bNum : aNum > bNum;
            if (aWins) { aStyle='color:#60a5fa;font-weight:700'; bStyle='color:rgba(255,255,255,.50)'; }
            else       { bStyle='color:#f472b6;font-weight:700'; aStyle='color:rgba(255,255,255,.50)'; }
          }
        }
        return `<tr>
          <td style="color:rgba(255,255,255,.50)">${escHtml(label)}</td>
          <td style="${aStyle}">${escHtml(va)}</td>
          <td style="${bStyle}">${escHtml(vb)}</td>
        </tr>`;
      }).join('')}
    </tbody>
  </table>`;
}



// ══════════════════════════════════════════════════════════════
//  HISTORICAL ANALYSIS (Adım 4)
// ══════════════════════════════════════════════════════════════

// Period definitions
const PERIODS = {
  ottoman: { label:'Osmanlı',      range:[0,    1922], color:'#a78bfa', cls:'ottoman' },
  early:   { label:'Erken Cum.',   range:[1923, 1950], color:'#fbbf24', cls:'early'   },
  mid:     { label:'Orta Dönem',   range:[1951, 2000], color:'#60a5fa', cls:'mid'     },
  modern:  { label:'Modern',       range:[2001, 9999], color:'#4ade80', cls:'modern'  },
  unknown: { label:'Bilinmiyor',   range:null,         color:'rgba(255,255,255,.50)', cls:'unknown' },
};

function historyPeriodLabel(key) {
  if (currentLang !== 'en') return PERIODS[key]?.label || '';
  return ({
    ottoman: 'Ottoman',
    early: 'Early Republic',
    mid: 'Mid Period',
    modern: 'Modern',
    unknown: 'Unknown'
  })[key] || PERIODS[key]?.label || '';
}

let historyModeActive = false;
let histPeriodFilter = 'all';

// Parse OSM date tags to year (handles "1453", "1453-04", "1890s", "ca.1800" etc.)
function parseYear(tag) {
  if (!tag) return null;
  const clean = String(tag).replace(/[caCa. ]/g,'');
  // try full match
  const m = clean.match(/(\d{4})/);
  if (m) {
    const y = parseInt(m[1]);
    return (y > 600 && y <= 2030) ? y : null;
  }
  return null;
}

function classifyPeriod(year) {
  if (year === null) return 'unknown';
  if (year <= 1922) return 'ottoman';
  if (year <= 1950) return 'early';
  if (year <= 2000) return 'mid';
  return 'modern';
}

function getPeriodColor(period) {
  return PERIODS[period]?.color ?? 'rgba(255,255,255,.50)';
}

// Enrich each mosque in DB with period info
function enrichWithPeriod() {
  mosqueDB.forEach(m => {
    if (m.period !== undefined) return; // already done
    const year = parseYear(m.startDate);
    m.year = year;
    m.period = classifyPeriod(year);
  });
}

function toggleHistoryMode() {
  historyModeActive = !historyModeActive;
  const btn = document.getElementById('btn-history');
  btn.classList.toggle('active', historyModeActive);

  if (historyModeActive) {
    document.getElementById('hist-overlay').classList.add('show');
    enrichWithPeriod();
    renderHistoryModal();
    // Switch map colors to period mode
    applyPeriodColors();
  } else {
    closeHistoryMode();
  }
}

function closeHistoryMode() {
  historyModeActive = false;
  document.getElementById('hist-overlay').classList.remove('show');
  document.getElementById('btn-history').classList.remove('active');
  histPeriodFilter = 'all';
  // Restore normal colors
  renderAll();
}

function histOverlayClick(e) {
  if (e.target === document.getElementById('hist-overlay')) closeHistoryMode();
}

// Re-color map markers by period instead of correct/wrong
function applyPeriodColors() {
  enrichWithPeriod();
  // Re-render with period colors override
  renderLayers.forEach(l => { try{map.removeLayer(l);}catch{} });
  renderLayers = [];

  const bounds = map.getBounds().pad(0.1);
  const visible = [...mosqueDB.values()].filter(m => bounds.contains([m.lat, m.lng]));

  for (const m of visible) {
    const col = getPeriodColor(m.period);
    const dimmed = histPeriodFilter !== 'all' && m.period !== histPeriodFilter;
    const opacity = dimmed ? 0.12 : 0.95;

    if (m.polyCoords) {
      const poly = L.polygon(m.polyCoords, {
        color:col, weight:1.5, fillColor:col, fillOpacity:dimmed?0.02:0.08, opacity:dimmed?0.15:0.45
      }).addTo(map);
      poly.on('click', () => handleMosqueClick(m));
      renderLayers.push(poly);
    }

    const qEnd = destination(m.lat, m.lng, m.qibla, 200);
    renderLayers.push(L.polyline([[m.lat,m.lng],[qEnd.lat,qEnd.lng]], {
      color:'#c9a84c', weight:1.5, opacity:dimmed?0.08:0.5, dashArray:'6 5'
    }).addTo(map));

    if (m.axis !== null && !dimmed) {
      const fd = closestDirection(m.axis, m.qibla);
      const e1 = destination(m.lat, m.lng, fd, 90);
      const e2 = destination(m.lat, m.lng, (fd+180)%360, 90);
      renderLayers.push(L.polyline([[e2.lat,e2.lng],[e1.lat,e1.lng]], {
        color:col, weight:2.5, opacity:0.9
      }).addTo(map));
    }

    const mk = L.circleMarker([m.lat,m.lng], {
      radius:5, fillColor:col, color:'#164773', weight:1.5, fillOpacity:opacity
    }).addTo(map);
    mk.mosque = m;
    mk.on('click', () => handleMosqueClick(m));
    renderLayers.push(mk);
  }
}

function makeHistoryPopup(m) {
  const col = getPeriodColor(m.period);
  const period = PERIODS[m.period];
  const periodLabel = historyPeriodLabel(m.period);
  const yearStr = m.year
    ? (currentLang === 'en' ? `${m.year}` : `${m.year} yılı`)
    : (currentLang === 'en' ? 'Unknown date' : 'Tarih bilinmiyor');
  const statusStr = m.status==='correct'
    ? ` ${currentLang === 'en' ? 'Aligned' : 'Doğru'}`
    : m.status==='wrong'
      ? ` ${currentLang === 'en' ? 'Deviation' : 'Sapma'}`
      : ` ${currentLang === 'en' ? 'No data' : 'Veri yok'}`;
  return `<div class="p-name">${escHtml(m.name)}</div>
    <div class="p-row"><span class="p-k">${currentLang === 'en' ? 'Period' : 'Dönem'}</span><span style="color:${col};font-weight:700">${periodLabel}</span></div>
    <div class="p-row"><span class="p-k">${currentLang === 'en' ? 'Construction' : 'İnşaat'}</span><span class="p-v">${yearStr}</span></div>
    <div class="p-row"><span class="p-k">${currentLang === 'en' ? 'Status' : 'Durum'}</span><span class="p-v">${statusStr}</span></div>
    <div class="p-row"><span class="p-k">${currentLang === 'en' ? 'Qibla' : 'Kıble'}</span><span class="p-v">${m.qibla.toFixed(1)}°</span></div>
    ${m.diff!==null?`<div class="p-row"><span class="p-k">${currentLang === 'en' ? 'Deviation' : 'Sapma'}</span><span class="p-v">${m.diff.toFixed(1)}°</span></div>`:''}`;
}

// Compute per-period stats
function computePeriodStats() {
  const stats = {};
  for (const key of Object.keys(PERIODS)) {
    stats[key] = { count:0, withData:0, correct:0, wrong:0, diffs:[], years:[] };
  }
  mosqueDB.forEach(m => {
    const s = stats[m.period];
    s.count++;
    if (m.diff !== null) {
      s.withData++;
      if (m.status === 'correct') s.correct++;
      else s.wrong++;
      s.diffs.push(m.diff);
    }
    if (m.year) s.years.push(m.year);
  });
  // Compute derived
  for (const key of Object.keys(stats)) {
    const s = stats[key];
    s.pct = s.withData ? Math.round(s.correct / s.withData * 100) : null;
    s.avg = s.diffs.length ? s.diffs.reduce((a,b)=>a+b,0)/s.diffs.length : null;
    s.max = s.diffs.length ? Math.max(...s.diffs) : null;
    const sorted = [...s.diffs].sort((a,b)=>a-b);
    s.median = sorted.length ? sorted[Math.floor(sorted.length/2)] : null;
    s.yearMin = s.years.length ? Math.min(...s.years) : null;
    s.yearMax = s.years.length ? Math.max(...s.years) : null;
  }
  return stats;
}

function renderHistoryModal() {
  enrichWithPeriod();
  const stats = computePeriodStats();
  histPeriodFilter = histPeriodFilter || 'all';
  updateHistChips();
  renderHistCards(stats);
  drawHistBarChart(stats);
  drawHistScatter();
  renderHistTable(stats);
  renderHistList();
}

function updateHistChips() {
  document.querySelectorAll('.hist-chip').forEach(c => {
    c.classList.toggle('active', c.dataset.period === histPeriodFilter);
  });
}

function filterPeriod(period) {
  histPeriodFilter = period;
  updateHistChips();
  renderHistList();
  if (historyModeActive) applyPeriodColors();
  // Highlight selected card
  document.querySelectorAll('.hist-card').forEach(c => {
    c.style.transform = c.dataset.period === period || period === 'all' ? '' : 'scale(.97)';
    c.style.opacity = c.dataset.period === period || period === 'all' ? '1' : '.45';
  });
}

function renderHistCards(stats) {
  const el = document.getElementById('hist-cards');
  const order = ['ottoman','early','mid','modern','unknown'];
  el.innerHTML = order.map(key => {
    const s = stats[key];
    const p = PERIODS[key];
    const periodLabel = historyPeriodLabel(key);
    const pctStr = s.pct !== null ? s.pct + '%' : '—';
    const avgStr = s.avg !== null
      ? (currentLang === 'en' ? `${s.avg.toFixed(1)}° avg.` : `${s.avg.toFixed(1)}° ort.`)
      : (currentLang === 'en' ? 'no data' : 'veri yok');
    return `<div class="hist-card ${key}" data-period="${key}" onclick="filterPeriod('${key}')" style="cursor:pointer">
      <div class="hist-card-period">${periodLabel}</div>
      <div class="hist-card-count">${s.count}</div>
      <div class="hist-card-pct">${pctStr} ${currentLang === 'en' ? 'aligned' : 'doğru'}</div>
      <div class="hist-card-avg">${avgStr}</div>
    </div>`;
  }).join('');
}

function drawHistBarChart(stats) {
  const canvas = document.getElementById('hist-chart');
  canvas.width = canvas.offsetWidth || 800;
  const ctx = canvas.getContext('2d');
  ctx.clearRect(0,0,canvas.width,canvas.height);

  const order = ['ottoman','early','mid','modern'];
  const W = canvas.width, H = canvas.height;
  const pad = {l:50, r:20, t:16, b:36};
  const chartW = W - pad.l - pad.r;
  const chartH = H - pad.t - pad.b;
  const barW = Math.floor(chartW / order.length * 0.55);
  const gap = Math.floor(chartW / order.length);

  // Grid lines
  for (let pct = 0; pct <= 100; pct += 25) {
    const y = pad.t + chartH - (pct/100)*chartH;
    ctx.strokeStyle = '#275d8d'; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(pad.l, y); ctx.lineTo(W-pad.r, y); ctx.stroke();
    ctx.fillStyle = 'rgba(255,255,255,.50)'; ctx.font = '9px Manrope,monospace';
    ctx.textAlign = 'right';
    ctx.fillText(pct+'%', pad.l-6, y+3);
  }

  order.forEach((key, i) => {
    const s = stats[key];
    const p = PERIODS[key];
    const x = pad.l + i*gap + (gap - barW)/2;
    const pct = s.pct ?? 0;
    const barH = (pct/100) * chartH;
    const y = pad.t + chartH - barH;

    // Bar background
    ctx.fillStyle = '#225786';
    ctx.fillRect(x, pad.t, barW, chartH);

    // Bar fill with gradient
    const grad = ctx.createLinearGradient(x, y, x, pad.t+chartH);
    grad.addColorStop(0, p.color);
    grad.addColorStop(1, p.color+'55');
    ctx.fillStyle = grad;
    ctx.fillRect(x, y, barW, barH);

    // Average deviation overlay (secondary bar, red scale)
    if (s.avg !== null) {
      const avgNorm = Math.min(s.avg / 45, 1);
      const avgBarH = avgNorm * chartH;
      ctx.fillStyle = 'rgba(248,113,113,0.25)';
      ctx.fillRect(x + barW + 3, pad.t + chartH - avgBarH, 5, avgBarH);
    }

    // Label
    ctx.fillStyle = '#e8e4d8'; ctx.font = 'bold 11px Manrope,monospace';
    ctx.textAlign = 'center';
    if (pct > 0) ctx.fillText(pct+'%', x + barW/2, y - 5);

    // Period name
    ctx.fillStyle = p.color; ctx.font = '9px Manrope,monospace';
    ctx.fillText(p.label, x + barW/2, H - 6);

    // Count
    ctx.fillStyle = 'rgba(255,255,255,.50)'; ctx.font = '8px Manrope,monospace';
    ctx.fillText('n='+s.count, x + barW/2, H - 18);
  });

  // Legend: red bar = avg deviation
  ctx.fillStyle = 'rgba(248,113,113,0.5)';
  ctx.fillRect(pad.l, pad.t + 2, 8, 8);
  ctx.fillStyle = 'rgba(255,255,255,.50)'; ctx.font = '8px Manrope,monospace'; ctx.textAlign = 'left';
  ctx.fillText(currentLang === 'en' ? '■ avg. deviation (secondary)' : '■ ort. sapma (yardımcı)', pad.l + 12, pad.t + 10);
}

function drawHistScatter() {
  const canvas = document.getElementById('hist-scatter');
  canvas.width = canvas.offsetWidth || 800;
  const ctx = canvas.getContext('2d');
  ctx.clearRect(0, 0, canvas.width, canvas.height);

  // Collect points: {year, diff, period}
  const points = [];
  mosqueDB.forEach(m => {
    if (m.year && m.diff !== null) points.push({year:m.year, diff:m.diff, period:m.period});
  });
  if (!points.length) {
    ctx.fillStyle = 'rgba(255,255,255,.50)'; ctx.font = '11px Manrope,monospace'; ctx.textAlign = 'center';
    ctx.fillText(currentLang === 'en' ? 'No mosques with date + deviation data found' : 'Tarih + sapma verisi olan cami bulunamadı', canvas.width/2, canvas.height/2);
    return;
  }

  const W = canvas.width, H = canvas.height;
  const pad = {l:44, r:16, t:12, b:30};
  const chartW = W-pad.l-pad.r, chartH = H-pad.t-pad.b;

  const years = points.map(p=>p.year);
  const minY = Math.min(...years), maxY = Math.max(...years, minY+1);
  const maxDiff = Math.max(...points.map(p=>p.diff), 1);

  // Grid
  for (let d=0; d<=45; d+=15) {
    const y = pad.t + chartH - (d/maxDiff)*chartH;
    ctx.strokeStyle='#275d8d'; ctx.lineWidth=1;
    ctx.beginPath(); ctx.moveTo(pad.l,y); ctx.lineTo(W-pad.r,y); ctx.stroke();
    ctx.fillStyle='rgba(255,255,255,.50)'; ctx.font='8px Manrope,monospace'; ctx.textAlign='right';
    ctx.fillText(d+'°', pad.l-4, y+3);
  }

  // Tolerance line
  const tolY = pad.t + chartH - (tol/maxDiff)*chartH;
  ctx.strokeStyle='rgba(201,168,76,.35)'; ctx.lineWidth=1; ctx.setLineDash([4,4]);
  ctx.beginPath(); ctx.moveTo(pad.l,tolY); ctx.lineTo(W-pad.r,tolY); ctx.stroke();
  ctx.setLineDash([]);
  ctx.fillStyle='rgba(201,168,76,.5)'; ctx.font='8px Manrope,monospace'; ctx.textAlign='left';
  ctx.fillText((currentLang === 'en' ? 'tolerance ' : 'tolerans ')+tol+'°', pad.l+4, tolY-3);

  // X axis years
  const yearStep = Math.ceil((maxY-minY)/5 / 50)*50 || 50;
  for (let y=Math.ceil(minY/yearStep)*yearStep; y<=maxY; y+=yearStep) {
    const x = pad.l + ((y-minY)/(maxY-minY))*chartW;
    ctx.fillStyle='rgba(255,255,255,.50)'; ctx.font='8px Manrope,monospace'; ctx.textAlign='center';
    ctx.fillText(y, x, H-6);
  }

  // Points
  for (const pt of points) {
    const x = pad.l + ((pt.year-minY)/Math.max(maxY-minY,1))*chartW;
    const y = pad.t + chartH - (pt.diff/maxDiff)*chartH;
    const col = getPeriodColor(pt.period);
    ctx.beginPath(); ctx.arc(x, y, 3.5, 0, Math.PI*2);
    ctx.fillStyle = col+'cc'; ctx.fill();
    ctx.strokeStyle = col; ctx.lineWidth = 0.8; ctx.stroke();
  }

  // Trend line (linear regression)
  if (points.length > 3) {
    const n = points.length;
    const sx = points.reduce((a,p)=>a+p.year,0);
    const sy = points.reduce((a,p)=>a+p.diff,0);
    const sxy = points.reduce((a,p)=>a+p.year*p.diff,0);
    const sxx = points.reduce((a,p)=>a+p.year*p.year,0);
    const slope = (n*sxy - sx*sy) / (n*sxx - sx*sx);
    const intercept = (sy - slope*sx) / n;
    const x1=pad.l, y1=pad.t+chartH-(((slope*minY+intercept)/maxDiff)*chartH);
    const x2=W-pad.r, y2=pad.t+chartH-(((slope*maxY+intercept)/maxDiff)*chartH);
    ctx.strokeStyle='rgba(255,255,255,.2)'; ctx.lineWidth=1.5; ctx.setLineDash([3,5]);
    ctx.beginPath(); ctx.moveTo(x1,y1); ctx.lineTo(x2,y2); ctx.stroke();
    ctx.setLineDash([]);
    // Trend direction label
    const trendDir = slope > 0.01
      ? (currentLang === 'en' ? '↑ Deviation increasing' : '↑ Sapma artıyor')
      : slope < -0.01
        ? (currentLang === 'en' ? '↓ Deviation decreasing' : '↓ Sapma azalıyor')
        : (currentLang === 'en' ? '→ Stable' : '→ Sabit');
    ctx.fillStyle='rgba(255,255,255,.5)'; ctx.font='9px Manrope,monospace'; ctx.textAlign='right';
    ctx.fillText(trendDir, W-pad.r-4, pad.t+10);
  }
}

function renderHistTable(stats) {
  const el = document.getElementById('hist-table');
  const order = ['ottoman','early','mid','modern','unknown'];
  el.innerHTML = `<table class="hist-tbl">
    <thead><tr>
      <th>${currentLang === 'en' ? 'Period' : 'Dönem'}</th><th>${currentLang === 'en' ? 'Date Range' : 'Tarih Aralığı'}</th><th>${currentLang === 'en' ? 'Mosques' : 'Cami'}</th>
      <th>${currentLang === 'en' ? 'Accuracy' : 'Doğruluk'}</th><th>${currentLang === 'en' ? 'Avg. Deviation' : 'Ort. Sapma'}</th><th>${currentLang === 'en' ? 'Median Deviation' : 'Med. Sapma'}</th><th>${currentLang === 'en' ? 'Max.' : 'Maks.'}</th>
    </tr></thead>
    <tbody>${order.map(key => {
      const s = stats[key]; const p = PERIODS[key];
      const range = key==='unknown' ? '—' :
        (s.yearMin && s.yearMax ? s.yearMin+(s.yearMin!==s.yearMax?'–'+s.yearMax:'') : p.range?p.range[0]+'–'+(p.range[1]===9999?(currentLang === 'en' ? 'today' : 'bugün'):p.range[1]):'—');
      return `<tr>
        <td><span class="hist-period-badge ${key}">${historyPeriodLabel(key)}</span></td>
        <td style="color:rgba(255,255,255,.50)">${range}</td>
        <td>${s.count}</td>
        <td style="color:${p.color};font-weight:700">${s.pct!==null?s.pct+'%':'—'}</td>
        <td>${s.avg!==null?s.avg.toFixed(1)+'°':'—'}</td>
        <td>${s.median!==null?s.median.toFixed(1)+'°':'—'}</td>
        <td style="color:#f87171">${s.max!==null?s.max.toFixed(1)+'°':'—'}</td>
      </tr>`;
    }).join('')}</tbody>
  </table>`;
}

function renderHistList() {
  const el = document.getElementById('hist-list');
  const label = document.getElementById('hist-list-label');
  const period = histPeriodFilter;

  let items = [...mosqueDB.values()];
  if (period !== 'all') items = items.filter(m => m.period === period);

  // Sort by diff descending (worst first), then unknown, then no year
  items.sort((a,b) => {
    if (a.diff===null && b.diff!==null) return 1;
    if (a.diff!==null && b.diff===null) return -1;
    if (a.diff===null && b.diff===null) return 0;
    return b.diff - a.diff;
  });

  const periodLabel = period === 'all'
    ? (currentLang === 'en' ? 'all periods' : 'tüm dönemler')
    : historyPeriodLabel(period);
  label.textContent = currentLang === 'en'
    ? `${periodLabel} — ${items.length} mosques (worst to best)`
    : `${periodLabel} — ${items.length} cami (en kötüden iyiye)`;

  if (!items.length) {
    el.innerHTML = `<div style="color:rgba(255,255,255,.50);font-size:11px;padding:12px">${currentLang === 'en' ? 'No mosques found in this period' : 'Bu dönemde cami bulunamadı'}</div>`;
    return;
  }

  el.innerHTML = items.slice(0, 80).map(m => {
    const col = m.status==='correct'?'#4ade80':m.status==='wrong'?'#f87171':'#fbbf24';
    const pCol = getPeriodColor(m.period);
    const yearStr = m.year ? m.year : '?';
    return `<div class="hist-list-item" onclick="focusAndAnimate(${m.lat},${m.lng},'${getMosqueKey(m)}')">
      <div class="hist-list-dot" style="background:${pCol}"></div>
      <div class="hist-list-name">${escHtml(m.name)}</div>
      <div class="hist-list-year" style="color:${pCol}">${yearStr}</div>
      <div class="hist-list-diff" style="color:${col}">${m.diff!==null?m.diff.toFixed(1)+'°':'—'}</div>
    </div>`;
  }).join('');
}

function focusAndAnimate(lat, lng, id) {
  const key = String(id || '');
  const m = mosqueDB.get(key) || [...mosqueDB.values()].find(x => getMosqueKey(x) === key || String(x.id) === key);
  if (!m) return;
  map.setView([lat, lng], 17, {animate:true});
  handleMosqueClick(m);
}

// History mode is integrated directly into renderAll() and recompute()
// via typeof historyModeActive checks above.

// Canvas resize: redraw charts when modal becomes visible
document.getElementById('hist-modal').addEventListener('click', () => {
  // noop — charts draw on open
});



// ══════════════════════════════════════════════════════════════
//  EXPORT & HASH ROUTING (Adım 8)
// ══════════════════════════════════════════════════════════════

// ── Hash routing: #cityname/lat/lng/zoom
// Format: #istanbul/41.015/28.979/14  (URL-encoded city name)

let _hashUpdating = false; // prevent feedback loop

function buildShareUrl() {
  if (!map) return location.href;
  const c = map.getCenter();
  const z = map.getZoom();
  const city = encodeURIComponent(currentCity || '');
  const hash = `${city}/${c.lat.toFixed(4)}/${c.lng.toFixed(4)}/${z}`;
  return `${location.origin}${location.pathname}#${hash}`;
}

function updateHashFromMap() {
  if (!map || _hashUpdating) return;
  const c = map.getCenter();
  const z = map.getZoom();
  const city = encodeURIComponent(currentCity || '');
  const hash = `${city}/${c.lat.toFixed(4)}/${c.lng.toFixed(4)}/${z}`;
  history.replaceState(null, '', `#${hash}`);
}

function parseHash() {
  const hash = location.hash.slice(1);
  if (!hash) return null;
  const parts = hash.split('/');
  if (parts.length < 4) return null;
  try {
    return {
      city: decodeURIComponent(parts[0]),
      lat:  parseFloat(parts[1]),
      lng:  parseFloat(parts[2]),
      zoom: parseInt(parts[3])
    };
  } catch { return null; }
}

// ── Export modal
function openExport() {
  gaTrack('export_open', {
    city: currentCity || '',
    total: mosqueDB.size
  });
  document.getElementById('exp-overlay').classList.add('show');
  document.getElementById('btn-export').classList.add('active');
  // Fill share URL
  document.getElementById('exp-url-input').value = buildShareUrl();
  // Fill summary
  renderExportSummary();
}

function closeExport() {
  document.getElementById('exp-overlay').classList.remove('show');
  document.getElementById('btn-export').classList.remove('active');
}

function expOverlayClick(e) {
  if (e.target === document.getElementById('exp-overlay')) closeExport();
}

// ── Business / monetization modal (no-auth flows)
function openBiz() {
  document.getElementById('biz-overlay').classList.add('show');
  document.getElementById('btn-biz').classList.add('active');
}

function closeBiz() {
  document.getElementById('biz-overlay').classList.remove('show');
  document.getElementById('btn-biz').classList.remove('active');
}

function bizOverlayClick(e) {
  if (e.target === document.getElementById('biz-overlay')) closeBiz();
}

function openLab() {
  document.getElementById('lab-overlay').classList.add('show');
  document.getElementById('btn-lab').classList.add('active');
  renderLab();
}
function closeLab() {
  document.getElementById('lab-overlay').classList.remove('show');
  document.getElementById('btn-lab').classList.remove('active');
}
function labOverlayClick(e) {
  if (e.target === document.getElementById('lab-overlay')) closeLab();
}

function generateInsights() {
  const t = uiCopy();
  const all = [...mosqueDB.values()];
  if (!all.length) return [];
  const withData = all.filter(m => m.diff != null);
  const avg = withData.length ? (withData.reduce((s,m)=>s+m.diff,0)/withData.length) : null;
  const low = all.filter(m => (m.confidence || 0) < 55).length;
  const converted = all.filter(m => m.convertedFrom?.converted).length;
  const unnamed = all.filter(m => isPlaceholderMosqueName(m.name)).length;
  const manualPending = all.filter(m => getManualAxisRecord(m)?.moderation?.status === 'pending').length;
  return [
    [t.totalMosques, all.length],
    [t.dataCoverage, withData.length ? `${Math.round(withData.length/all.length*100)}%` : '0%'],
    [t.avgDeviation, avg != null ? `${avg.toFixed(1)}°` : '—'],
    [t.lowConfidence, low],
    [t.likelyConverted, converted],
    [t.unnamed, unnamed],
    [t.manualPending, manualPending]
  ];
}

function renderLab() {
  const insights = generateInsights();
  const iEl = document.getElementById('lab-insights');
  iEl.innerHTML = insights.map(([k,v]) => `<div class="lab-row"><span class="lab-k">${escHtml(k)}</span><span class="lab-v">${escHtml(v)}</span></div>`).join('');

  const queue = [...mosqueDB.values()]
    .filter(m => (m.confidence || 0) < 55 || isPlaceholderMosqueName(m.name) || m.convertedFrom?.converted || getManualAxisRecord(m)?.moderation?.status === 'pending')
    .sort((a,b) => (a.confidence || 0) - (b.confidence || 0))
    .slice(0, 20);
  const qEl = document.getElementById('lab-queue');
  const t = uiCopy();
  if (!queue.length) qEl.innerHTML = `<div class="lab-row"><span class="lab-k">${t.queueEmpty}</span><span class="lab-v"></span></div>`;
  else qEl.innerHTML = queue.map(m => `<div class="lab-row"><span class="lab-k">${escHtml(m.name)}</span><span class="lab-v">${m.confidence || 0}/100</span></div>`).join('');

  const sEl = document.getElementById('lab-snapshots');
  const recent = snapshots.slice().reverse().slice(0, 12);
  if (!recent.length) sEl.innerHTML = `<div class="lab-row"><span class="lab-k">${t.noHistory}</span><span class="lab-v">—</span></div>`;
  else sEl.innerHTML = recent.map(s => `<div class="lab-row"><span class="lab-k">${escHtml(s.city)} · ${new Date(s.ts).toLocaleDateString(currentLang === 'en' ? 'en-US' : 'tr-TR')}</span><span class="lab-v">${s.pct ?? '—'}%</span></div>`).join('');
}

function bizSendLead() {
  const t = uiCopy();
  const name = document.getElementById('biz-name').value.trim();
  const company = document.getElementById('biz-company').value.trim();
  const email = document.getElementById('biz-email').value.trim();
  const msg = document.getElementById('biz-msg').value.trim();
  const subject = encodeURIComponent(t.leadSubject);
  const body = encodeURIComponent(
    `${t.leadName}: ${name || '-'}\n` +
    `${t.leadCompany}: ${company || '-'}\n` +
    `${t.leadEmail}: ${email || '-'}\n` +
    `\n${t.leadNeed}:\n${msg || '-'}\n` +
    `\n${t.leadNote}`
  );
  location.href = `mailto:sales@qibla-checker.app?subject=${subject}&body=${body}`;
}

function renderExportSummary() {
  const all = [...mosqueDB.values()];
  const withData = all.filter(m => m.diff !== null);
  const correct  = withData.filter(m => m.diff <= tol);
  const pct = withData.length ? Math.round(correct.length/withData.length*100) : null;
  const labels = currentLang === 'en'
    ? { total:'Total Mosques', accuracy:'Accuracy', covered:'Mosques with Data', city:'City' }
    : { total:'Toplam Cami', accuracy:'Doğruluk', covered:'Verili Cami', city:'Şehir' };

  document.getElementById('exp-summary').innerHTML = `
    <div class="exp-sum-card">
      <div class="exp-sum-val">${all.length}</div>
      <div class="exp-sum-lbl">${labels.total}</div>
    </div>
    <div class="exp-sum-card">
      <div class="exp-sum-val" style="color:${pct!==null?(pct>=70?'#4ade80':pct>=40?'#fbbf24':'#f87171'):'rgba(255,255,255,.50)'}">${pct!==null?pct+'%':'—'}</div>
      <div class="exp-sum-lbl">${labels.accuracy}</div>
    </div>
    <div class="exp-sum-card">
      <div class="exp-sum-val">${withData.length}</div>
      <div class="exp-sum-lbl">${labels.covered}</div>
    </div>
    <div class="exp-sum-card">
      <div class="exp-sum-val">${currentCity||'—'}</div>
      <div class="exp-sum-lbl">${labels.city}</div>
    </div>
  `;
}

function copyShareUrl() {
  const t = uiCopy();
  const url = buildShareUrl();
  navigator.clipboard?.writeText(url).then(() => {
    const btn = document.getElementById('exp-copy-url');
    btn.textContent = ` ${t.copied}`;
    btn.classList.add('copied');
    setTimeout(() => { btn.textContent = t.copy; btn.classList.remove('copied'); }, 2200);
  }).catch(() => {
    // Fallback: select the input
    document.getElementById('exp-url-input').select();
    document.execCommand('copy');
  });
}

// ── JSON export
function exportJSON() {
  const t = uiCopy();
  gaTrack('export_click', { format:'json', city: currentCity || '', total: mosqueDB.size });
  const data = {
    meta: {
      city: currentCity,
      exportDate: new Date().toISOString(),
      tolerance: tol,
      source: 'OpenStreetMap',
      total: mosqueDB.size
    },
    mosques: [...mosqueDB.values()].map(m => ({
      id: m.id,
      osmType: m.osmType||'way',
      name: m.name,
      lat: m.lat,
      lng: m.lng,
      qiblaAngle: m.qibla,
      buildingAxis: m.axis,
      deviation: m.diff,
      status: m.status,
      method: m.method,
      constructionYear: m.year||null,
      period: m.period||null,
      tags: m.tags||{}
    }))
  };

  download(
    JSON.stringify(data, null, 2),
    `qibla-${slugify(currentCity)}-${dateStr()}.json`,
    'application/json'
  );
  toast(` ${t.jsonDownloaded}`, 3000);
}

// ── CSV export
function exportCSV() {
  const t = uiCopy();
  gaTrack('export_click', { format:'csv', city: currentCity || '', total: mosqueDB.size });
  const headers = ['id','name','lat','lng','qibla_angle','building_axis','deviation_deg',
                   'status','method','construction_year','period'];
  const rows = [...mosqueDB.values()].map(m => [
    m.id,
    csvEsc(m.name),
    m.lat.toFixed(6),
    m.lng.toFixed(6),
    m.qibla.toFixed(2),
    m.axis!==null?m.axis.toFixed(2):'',
    m.diff!==null?m.diff.toFixed(2):'',
    m.status,
    m.method,
    m.year||'',
    m.period||''
  ]);

  const csv = [headers, ...rows].map(r => r.join(',')).join('\n');
  download(
    '\uFEFF' + csv, // BOM for Excel UTF-8
    `qibla-${slugify(currentCity)}-${dateStr()}.csv`,
    'text/csv;charset=utf-8'
  );
  toast(` ${t.csvDownloaded}`, 3000);
}

// ── GeoJSON export
function exportGeoJSON() {
  const t = uiCopy();
  gaTrack('export_click', { format:'geojson', city: currentCity || '', total: mosqueDB.size });
  const geojson = {
    type: 'FeatureCollection',
    metadata: {
      city: currentCity,
      exportDate: new Date().toISOString(),
      tolerance: tol
    },
    features: [...mosqueDB.values()].map(m => ({
      type: 'Feature',
      geometry: { type: 'Point', coordinates: [m.lng, m.lat] },
      properties: {
        id: m.id,
        name: m.name,
        qibla_angle: m.qibla,
        building_axis: m.axis,
        deviation_deg: m.diff,
        status: m.status,
        method: m.method,
        year: m.year||null,
        period: m.period||null,
        // Colour for QGIS styling
        fill_color: m.status==='correct'?'#4ade80':m.status==='wrong'?'#f87171':'#fbbf24'
      }
    }))
  };

  download(
    JSON.stringify(geojson, null, 2),
    `qibla-${slugify(currentCity)}-${dateStr()}.geojson`,
    'application/geo+json'
  );
  toast(` ${t.geojsonDownloaded}`, 3000);
}

// ── HTML Report (opens in new tab)
function exportReport() {
  gaTrack('export_click', { format:'report', city: currentCity || '', total: mosqueDB.size });
  const all = [...mosqueDB.values()];
  const withData = all.filter(m => m.diff !== null);
  const correct  = withData.filter(m => m.diff <= tol);
  const wrong    = withData.filter(m => m.diff > tol);
  const pct = withData.length ? Math.round(correct.length/withData.length*100) : null;
  const avg = withData.length ? withData.reduce((s,m)=>s+m.diff,0)/withData.length : null;
  const grade = pct===null?'—':pct>=85?'A':pct>=65?'B':pct>=45?'C':'D';
  const gradeCol = {A:'#4ade80',B:'#a3e635',C:'#fbbf24',D:'#f87171','—':'rgba(255,255,255,.50)'}[grade];
  const isEn = currentLang === 'en';
  const copy = isEn ? {
    lang: 'en',
    title: 'Qibla Analysis Report',
    subtitleDate: 'en-GB',
    tolerance: 'Tolerance',
    total: 'Total Mosques',
    accuracy: 'Accuracy',
    grade: 'Grade',
    avg: 'Avg. Deviation',
    worstTitle: '15 Mosques with the Highest Deviation',
    bestTitle: '10 Best-Aligned Mosques',
    mosqueName: 'Mosque Name',
    qibla: 'Qibla',
    axis: 'Building Axis',
    deviation: 'Deviation',
    status: 'Status',
    statusBad: 'Deviation',
    statusGood: 'Aligned',
    footer: 'Data source: OpenStreetMap contributors · ODbL license',
    credit: 'Powered by Qible · Built by Guzin Goksu · guzingoksu.com'
  } : {
    lang: 'tr',
    title: 'Kıble Analiz Raporu',
    subtitleDate: 'tr-TR',
    tolerance: 'Tolerans',
    total: 'Toplam Cami',
    accuracy: 'Doğruluk',
    grade: 'Not',
    avg: 'Ort. Sapma',
    worstTitle: 'En Fazla Sapma Gösteren 15 Cami',
    bestTitle: 'En İyi 10 Cami (Kıbleye En Yakın)',
    mosqueName: 'Cami Adı',
    qibla: 'Kıble',
    axis: 'Bina Yönü',
    deviation: 'Sapma',
    status: 'Durum',
    statusBad: 'Sapma',
    statusGood: 'Doğru',
    footer: 'Veri kaynağı: OpenStreetMap katkıcıları · ODbL lisansı',
    credit: 'Powered by Qible · Geliştirici: Güzin Göksu · guzingoksu.com'
  };

  // Worst 15
  const worst = [...withData].sort((a,b)=>b.diff-a.diff).slice(0,15);
  // Best 10
  const best  = [...withData].sort((a,b)=>a.diff-b.diff).slice(0,10);

  const html = `<!DOCTYPE html>
<html lang="${copy.lang}"><head><meta charset="UTF-8">
<title>${copy.title} — ${currentCity}</title>
<style>
*{margin:0;padding:0;box-sizing:border-box;}
body{font-family:'Segoe UI',sans-serif;background:#164773;color:#e8e4d8;padding:32px;max-width:900px;margin:0 auto;}
h1{font-size:24px;color:#c9a84c;margin-bottom:4px;}
.subtitle{color:rgba(255,255,255,.50);font-size:13px;margin-bottom:28px;}
.cards{display:grid;grid-template-columns:repeat(4,1fr);gap:12px;margin-bottom:28px;}
.card{background:#1b4f7f;border:1px solid #6a9ec9;border-radius:10px;padding:16px;text-align:center;}
.card-val{font-size:28px;font-weight:700;color:#c9a84c;}
.card-lbl{font-size:10px;color:rgba(255,255,255,.50);text-transform:uppercase;letter-spacing:.1em;margin-top:4px;}
h2{font-size:14px;color:#c9a84c;margin:22px 0 10px;letter-spacing:.08em;text-transform:uppercase;}
table{width:100%;border-collapse:collapse;font-size:12px;}
th{text-align:left;padding:8px 10px;background:#1b4f7f;color:rgba(255,255,255,.50);font-weight:500;border-bottom:1px solid #6a9ec9;}
td{padding:7px 10px;border-bottom:1px solid rgba(42,42,58,.4);color:#e8e4d8;}
.ok{color:#4ade80;font-weight:700;} .bad{color:#f87171;font-weight:700;} .unk{color:#fbbf24;}
.grade{display:inline-block;padding:2px 10px;border-radius:10px;font-weight:700;background:rgba(255,255,255,.07);}
footer{margin-top:32px;padding-top:12px;border-top:1px solid #6a9ec9;font-size:10px;color:rgba(255,255,255,.50);}
footer strong{color:rgba(255,255,255,.82);}
</style></head><body>
<h1> ${copy.title}</h1>
<div class="subtitle">${currentCity} · ${new Date().toLocaleDateString(copy.subtitleDate,{day:'numeric',month:'long',year:'numeric'})} · ${copy.tolerance}: ${tol}°</div>

<div class="cards">
  <div class="card"><div class="card-val">${all.length}</div><div class="card-lbl">${copy.total}</div></div>
  <div class="card"><div class="card-val" style="color:${pct!==null?(pct>=70?'#4ade80':pct>=40?'#fbbf24':'#f87171'):'rgba(255,255,255,.50)'}">${pct!==null?pct+'%':'—'}</div><div class="card-lbl">${copy.accuracy}</div></div>
  <div class="card"><div class="card-val" style="color:${gradeCol}">${grade}</div><div class="card-lbl">${copy.grade}</div></div>
  <div class="card"><div class="card-val">${avg!==null?avg.toFixed(1)+'°':'—'}</div><div class="card-lbl">${copy.avg}</div></div>
</div>

<h2>${copy.worstTitle}</h2>
<table>
  <thead><tr><th>#</th><th>${copy.mosqueName}</th><th>${copy.qibla}</th><th>${copy.axis}</th><th>${copy.deviation}</th><th>${copy.status}</th></tr></thead>
  <tbody>${worst.map((m,i)=>`<tr>
    <td>${i+1}</td>
    <td>${escHtml(m.name)}</td>
    <td>${m.qibla.toFixed(1)}°</td>
    <td>${m.axis!==null?m.axis.toFixed(1)+'°':'—'}</td>
    <td class="bad">${m.diff.toFixed(1)}°</td>
    <td class="bad"> ${copy.statusBad}</td>
  </tr>`).join('')}</tbody>
</table>

<h2>${copy.bestTitle}</h2>
<table>
  <thead><tr><th>#</th><th>${copy.mosqueName}</th><th>${copy.qibla}</th><th>${copy.axis}</th><th>${copy.deviation}</th><th>${copy.status}</th></tr></thead>
  <tbody>${best.map((m,i)=>`<tr>
    <td>${i+1}</td>
    <td>${escHtml(m.name)}</td>
    <td>${m.qibla.toFixed(1)}°</td>
    <td>${m.axis!==null?m.axis.toFixed(1)+'°':'—'}</td>
    <td class="ok">${m.diff.toFixed(1)}°</td>
    <td class="ok"> ${copy.statusGood}</td>
  </tr>`).join('')}</tbody>
</table>

<footer>${copy.footer} · ${new Date().toISOString()}<br><strong>${copy.credit}</strong></footer>
</body></html>`;

  const blob = new Blob([html], {type:'text/html;charset=utf-8'});
  const url  = URL.createObjectURL(blob);
  window.open(url, '_blank');
  setTimeout(()=>URL.revokeObjectURL(url), 60000);
  toast(` ${uiCopy().reportOpened}`, 3000);
}

function buildScoreCardCanvas() {
  const all = [...mosqueDB.values()];
  const withData = all.filter(m => m.diff !== null);
  const ok = withData.filter(m => m.diff <= tol).length;
  const pct = withData.length ? Math.round(ok / withData.length * 100) : 0;
  const avg = withData.length ? (withData.reduce((s,m)=>s+m.diff,0)/withData.length) : null;
  const cv = document.createElement('canvas');
  cv.width = 1080; cv.height = 1080;
  const ctx = cv.getContext('2d');
  const bg = ctx.createLinearGradient(0,0,1080,1080);
  bg.addColorStop(0, '#0f1018');
  bg.addColorStop(1, '#255b89');
  ctx.fillStyle = bg;
  ctx.fillRect(0,0,1080,1080);
  ctx.fillStyle = '#c9a84c';
  ctx.font = '700 64px "Manrope", monospace';
  ctx.fillText('Qibla Checker Score', 80, 120);
  ctx.fillStyle = '#e8e4d8';
  ctx.font = '700 120px "Manrope", monospace';
  ctx.fillText(`${pct}%`, 80, 300);
  ctx.font = '500 44px "Manrope", monospace';
  ctx.fillStyle = 'rgba(255,255,255,.50)';
  ctx.fillText(currentCity || 'City', 80, 365);
  ctx.fillStyle = '#d1d5db';
  ctx.font = '500 34px "Manrope", monospace';
  ctx.fillText(`Total mosques: ${all.length}`, 80, 460);
  ctx.fillText(`With axis data: ${withData.length}`, 80, 518);
  ctx.fillText(`Tolerance: ${tol}°`, 80, 576);
  ctx.fillText(`Average deviation: ${avg != null ? avg.toFixed(1)+'°' : '—'}`, 80, 634);
  ctx.fillStyle = '#6b7280';
  ctx.font = '400 26px "Manrope", monospace';
  ctx.fillText(new Date().toLocaleString(currentLang === 'en' ? 'en-US' : 'tr-TR'), 80, 990);
  return cv;
}

async function shareScoreCard() {
  if (!mosqueDB.size) {
    toast(currentLang === 'en' ? 'Load data before sharing' : 'Paylaşım için önce veri yükleyin', 2200);
    return;
  }
  const cv = buildScoreCardCanvas();
  const blob = await new Promise(res => cv.toBlob(res, 'image/png'));
  if (!blob) {
    toast(currentLang === 'en' ? 'Score card could not be generated' : 'Skor kartı üretilemedi', 2200);
    return;
  }
  const file = new File([blob], `qibla-score-${slugify(currentCity)}-${dateStr()}.png`, {type:'image/png'});
  if (navigator.share && navigator.canShare && navigator.canShare({ files:[file] })) {
    try {
      await navigator.share({
        title:`Qibla Score - ${currentCity}`,
        text: currentLang === 'en' ? `${currentCity} qibla score` : `${currentCity} kıble skoru`,
        files:[file]
      });
      toast(currentLang === 'en' ? 'Score card shared' : 'Skor kartı paylaşıldı', 1800);
      return;
    } catch {}
  }
  download(blob, file.name, 'image/png');
  toast(
    currentLang === 'en'
      ? 'Score card downloaded (share fallback)'
      : 'Skor kartı indirildi (paylaşım fallback)',
    2300
  );
}

// ── Helpers
function download(content, filename, type) {
  const blob = content instanceof Blob ? content : new Blob([content], {type});
  const url  = URL.createObjectURL(blob);
  const a    = document.createElement('a');
  a.href = url; a.download = filename;
  document.body.appendChild(a); a.click();
  document.body.removeChild(a);
  setTimeout(()=>URL.revokeObjectURL(url), 10000);
}

function slugify(s) {
  return (s||'sehir').toLowerCase()
    .replace(/ı/g,'i').replace(/ğ/g,'g').replace(/ü/g,'u')
    .replace(/ş/g,'s').replace(/ö/g,'o').replace(/ç/g,'c')
    .replace(/İ/g,'i').replace(/\s+/g,'-').replace(/[^a-z0-9-]/g,'');
}

function dateStr() {
  return new Date().toISOString().slice(0,10);
}

function csvEsc(s) {
  if (s==null) return '';
  s = String(s);
  if (s.includes(',') || s.includes('"') || s.includes('\n'))
    return '"' + s.replace(/"/g,'""') + '"';
  return s;
}

// Add 'E' shortcut for export
// (handled in UX script via keydown)



// ══════════════════════════════════════════════════════════════
//  UX & KEYBOARD SHORTCUTS (Adım 7)
// ══════════════════════════════════════════════════════════════

// ── Keyboard shortcut helpers
function isInputFocused() {
  const tag = document.activeElement?.tagName;
  return tag === 'INPUT' || tag === 'TEXTAREA' || document.activeElement?.isContentEditable;
}

function anyModalOpen() {
  return document.getElementById('hist-overlay')?.classList.contains('show') ||
         document.getElementById('cmp-overlay')?.classList.contains('show') ||
         document.getElementById('lb-overlay')?.classList.contains('show')  ||
         document.getElementById('lab-overlay')?.classList.contains('show') ||
         document.getElementById('cmps-overlay')?.classList.contains('show') ||
         document.getElementById('m3d-overlay')?.classList.contains('show') ||
         document.getElementById('biz-overlay')?.classList.contains('show') ||
         document.getElementById('ks-overlay')?.classList.contains('show');
}

// Navigate cami list with arrow keys
let mosqueNavIdx = -1;

function mosqueNavStep(dir) {
  const items = [...document.querySelectorAll('.m-item')];
  if (!items.length) return;
  mosqueNavIdx = Math.max(0, Math.min(items.length-1, mosqueNavIdx + dir));
  items.forEach((el,i) => el.classList.toggle('active', i === mosqueNavIdx));
  const active = items[mosqueNavIdx];
  if (active) {
    active.scrollIntoView({block:'nearest', behavior:'smooth'});
    // Find mosque by id
    const id = active.id.replace('mi-','');
    const m = mosqueDB.get(id) || [...mosqueDB.values()].find(x => getMosqueKey(x) === id || String(x.id) === id);
    if (m) handleMosqueClick(m);
  }
}

// Global keydown handler
document.addEventListener('keydown', e => {
  // Always: Esc closes everything
  if (e.key === 'Escape') {
    if (isOverlayVisible() && activeSearchController) {
      e.preventDefault();
      cancelActiveSearch();
      return;
    }
    if (document.getElementById('ks-overlay').classList.contains('show')) { closeShortcuts(); return; }
    if (document.getElementById('lab-overlay').classList.contains('show')) { closeLab(); return; }
    if (document.getElementById('cmps-overlay').classList.contains('show')) { closeCompass(); return; }
    if (document.getElementById('m3d-overlay').classList.contains('show')) { close3D(); return; }
    if (document.getElementById('biz-overlay').classList.contains('show')) { closeBiz(); return; }
    if (anyModalOpen()) return; // let each modal handle its own Esc
    if (dpOpen) { closeDetailPanel(); return; }
    if (document.getElementById('ms-dropdown').classList.contains('show')) {
      document.getElementById('ms-dropdown').classList.remove('show'); return;
    }
    return;
  }

  // Skip if input is focused or a modal is open (except help)
  // Respect native OS/browser shortcuts (copy/paste/cut etc.)
  if (e.metaKey || e.ctrlKey || e.altKey) return;
  if (isInputFocused()) return;

  switch(e.key) {
    case '?':
      e.preventDefault();
      openShortcuts(); break;

    case '/':
      e.preventDefault();
      document.getElementById('city-input').focus();
      document.getElementById('city-input').select(); break;

    case 'h': case 'H':
      if (!anyModalOpen()) { e.preventDefault(); toggleHeatmap(); } break;

    case 's': case 'S':
      if (!anyModalOpen()) { e.preventDefault(); toggleScoreCard(); } break;

    case 't': case 'T':
      if (!anyModalOpen()) { e.preventDefault(); toggleHistoryMode(); } break;

    case 'l': case 'L':
      if (!anyModalOpen()) { e.preventDefault(); openLeaderboard(); } break;

    case 'p': case 'P':
      if (!anyModalOpen()) { e.preventDefault(); openBiz(); } break;

    case 'q': case 'Q':
      if (!anyModalOpen()) { e.preventDefault(); openLab(); } break;

    case 'o': case 'O':
      if (!anyModalOpen()) { e.preventDefault(); openCompass(); } break;

    case 'e': case 'E':
      if (!anyModalOpen()) { e.preventDefault(); openExport(); } break;

    case 'g': case 'G':
      if (!anyModalOpen()) { e.preventDefault(); useMyLocation(); } break;

    case 'd': case 'D':
      if (dpOpen) { e.preventDefault(); closeDetailPanel(); } break;

    case 'ArrowRight':
      if (!anyModalOpen() && !dpOpen) { e.preventDefault(); mosqueNavStep(1); }
      else if (dpOpen) { e.preventDefault(); mosqueNavStep(1); } break;

    case 'ArrowLeft':
      if (!anyModalOpen() && !dpOpen) { e.preventDefault(); mosqueNavStep(-1); }
      else if (dpOpen) { e.preventDefault(); mosqueNavStep(-1); } break;

    case '+': case '=':
      if (!anyModalOpen()) {
        e.preventDefault();
        const tolInput = document.getElementById('tol');
        tolInput.value = Math.min(45, parseInt(tolInput.value)+5);
        tolInput.dispatchEvent(new Event('input'));
      } break;

    case '-':
      if (!anyModalOpen()) {
        e.preventDefault();
        const tolInput = document.getElementById('tol');
        tolInput.value = Math.max(5, parseInt(tolInput.value)-5);
        tolInput.dispatchEvent(new Event('input'));
      } break;
  }
});

// ── Shortcuts modal
function openShortcuts() {
  document.getElementById('ks-overlay').classList.add('show');
}
function closeShortcuts() {
  document.getElementById('ks-overlay').classList.remove('show');
}
function ksOverlayClick(e) {
  if (e.target === document.getElementById('ks-overlay')) closeShortcuts();
}

// ── Mobile drawer
function openMobDrawer() {
  document.getElementById('mob-drawer').classList.add('open');
  document.getElementById('mob-backdrop').classList.add('show');
  setTimeout(syncMobileSearchDropdownAnchors, 0);
}
function closeMobDrawer() {
  document.getElementById('mob-drawer').classList.remove('open');
  document.getElementById('mob-backdrop').classList.remove('show');
  closeCitySmartDropdown();
}
function syncMobileQuickBarVisibility() {
  const bar = document.getElementById('mob-bottom-bar');
  if (!bar) return;
  const mobileLike = (window.innerWidth <= 900) && (window.matchMedia('(pointer: coarse)').matches || window.innerWidth <= 768);
  bar.style.display = mobileLike ? 'flex' : 'none';
}
function syncMobileTopHudLayout() {
  const mapEl = document.getElementById('map');
  const fs = document.querySelector('.floating-search');
  const stats = document.querySelector('.stats-bar');
  if (!mapEl || !fs) return;
  if (window.innerWidth > 768) {
    mapEl.style.removeProperty('--mobile-top-hud');
    return;
  }
  const r = fs.getBoundingClientRect();
  const fsBottom = Number.isFinite(r.bottom) ? r.bottom : 0;
  let statsBottom = 0;
  if (stats) {
    const sr = stats.getBoundingClientRect();
    const visible = sr.width > 2 && sr.height > 2 && getComputedStyle(stats).display !== 'none';
    if (visible && Number.isFinite(sr.bottom)) statsBottom = sr.bottom;
  }
  const top = Math.max(68, Math.round(Math.max(fsBottom, statsBottom) + 8));
  mapEl.style.setProperty('--mobile-top-hud', `${top}px`);
}
function syncMobileSearchDropdownAnchors() {
  const root = document.documentElement;
  if (!root) return;
  if (window.innerWidth > 768) {
    root.style.removeProperty('--mob-search-dd-left');
    root.style.removeProperty('--mob-search-dd-width');
    root.style.removeProperty('--mob-search-dd-top');
    root.style.removeProperty('--mob-quick-dd-left');
    root.style.removeProperty('--mob-quick-dd-width');
    root.style.removeProperty('--mob-quick-dd-bottom');
    root.style.removeProperty('--mob-drawer-dd-left');
    root.style.removeProperty('--mob-drawer-dd-width');
    root.style.removeProperty('--mob-drawer-dd-top');
    return;
  }

  const vvTop = Math.max(0, Math.round(window.visualViewport?.offsetTop || 0));
  const vvHeight = Math.round(window.visualViewport?.height || window.innerHeight || 0);
  root.style.setProperty('--mob-vv-top', `${vvTop}px`);
  root.style.setProperty('--mob-vv-height', `${vvHeight}px`);

  const desktopSearch = document.querySelector('.floating-search .search-box');
  if (desktopSearch) {
    const r = desktopSearch.getBoundingClientRect();
    root.style.setProperty('--mob-search-dd-left', `${Math.round(r.left)}px`);
    root.style.setProperty('--mob-search-dd-width', `${Math.round(r.width)}px`);
    root.style.setProperty('--mob-search-dd-top', `${Math.round(r.bottom + 8)}px`);
  }

  const quickBar = document.getElementById('mob-bottom-bar');
  if (quickBar) {
    const r = quickBar.getBoundingClientRect();
    root.style.setProperty('--mob-quick-dd-left', `${Math.round(r.left)}px`);
    root.style.setProperty('--mob-quick-dd-width', `${Math.round(r.width)}px`);
    root.style.setProperty('--mob-quick-dd-bottom', `${Math.round(window.innerHeight - r.top + 8)}px`);
  }

  const drawerSearch = document.querySelector('#mob-drawer .mob-search-row');
  if (drawerSearch) {
    const r = drawerSearch.getBoundingClientRect();
    root.style.setProperty('--mob-drawer-dd-left', `${Math.round(r.left)}px`);
    root.style.setProperty('--mob-drawer-dd-width', `${Math.round(r.width)}px`);
    root.style.setProperty('--mob-drawer-dd-top', `${Math.round(r.bottom + 8)}px`);
  }
}
function initMobileTopHudSync() {
  const fs = document.querySelector('.floating-search');
  const stats = document.querySelector('.stats-bar');
  if (!fs || initMobileTopHudSync._inited) return;
  initMobileTopHudSync._inited = true;
  if (window.ResizeObserver) {
    const ro = new ResizeObserver(() => syncMobileTopHudLayout());
    ro.observe(fs);
    if (stats) ro.observe(stats);
  }
  setTimeout(syncMobileTopHudLayout, 0);
}
function initMobileHudMutationSync() {
  if (initMobileHudMutationSync._inited) return;
  initMobileHudMutationSync._inited = true;
  const body = document.body;
  const stats = document.querySelector('.stats-bar');
  if (!window.MutationObserver || !body) return;
  const mo = new MutationObserver(() => {
    syncMobileTopHudLayout();
    syncMobileSearchDropdownAnchors();
  });
  mo.observe(body, { attributes:true, attributeFilter:['class', 'style'] });
  if (stats) mo.observe(stats, { attributes:true, attributeFilter:['class', 'style'] });
}
function mobSearch() {
  const v = document.getElementById('mob-city-input').value.trim();
  if (!v) return;
  setCitySearchValue(v);
  closeMobDrawer();
  doSearch();
}
function mobQuickSearch() {
  const v = document.getElementById('mob-quick-city')?.value.trim();
  if (!v) return;
  setCitySearchValue(v);
  closeCitySmartDropdown();
  doSearch();
}
initMobileSmartSearch();
window.addEventListener('resize', syncMobileQuickBarVisibility);
window.addEventListener('orientationchange', syncMobileQuickBarVisibility);
window.addEventListener('resize', syncMobileTopHudLayout);
window.addEventListener('orientationchange', () => setTimeout(syncMobileTopHudLayout, 140));
window.addEventListener('resize', syncMobileSearchDropdownAnchors);
window.addEventListener('orientationchange', () => setTimeout(syncMobileSearchDropdownAnchors, 140));
window.visualViewport?.addEventListener?.('resize', syncMobileSearchDropdownAnchors);
window.visualViewport?.addEventListener?.('scroll', syncMobileSearchDropdownAnchors);
setTimeout(syncMobileQuickBarVisibility, 0);
setTimeout(syncMobileTopHudLayout, 0);
setTimeout(syncMobileSearchDropdownAnchors, 0);
initMobileTopHudSync();
initMobileHudMutationSync();

/* ═══ NAV SIDEBAR TOGGLE ═══ */
function toggleNavSidebar() {
  const sidebar = document.getElementById('nav-sidebar');
  const body = document.body;
  if (!sidebar) return;
  sidebar.classList.toggle('collapsed');
  body.classList.toggle('nav-collapsed');
  // Haritayı yeniden boyutlandır
  setTimeout(() => {
    if (window.map) window.map.invalidateSize();
  }, 300);
}

// Başlangıçta geniş modda (opsiyonel: localStorage'dan hatırla)
document.addEventListener('DOMContentLoaded', () => {
  const saved = localStorage.getItem('nav-collapsed');
  if (saved === 'true') {
    document.getElementById('nav-sidebar')?.classList.add('collapsed');
    document.body.classList.add('nav-collapsed');
  }
});

// Toggle durumunu kaydet
const _origToggle = toggleNavSidebar;
toggleNavSidebar = function() {
  _origToggle();
  const isCollapsed = document.body.classList.contains('nav-collapsed');
  localStorage.setItem('nav-collapsed', isCollapsed);
};

function syncNavSidebarLayerState(layer) {
  document.querySelectorAll('#ns-btn-dark,#ns-btn-sat,#ns-btn-osm').forEach(b => b.classList.remove('active'));
  const map = {dark:'ns-btn-dark', satellite:'ns-btn-sat', osm:'ns-btn-osm'};
  document.getElementById(map[layer])?.classList.add('active');
}

// Sync mobile layer buttons with desktop
const _origSwitchLayer = switchLayer;
window.switchLayer = function(type) {
  _origSwitchLayer(type);
  setLayerButtonActive(type);
  syncNavSidebarLayerState(type);
};

function syncNavProxyStates() {
  const pairs = [
    ['btn-district', 'ns-btn-district'],
    ['btn-heat', 'ns-btn-heat'],
    ['btn-score', 'ns-btn-score'],
    ['btn-compare', 'ns-btn-compare'],
    ['btn-history', 'ns-btn-history'],
    ['btn-lb', 'ns-btn-lb'],
    ['loc-btn', 'ns-btn-loc'],
    ['btn-compass', 'ns-btn-compass'],
    ['btn-follow', 'ns-btn-follow'],
    ['btn-nearby', 'ns-btn-nearby'],
    ['btn-export', 'ns-btn-export'],
    ['btn-lab', 'ns-btn-lab'],
    ['btn-outdoor', 'ns-btn-outdoor']
  ];
  pairs.forEach(([srcId, navId]) => {
    const src = document.getElementById(srcId);
    const nav = document.getElementById(navId);
    if (!src || !nav) return;
    nav.classList.toggle('active', src.classList.contains('active'));
  });
  const langTr = document.getElementById('lang-tr');
  const langEn = document.getElementById('lang-en');
  document.getElementById('ns-lang-tr')?.classList.toggle('active', !!langTr?.classList.contains('active'));
  document.getElementById('ns-lang-en')?.classList.toggle('active', !!langEn?.classList.contains('active'));
}

document.addEventListener('DOMContentLoaded', () => {
  syncNavProxyStates();
  const watchIds = [
    'btn-district', 'btn-heat', 'btn-score', 'btn-compare', 'btn-history', 'btn-lb',
    'loc-btn', 'btn-compass', 'btn-follow', 'btn-nearby', 'btn-export', 'btn-lab', 'btn-outdoor',
    'lang-tr', 'lang-en'
  ];
  const observer = new MutationObserver(syncNavProxyStates);
  watchIds.forEach((id) => {
    const el = document.getElementById(id);
    if (el) observer.observe(el, { attributes: true, attributeFilter: ['class'] });
  });
});

// ── Touch swipe to close detail panel on mobile
(function() {
  let startY = 0, startX = 0;
  const panel = document.getElementById('dp-panel');

  panel.addEventListener('touchstart', e => {
    startY = e.touches[0].clientY;
    startX = e.touches[0].clientX;
  }, {passive:true});

  panel.addEventListener('touchend', e => {
    if (window.innerWidth > 768) return;
    const dy = e.changedTouches[0].clientY - startY;
    const dx = e.changedTouches[0].clientX - startX;
    // Swipe down on mobile (full-width panel)
    if (dy > 80 && Math.abs(dx) < Math.abs(dy)) closeDetailPanel();
  }, {passive:true});
})();

// ── Mark newly loaded mosque markers with a brief pulse
// (applied via CSS class added in renderAll override)
const _uxRenderAll = renderAll;
window.renderAll = function() {
  _uxRenderAll();
};

// ── Show shortcut hint toast on first load
(function(){
  const KEY='qibla-ks-hint-shown';
  if(!safeStorageGet(KEY, null)){
    setTimeout(()=>toast(' Klavye kısayolları için ? tuşuna basın',5000),3000);
    safeStorageSet(KEY,'1');
  }
})();



// ══════════════════════════════════════════════════════════════
//  DETAIL PANEL (Adım 6)
// ══════════════════════════════════════════════════════════════

let dpOpen = false;
let dpPopulateToken = 0;
const mosquePlaceCache = new Map();

function extractPlaceFromAddress(addr = {}) {
  if (!addr || typeof addr !== 'object') return { city:'', district:'' };
  const city = String(
    addr.city || addr.town || addr.county || addr.province || addr.state || addr.municipality || ''
  ).trim();
  const district = String(
    addr.city_district || addr.district || addr.suburb || addr.neighbourhood || addr.quarter || addr.borough || ''
  ).trim();
  return { city, district };
}

function extractPlaceFromTags(tags = {}) {
  const city = String(
    tags['addr:city'] || tags['addr:town'] || tags['addr:county'] || tags['addr:province'] || tags['addr:state'] || ''
  ).trim();
  const district = String(
    tags['addr:district'] || tags['addr:city_district'] || tags['addr:suburb'] || tags['addr:neighbourhood'] || tags['addr:quarter'] || ''
  ).trim();
  return { city, district };
}

function formatPlaceLine(city, district) {
  if (city && district) return `${district} / ${city}`;
  if (city) return city;
  if (district) return district;
  return currentLang === 'en' ? 'District/city unavailable' : 'İlçe/şehir bilgisi bulunamadı';
}

async function resolveMosquePlace(m, tags = {}) {
  const fromTags = extractPlaceFromTags(tags);
  if (fromTags.city || fromTags.district) return fromTags;
  const key = `${(m.osmType || 'way')}:${m.id}`;
  if (mosquePlaceCache.has(key)) return mosquePlaceCache.get(key);
  try {
    const langHdr = currentLang === 'en' ? 'en,tr,ar' : 'tr,en,ar';
    const url = `https://nominatim.openstreetmap.org/reverse?lat=${m.lat}&lon=${m.lng}&format=jsonv2&zoom=14&addressdetails=1`;
    const data = await nominatimFetchJson(url, {'Accept-Language': langHdr});
    const place = extractPlaceFromAddress(data?.address || {});
    mosquePlaceCache.set(key, place);
    return place;
  } catch {
    const none = { city:'', district:'' };
    mosquePlaceCache.set(key, none);
    return none;
  }
}

function openDetailPanel(m) {
  dpOpen = true;
  document.getElementById('dp-panel').classList.add('open');
  document.getElementById('dp-backdrop').classList.add('show');
  populateDetailPanel(m);
}

function closeDetailPanel() {
  dpOpen = false;
  document.getElementById('dp-panel').classList.remove('open');
  document.getElementById('dp-backdrop').classList.remove('show');
}

// ESC closes panel
document.addEventListener('keydown', e => {
  if (e.key === 'Escape' && dpOpen) closeDetailPanel();
});

function populateDetailPanel(m) {
  const tags = m.tags || {};
  const token = ++dpPopulateToken;
  const names = pickLocalizedMosqueNames(m, tags);

  // ── Name & coords
  document.getElementById('dp-name').textContent = names.primary;
  const ar = names.arName;
  const arEl = document.getElementById('dp-name-ar');
  arEl.textContent = ar;
  arEl.style.display = ar ? '' : 'none';
  const placeEl = document.getElementById('dp-place');
  const placeFromTags = extractPlaceFromTags(tags);
  placeEl.textContent = formatPlaceLine(placeFromTags.city, placeFromTags.district);
  document.getElementById('dp-coords').textContent =
    `${m.lat.toFixed(5)}°N  ${m.lng.toFixed(5)}°E  ·  OSM ${m.osmType||'way'} #${m.id}`;

  // ── Status ribbon
  const t = uiCopy();
  const col = m.status==='correct'?'#4ade80':m.status==='wrong'?'#f87171':'#fbbf24';
  const statusLabel = m.status==='correct' ? ` ${t.statusCorrect}` : m.status==='wrong' ? ` ${t.statusWrong}` : ` ${t.statusUnknown}`;
  document.getElementById('dp-status-badge').innerHTML =
    `<span class="dp-status-badge ${m.status}">${statusLabel}</span>`;
  document.getElementById('dp-qibla-val').textContent = m.qibla.toFixed(1)+'°';
  document.getElementById('dp-axis-val').textContent  = m.axis!==null ? m.axis.toFixed(1)+'°' : '—';
  const diffEl = document.getElementById('dp-diff-val');
  diffEl.textContent = m.diff!==null ? m.diff.toFixed(1)+'°' : '—';
  diffEl.style.color = m.diff!==null ? col : 'rgba(255,255,255,.50)';
  document.getElementById('dp-dist-val').textContent =
    Math.round(greatCircleKm(m.lat, m.lng, 21.4225, 39.8262)) + ' km';

  if (!(placeFromTags.city || placeFromTags.district)) {
    resolveMosquePlace(m, tags).then(resolved => {
      if (token === dpPopulateToken && window._lastClickedMosque?.id == m.id) {
        placeEl.textContent = formatPlaceLine(resolved.city, resolved.district);
      }
    });
  }

  // ── Photo
  loadPhoto(m, tags);

  // ── Compass
  drawDetailCompass(m);
  renderInteriorSection(m, tags);
  renderExplainability(m);

  // ── Qibla stats
  const methLabel = {
    'edge-analysis': t.methodEdge,
    'osm-tag':'OSM direction tag',
    'hybrid-interior': t.methodHybrid,
    'interior-only': t.methodInterior,
    'fused': t.methodFused,
    'none':'—'
  }[m.method] || m.method;
  const buildDate = tags.start_date || tags['building:start_date'];
  const fusionRel = m.fusion?.reliability!=null ? Math.round(m.fusion.reliability*100)+'%' : '—';
  const interiorCount = m.fusion?.interiorCount || getInteriorEvidenceList(m).length;
  const conv = m.convertedFrom?.converted ? t.yesLikely : t.no;
  document.getElementById('dp-qibla-stats').innerHTML = `
    <div class="dp-qs-row"><span class="dp-qs-k">${t.detailMethod}</span><span class="dp-qs-v">${escHtml(methLabel)}</span></div>
    <div class="dp-qs-row"><span class="dp-qs-k">${t.detailKaaba}</span><span class="dp-qs-v">${m.qibla.toFixed(2)}°</span></div>
    ${m.baseAxis!==null&&m.baseAxis!==undefined?`<div class="dp-qs-row"><span class="dp-qs-k">${t.detailBaseAxis}</span><span class="dp-qs-v">${m.baseAxis.toFixed(2)}°</span></div>`:''}
    ${m.axis!==null?`<div class="dp-qs-row"><span class="dp-qs-k">${t.detailFinalAxis}</span><span class="dp-qs-v">${m.axis.toFixed(2)}°</span></div>`:''}
    ${m.diff!==null?`<div class="dp-qs-row"><span class="dp-qs-k">${t.detailDeviation}</span><span class="dp-qs-v" style="color:${col}">${m.diff.toFixed(2)}°</span></div>`:''}
    <div class="dp-qs-row"><span class="dp-qs-k">${t.detailFusion}</span><span class="dp-qs-v">${fusionRel}</span></div>
    <div class="dp-qs-row"><span class="dp-qs-k">${t.detailModel}</span><span class="dp-qs-v">${m.confidence ?? '—'}/100</span></div>
    <div class="dp-qs-row"><span class="dp-qs-k">${t.detailInteriorCount}</span><span class="dp-qs-v">${interiorCount}</span></div>
    <div class="dp-qs-row"><span class="dp-qs-k">${t.detailConverted}</span><span class="dp-qs-v">${conv}</span></div>
    ${m.diff!==null?`<div class="dp-qs-row"><span class="dp-qs-k">${t.detailAssessment}</span><span class="dp-qs-v" style="color:${col}">${m.diff<=5?t.assessPerfect:m.diff<=tol?t.assessAcceptable:t.assessFix}</span></div>`:''}
    ${buildDate?`<div class="dp-qs-row"><span class="dp-qs-k">${t.detailBuildDate}</span><span class="dp-qs-v">${escHtml(buildDate)}</span></div>`:''}
  `;
  renderMosqueIdentity(m, tags, token);

  // ── Wikipedia
  loadWikipedia(m, tags);

  // ── OSM Tags table
  renderTagsTable(tags);

  // ── Action buttons
  renderActions(m, tags);

  // İsim generic/eksikse panel açıkken güçlü kaynaklardan yeniden çöz.
  if (isPlaceholderMosqueName(m.name) || isGenericMosqueName(m.name)) {
    enrichMosqueName(m, { force:true }).then(() => {
      if (token !== dpPopulateToken || window._lastClickedMosque?.id != m.id) return;
      if (isPlaceholderMosqueName(m.name) || isGenericMosqueName(m.name)) return;
      document.getElementById('dp-name').textContent = m.name;
      const bounds = map?.getBounds?.().pad(0.1);
      if (bounds) {
        const visible = [...mosqueDB.values()].filter(x => bounds.contains([x.lat, x.lng]));
        if (mosqueFilter) applyMosqueFilter(mosqueFilter);
        else updateList(visible);
      }
      // İsim netleşince foto eşleşmesi de daha güvenli hale gelir; yeniden dene.
      loadPhoto(m, m.tags || {});
    }).catch(()=>{});
  }
}

// ── Photo loader
async function loadPhoto(m, tags) {
  const wrap = document.getElementById('dp-photo-wrap');
  const img  = document.getElementById('dp-photo');
  const cred = document.getElementById('dp-photo-credit');
  const mosqueName = String(m?.name || '').trim();
  const langIsEn = currentLang === 'en';
  const defaultAlt = mosqueName
    ? (langIsEn ? `${mosqueName} mosque photo` : `${mosqueName} cami fotoğrafı`)
    : (langIsEn ? 'Mosque photo' : 'Cami fotoğrafı');

  img.alt = defaultAlt;
  wrap.style.display = 'none';

  // 1. wikimedia_commons tag
  const wmc = tags.wikimedia_commons || tags.image;
  if (wmc) {
    const url = await resolveWikimediaUrl(wmc);
    if (url) { img.src = url; wrap.style.display = ''; cred.textContent = '© Wikimedia Commons'; ensureImageAltAttributes(wrap); return; }
  }

  // 2. wikipedia tag → try Wikimedia page image
  const wiki = tags.wikipedia;
  if (wiki) {
    const url = await fetchWikiPageImage(wiki);
    if (url) { img.src = url; wrap.style.display = ''; cred.textContent = '© Wikipedia'; ensureImageAltAttributes(wrap); return; }
  }

  // 3. wikidata P18 image
  const wd = String(tags.wikidata || '').trim();
  if (wd) {
    const url = await fetchWikidataImageUrl(wd);
    if (url) { img.src = url; wrap.style.display = ''; cred.textContent = '© Wikimedia (Wikidata)'; ensureImageAltAttributes(wrap); return; }
  }

  // 4. Commons category fallback
  if (wmc && /^Category:/i.test(wmc)) {
    const url = await fetchCommonsCategoryImage(wmc);
    if (url) { img.src = url; wrap.style.display = ''; cred.textContent = '© Wikimedia Commons'; ensureImageAltAttributes(wrap); return; }
  }

  // 5. Name/location based Commons search fallback
  if (!canUseLoosePhotoFallback(m, tags)) return;
  const fallback = await fetchCommonsFallbackPhoto(m, tags);
  if (fallback?.url) {
    img.src = fallback.url;
    wrap.style.display = '';
    cred.textContent = fallback.source || '© Wikimedia Commons';
    ensureImageAltAttributes(wrap);
    return;
  }
}

async function resolveWikimediaUrl(val) {
  try {
    // If it's already a URL
    if (val.startsWith('http')) return val;
    // Extract filename from "File:Xxxx.jpg" or plain filename
    const file = val.replace(/^(File:|Dosya:)/i,'').replace(/^Category:.*/,'').trim();
    if (!file || /^Category/i.test(val)) return null;
    const api = `https://commons.wikimedia.org/w/api.php?action=query&titles=File:${encodeURIComponent(file)}&prop=imageinfo&iiprop=url&format=json&origin=*`;
    const r = await fetch(api);
    const d = await r.json();
    const pages = d.query?.pages;
    if (!pages) return null;
    const page = Object.values(pages)[0];
    return page?.imageinfo?.[0]?.url || null;
  } catch { return null; }
}

async function fetchWikiPageImage(wikiTag) {
  try {
    // Format: "tr:Cami adı" or "en:Mosque name"
    const [lang, ...titleParts] = wikiTag.includes(':') ? wikiTag.split(':') : ['tr', wikiTag];
    const title = titleParts.join(':');
    const api = `https://${lang}.wikipedia.org/w/api.php?action=query&titles=${encodeURIComponent(title)}&prop=pageimages&pithumbsize=600&format=json&origin=*`;
    const r = await fetch(api);
    const d = await r.json();
    const pages = d.query?.pages;
    if (!pages) return null;
    const page = Object.values(pages)[0];
    return page?.thumbnail?.source || null;
  } catch { return null; }
}

async function fetchWikidataImageUrl(qid) {
  try {
    const id = String(qid || '').trim().toUpperCase();
    if (!/^Q\d+$/.test(id)) return null;
    const api = `https://www.wikidata.org/w/api.php?action=wbgetentities&ids=${encodeURIComponent(id)}&props=claims&format=json&origin=*`;
    const r = await fetch(api);
    if (!r.ok) return null;
    const d = await r.json();
    const entity = d?.entities?.[id];
    const claim = entity?.claims?.P18?.[0];
    const file = claim?.mainsnak?.datavalue?.value;
    if (!file || typeof file !== 'string') return null;
    return await resolveWikimediaUrl(`File:${file}`);
  } catch { return null; }
}

async function fetchCommonsCategoryImage(catName) {
  try {
    const clean = String(catName || '').replace(/^Category:/i,'').trim();
    if (!clean) return null;
    const api = `https://commons.wikimedia.org/w/api.php?action=query&list=categorymembers&cmtitle=Category:${encodeURIComponent(clean)}&cmnamespace=6&cmlimit=20&format=json&origin=*`;
    const r = await fetch(api);
    if (!r.ok) return null;
    const d = await r.json();
    const files = d?.query?.categorymembers || [];
    if (!files.length) return null;
    const title = files[0]?.title;
    if (!title) return null;
    return await resolveWikimediaUrl(title);
  } catch { return null; }
}

function buildPhotoFallbackTerms(m, tags = {}) {
  const t = tags || {};
  const city = String(t['addr:city'] || t['addr:town'] || t['is_in:city'] || m?.searchMeta?.city || '').trim();
  const province = String(t['addr:state'] || t['addr:province'] || t['is_in:state'] || m?.searchMeta?.province || '').trim();
  const wikiTitle = String(t.wikipedia || '').includes(':')
    ? String(t.wikipedia).split(':').slice(1).join(':').replace(/_/g, ' ').trim()
    : '';
  const base = [m?.name, wikiTitle].map(x => String(x || '').trim()).filter(Boolean);
  const out = [];
  for (const b of base) {
    out.push(`${b} mosque`);
    out.push(`${b} camii`);
    if (city) out.push(`${b} ${city} mosque`);
    if (province && province !== city) out.push(`${b} ${province} mosque`);
  }
  const seen = new Set();
  return out.filter(x => {
    const k = normalize(trLower(x || ''));
    if (!k || seen.has(k)) return false;
    seen.add(k);
    return true;
  }).slice(0, 8);
}

function tokenizePhotoTokens(text) {
  return normalize(trLower(String(text || '')))
    .split(/[^a-z0-9ığüşöçâêîû]+/i)
    .map(s => s.trim())
    .filter(s => s.length > 2);
}

function getPhotoContext(m, tags = {}) {
  const t = tags || {};
  const wikiTitle = String(t.wikipedia || '').includes(':')
    ? String(t.wikipedia).split(':').slice(1).join(':').replace(/_/g, ' ').trim()
    : '';
  const city = String(t['addr:city'] || t['addr:town'] || t['is_in:city'] || m?.searchMeta?.city || '').trim();
  const district = String(t['addr:district'] || t['addr:suburb'] || t['addr:neighbourhood'] || '').trim();
  const province = String(t['addr:state'] || t['addr:province'] || t['is_in:state'] || m?.searchMeta?.province || '').trim();
  const generic = new Set(['cami','camii','mescit','mescid','mosque','masjid']);
  const nameTokens = [...new Set(tokenizePhotoTokens(`${m?.name || ''} ${wikiTitle}`).filter(tk => !generic.has(tk)))];
  const locTokens = [...new Set(tokenizePhotoTokens(`${city} ${district} ${province}`).filter(tk => !generic.has(tk)))];
  return { nameTokens, locTokens, hasStrongName: nameTokens.some(tk => tk.length >= 4) };
}

function canUseLoosePhotoFallback(m, tags = {}) {
  if (!m) return false;
  if (isPlaceholderMosqueName(m.name) || isGenericMosqueName(m.name)) return false;
  const ctx = getPhotoContext(m, tags);
  return ctx.hasStrongName;
}

function scoreCommonsTitleRelevance(title, ctx) {
  const txt = normalize(trLower(String(title || '').replace(/^file:/i, '').replace(/_/g, ' ')));
  if (!txt) return { score:0, matchedName:0 };
  const mosqueHint = /(cami|camii|mosque|masjid|mescit|mescid)/.test(txt) ? 8 : 0;
  let matchedName = 0;
  let matchedLoc = 0;
  for (const tk of ctx.nameTokens) {
    if (tk && txt.includes(tk)) matchedName++;
  }
  for (const tk of ctx.locTokens) {
    if (tk && txt.includes(tk)) matchedLoc++;
  }
  const score = (matchedName * 24) + (matchedLoc * 9) + mosqueHint;
  return { score, matchedName };
}

async function fetchCommonsBySearchTerm(term, ctx) {
  try {
    const api = `https://commons.wikimedia.org/w/api.php?action=query&generator=search&gsrsearch=${encodeURIComponent(term)}&gsrnamespace=6&gsrlimit=8&prop=imageinfo&iiprop=url&format=json&origin=*`;
    const r = await fetch(api);
    if (!r.ok) return null;
    const d = await r.json();
    const pages = Object.values(d?.query?.pages || {});
    let best = null;
    for (const p of pages) {
      const title = String(p?.title || '');
      const isPhotoLike = /\.(jpg|jpeg|png|webp)$/i.test(title);
      const url = p?.imageinfo?.[0]?.url;
      if (!url || !isPhotoLike) continue;
      const rel = scoreCommonsTitleRelevance(title, ctx);
      if (rel.matchedName < 1) continue;
      if (!best || rel.score > best.score) best = { url, score:rel.score };
    }
    return best && best.score >= 24 ? best.url : null;
  } catch { return null; }
}

async function fetchCommonsFallbackPhoto(m, tags) {
  const ctx = getPhotoContext(m, tags);
  const terms = buildPhotoFallbackTerms(m, tags);
  for (const term of terms) {
    const url = await fetchCommonsBySearchTerm(term, ctx);
    if (url) return { url, source:'© Wikimedia Commons (search)' };
  }
  return null;
}

// ── Wikipedia summary
async function loadWikipedia(m, tags) {
  const sec = document.getElementById('dp-wiki-section');
  const body = document.getElementById('dp-wiki-body');
  const link = document.getElementById('dp-wiki-link');
  sec.style.display = 'none';

  const wiki = tags.wikipedia;
  if (!wiki) return;

  try {
    const [lang, ...titleParts] = wiki.includes(':') ? wiki.split(':') : ['tr', wiki];
    const title = titleParts.join(':');
    const api = `https://${lang}.wikipedia.org/w/api.php?action=query&titles=${encodeURIComponent(title)}&prop=extracts&exintro=true&exchars=600&format=json&origin=*`;
    const r = await fetch(api);
    const d = await r.json();
    const pages = d.query?.pages;
    if (!pages) return;
    const page = Object.values(pages)[0];
    if (!page?.extract) return;

    // Strip HTML tags for clean text
    const clean = page.extract.replace(/<[^>]+>/g,'').replace(/\n+/g,' ').trim();
    if (!clean) return;

    body.textContent = clean;
    link.href = `https://${lang}.wikipedia.org/wiki/${encodeURIComponent(title)}`;
    link.textContent = t.wikiRead(lang);
    sec.style.display = '';
  } catch { sec.style.display = 'none'; }
}

// ── Compass canvas
function drawDetailCompass(m) {
  const isEn = currentLang === 'en';
  const canvas = document.getElementById('dp-compass');
  const ctx = canvas.getContext('2d');
  const cx = 60, cy = 60, r = 52;
  ctx.clearRect(0, 0, 120, 120);

  // Outer ring
  ctx.beginPath(); ctx.arc(cx,cy,r,0,Math.PI*2);
  ctx.strokeStyle = '#6a9ec9'; ctx.lineWidth = 1.5; ctx.stroke();

  // Cardinal labels
  const cardinals = isEn ? [['N',0],['E',90],['S',180],['W',270]] : [['K',0],['D',90],['G',180],['B',270]];
  ctx.font = '8px Manrope,monospace'; ctx.fillStyle = 'rgba(255,255,255,.50)'; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
  cardinals.forEach(([lbl, deg]) => {
    const rad = (deg - 90) * Math.PI / 180;
    ctx.fillText(lbl, cx + (r-8)*Math.cos(rad), cy + (r-8)*Math.sin(rad));
  });

  // Tick marks
  for (let d=0; d<360; d+=30) {
    const rad = (d-90)*Math.PI/180;
    const len = d%90===0 ? 7 : 4;
    ctx.beginPath();
    ctx.moveTo(cx+(r-2)*Math.cos(rad), cy+(r-2)*Math.sin(rad));
    ctx.lineTo(cx+(r-2-len)*Math.cos(rad), cy+(r-2-len)*Math.sin(rad));
    ctx.strokeStyle = '#84b3d7'; ctx.lineWidth = 1; ctx.stroke();
  }

  // Qibla direction (gold dashed)
  const qRad = (m.qibla - 90) * Math.PI / 180;
  ctx.beginPath();
  ctx.moveTo(cx, cy);
  ctx.lineTo(cx + (r-12)*Math.cos(qRad), cy + (r-12)*Math.sin(qRad));
  ctx.strokeStyle = '#c9a84c'; ctx.lineWidth = 2; ctx.setLineDash([4,3]); ctx.stroke();
  ctx.setLineDash([]);
  // Qibla arrowhead
  drawArrow(ctx, cx, cy, qRad, r-12, '#c9a84c', 2);

  // Building axis (colored by status)
  if (m.axis !== null) {
    const col = m.status==='correct'?'#4ade80':m.status==='wrong'?'#f87171':'#fbbf24';
    const fd = closestDirection(m.axis, m.qibla);
    const bRad = (fd - 90) * Math.PI / 180;
    // Draw full axis (both directions)
    const bRad2 = bRad + Math.PI;
    ctx.beginPath();
    ctx.moveTo(cx + (r-18)*Math.cos(bRad2), cy + (r-18)*Math.sin(bRad2));
    ctx.lineTo(cx + (r-18)*Math.cos(bRad),  cy + (r-18)*Math.sin(bRad));
    ctx.strokeStyle = col; ctx.lineWidth = 2.5; ctx.stroke();
    drawArrow(ctx, cx, cy, bRad, r-18, col, 2.5);
  }

  // Center dot
  ctx.beginPath(); ctx.arc(cx,cy,3,0,Math.PI*2);
  ctx.fillStyle = '#e8e4d8'; ctx.fill();

  // Legend
  ctx.font = '7px Manrope,monospace'; ctx.textAlign = 'left'; ctx.textBaseline = 'middle';
  ctx.fillStyle = '#c9a84c'; ctx.fillRect(4,108,12,2);
  ctx.fillStyle = '#c9a84c'; ctx.fillText(isEn ? 'Qibla' : 'Kıble', 19, 109);
  if (m.axis !== null) {
    const col = m.status==='correct'?'#4ade80':m.status==='wrong'?'#f87171':'#fbbf24';
    ctx.fillStyle = col; ctx.fillRect(60,108,12,2);
    ctx.fillStyle = col; ctx.fillText(isEn ? 'Axis' : 'Bina', 75, 109);
  }
}

function drawArrow(ctx, cx, cy, angleRad, dist, color, lw) {
  const tipX = cx + dist*Math.cos(angleRad);
  const tipY = cy + dist*Math.sin(angleRad);
  const headLen = 7;
  const headAngle = 0.45;
  ctx.beginPath();
  ctx.moveTo(tipX - headLen*Math.cos(angleRad-headAngle), tipY - headLen*Math.sin(angleRad-headAngle));
  ctx.lineTo(tipX, tipY);
  ctx.lineTo(tipX - headLen*Math.cos(angleRad+headAngle), tipY - headLen*Math.sin(angleRad+headAngle));
  ctx.strokeStyle = color; ctx.lineWidth = lw; ctx.stroke();
}

// ── Tags table
const DP_TAG_PRIORITY = ['name','name:tr','name:ar','name:en','amenity','religion','denomination',
  'start_date','building:start_date','architect','heritage','wikipedia','wikidata',
  'wikimedia_commons','image','website','phone','addr:street','addr:city','operator',
  'building','building:levels','capacity','access','opening_hours'];

function renderTagsTable(tags) {
  const el = document.getElementById('dp-tags');
  const title = document.getElementById('dp-tags-title');
  const allKeys = Object.keys(tags);
  if (!allKeys.length) { el.innerHTML=`<div style="color:rgba(255,255,255,.50);font-size:11px">${uiCopy().tagsNotFound}</div>`; return; }

  // Sort: priority first, then alphabetical
  const sorted = [...allKeys].sort((a,b) => {
    const ai = DP_TAG_PRIORITY.indexOf(a), bi = DP_TAG_PRIORITY.indexOf(b);
    if (ai>=0 && bi>=0) return ai-bi;
    if (ai>=0) return -1;
    if (bi>=0) return 1;
    return a.localeCompare(b);
  });

  title.textContent = uiCopy().tagsTitle(allKeys.length);

  el.innerHTML = sorted.map(k => {
    let v = escHtml(tags[k]);
    // Linkify URLs
    if (typeof tags[k] === 'string' && /^https?:\/\//i.test(tags[k])) {
      const url = tags[k];
      const short = url.length>40 ? url.slice(0,40)+'…' : url;
      v = `<a href="${escHtml(url)}" target="_blank" rel="noopener">${escHtml(short)}</a>`;
    }
    // Wikipedia: linkify
    if (k === 'wikipedia' && typeof tags[k] === 'string') {
      const [rawLang,...tp] = tags[k].split(':');
      const lang = /^[a-z-]{2,12}$/i.test(rawLang) ? rawLang.toLowerCase() : 'tr';
      const title2 = tp.join(':');
      v = `<a href="https://${lang}.wikipedia.org/wiki/${encodeURIComponent(title2)}" target="_blank" rel="noopener">${escHtml(tags[k])}</a>`;
    }
    if (k === 'wikidata' && typeof tags[k] === 'string') {
      v = `<a href="https://www.wikidata.org/wiki/${encodeURIComponent(tags[k])}" target="_blank" rel="noopener">${escHtml(tags[k])}</a>`;
    }
    return `<div class="dp-tag-row"><span class="dp-tag-k">${escHtml(k)}</span><span class="dp-tag-v">${v}</span></div>`;
  }).join('');
}

async function renderInteriorSection(m, tags) {
  const gallery = document.getElementById('dp-int-gallery');
  const meta = document.getElementById('dp-int-meta');
  const evList = document.getElementById('dp-int-ev-list');
  const axisInput = document.getElementById('dp-int-axis');
  const axisVal = document.getElementById('dp-int-axis-val');
  const urlInput = document.getElementById('dp-int-url');
  const noteInput = document.getElementById('dp-int-note');

  axisInput.value = Math.round((m.axis ?? m.qibla) % 180);
  axisVal.textContent = axisInput.value + '°';
  urlInput.value = '';
  noteInput.value = '';

  const t = uiCopy();
  gallery.innerHTML = `<div class="dp-int-meta">${t.interiorSearching}</div>`;
  meta.textContent = '';
  const photos = await resolveInteriorPhotos(m);
  if (!photos.length) {
    gallery.innerHTML = `<div class="dp-int-meta">${t.interiorNotFound}</div>`;
  } else {
    gallery.innerHTML = photos.map((p,i) => `
      <div class="dp-int-thumb" onclick="window.open('${escHtml(p.url)}','_blank')">
        <img src="${escHtml(p.url)}" alt="${escHtml(t.interiorGalleryAlt(m?.name, i))}"/>
        <span>${p.source==='commons-category'?'Commons':'Arama'}</span>
      </div>
    `).join('');
  }
  ensureImageAltAttributes(gallery);

  const list = getInteriorEvidenceList(m);
  const manualRec = getManualAxisRecord(m);
  meta.textContent = list.length ? t.interiorSaved(list.length, list[list.length-1].ts) : t.interiorNone;

  evList.innerHTML = list.length
    ? list.map((ev, idx) => `
      <div class="dp-int-ev-row">
        <div class="dp-int-ev-main">
          ${Number(ev.axis).toFixed(1)}° · ${t.confidence} ${(Number(ev.confidence||0)*100|0)}%
          <div class="dp-int-ev-sub">${escHtml(ev.note || ev.sourceUrl || t.manualEntry)}</div>
        </div>
        <button class="dp-int-ev-del" onclick="removeInteriorEvidence(${idx})">${t.delete}</button>
      </div>
    `).join('')
    : `<div class="dp-int-meta">${t.evidenceEmpty}</div>`;

  if (manualRec?.axis != null) {
    const mod = manualRec.moderation || {};
    const row = document.createElement('div');
    row.className = 'dp-int-ev-row';
    row.innerHTML = `
      <div class="dp-int-ev-main">
        ${t.manualAxis}: ${Number(manualRec.axis).toFixed(1)}° · AI: ${(mod.status || 'none').toUpperCase()}
        <div class="dp-int-ev-sub">${t.score}: ${mod.score!=null ? (mod.score*100|0)+'%' : '—'} · ${new Date(manualRec.ts || Date.now()).toLocaleString(currentLang === 'en' ? 'en-US' : 'tr-TR')}</div>
      </div>
      <button class="dp-int-ev-del" onclick="deleteManualAxis()">${t.delete}</button>
    `;
    evList.appendChild(row);
  }
  if (manualRec?.axis != null) {
    const mod = manualRec.moderation || {};
    setManualStatus(
      currentLang === 'en'
        ? `Saved: ${Number(manualRec.axis).toFixed(1)}° · AI ${String(mod.status || 'none').toUpperCase()}`
        : `Kayıtlı: ${Number(manualRec.axis).toFixed(1)}° · AI ${String(mod.status || 'none').toUpperCase()}`
    );
  } else {
    setManualStatus(t.ready);
  }
}

function saveInteriorEvidence() {
  const m = window._lastClickedMosque;
  if (!m) return;
  const axis = toAxis180(document.getElementById('dp-int-axis').value);
  const confidence = Math.min(1, Math.max(0.2, Number(document.getElementById('dp-int-conf').value) || 0.75));
  const sourceUrl = document.getElementById('dp-int-url').value.trim();
  const note = document.getElementById('dp-int-note').value.trim();
  const key = getMosqueKey(m);
  const list = getInteriorEvidenceList(m);
  list.push({
    axis,
    confidence,
    sourceUrl,
    note,
    ts: Date.now(),
    source: 'manual'
  });
  interiorDB[key] = list.slice(-12);
  saveInteriorDB();
  applyAxisFusion(m);
  renderAll();
  populateDetailPanel(m);
  toast(uiCopy().interiorSavedToast, 2600);
}

function removeInteriorEvidence(idx) {
  const m = window._lastClickedMosque;
  if (!m) return;
  const key = getMosqueKey(m);
  const list = getInteriorEvidenceList(m);
  if (idx < 0 || idx >= list.length) return;
  list.splice(idx, 1);
  interiorDB[key] = list;
  saveInteriorDB();
  applyAxisFusion(m);
  renderAll();
  populateDetailPanel(m);
  toast(uiCopy().interiorRemovedToast, 2200);
}

function deleteManualAxis() {
  const m = window._lastClickedMosque;
  if (!m) return;
  delete manualAxisDB[getMosqueKey(m)];
  saveManualAxisDB();
  applyAxisFusion(m);
  renderAll();
  populateDetailPanel(m);
  toast(currentLang === 'en' ? 'Manual axis record deleted' : 'Manuel aks kaydı silindi', 2000);
}

function renderExplainability(m) {
  const el = document.getElementById('dp-explain');
  if (!el) return;
  const t = uiCopy();
  const badges = (m.qualityBadges || []).map(b => `<span class="badge">${escHtml(b)}</span>`).join(' ');
  const interiorAxis = getInteriorAxis(m);
  const manualRec = getManualAxisRecord(m);
  const items = [
    [t.explainMethod, m.method || '—'],
    [t.explainFusion, m.fusion?.reliability!=null ? `${Math.round(m.fusion.reliability*100)}%` : '—'],
    [t.explainGeom, m.geomComplexity!=null ? `${Math.round(m.geomComplexity*100)}%` : '—'],
    [t.explainEvidence, String(m.fusion?.candidates ?? 0)],
    [t.explainRawAxis, m.baseAxis!=null ? `${m.baseAxis.toFixed(2)}°` : '—'],
    [t.explainInteriorAxis, interiorAxis!=null ? `${interiorAxis.toFixed(2)}°` : '—'],
    [t.explainConversionHint, m.convertedFrom?.converted ? (m.convertedFrom.previous || 'var') : 'yok'],
    [t.explainAiModeration, manualRec?.moderation?.status || 'none']
  ];
  el.innerHTML = `
    <div class="lab-row"><span class="lab-k">${t.explainBadges}</span><span class="lab-v">${badges || '—'}</span></div>
    ${items.map(([k,v]) => `<div class="lab-row"><span class="lab-k">${escHtml(k)}</span><span class="lab-v">${escHtml(v)}</span></div>`).join('')}
    ${m.convertedFrom?.evidence ? `<div class="lab-row"><span class="lab-k">${t.explainConversionProof}</span><span class="lab-v">${escHtml(m.convertedFrom.evidence)}</span></div>` : ''}
    ${manualRec?.moderation?.reasons?.length ? `<div class="lab-row"><span class="lab-k">${t.explainAiNotes}</span><span class="lab-v">${escHtml(manualRec.moderation.reasons.join(', '))}</span></div>` : ''}
  `;
}

// ── Action buttons
function renderActions(m, tags) {
  const el = document.getElementById('dp-actions');
  const osmUrl = `https://www.openstreetmap.org/${m.osmType||'way'}/${m.id}`;
  const editUrl = `https://www.openstreetmap.org/edit?${m.osmType||'way'}=${m.id}`;
  const gmUrl   = `https://www.google.com/maps?q=${m.lat},${m.lng}`;
  const coordStr= `${m.lat.toFixed(6)}, ${m.lng.toFixed(6)}`;

  let wikiAction = '';
  if (typeof tags.wikipedia === 'string' && tags.wikipedia.includes(':')) {
    const [rawLang, ...rest] = tags.wikipedia.split(':');
    const lang = /^[a-z-]{2,12}$/i.test(rawLang) ? rawLang.toLowerCase() : 'tr';
    const title = rest.join(':').trim();
    if (title) {
      wikiAction = `<a class="dp-action-btn" href="https://${lang}.wikipedia.org/wiki/${encodeURIComponent(title)}" target="_blank" rel="noopener"> Wikipedia</a>`;
    }
  }

  el.innerHTML = `
    <button class="dp-action-btn" onclick="focusMosqueOnMap()"> ${uiCopy().showOnMap}</button>
    <button class="dp-action-btn" onclick="enrichSelectedMosqueName(true)"> ${uiCopy().findName}</button>
    <button class="dp-action-btn" onclick="open3D()"> 3D Analiz</button>
    <a class="dp-action-btn" href="${osmUrl}" target="_blank" rel="noopener"> ${uiCopy().viewOnOsm}</a>
    <a class="dp-action-btn" href="${editUrl}" target="_blank" rel="noopener"> ${uiCopy().editOnOsm}</a>
    <a class="dp-action-btn" href="${gmUrl}" target="_blank" rel="noopener"> Google Maps</a>
    <button class="dp-action-btn" onclick="navigator.clipboard?.writeText('${coordStr}').then(()=>toast('${uiCopy().coordsCopied}'))"> ${uiCopy().copyCoords}</button>
    ${wikiAction}
  `;
}

function focusMosqueOnMap() {
  const m = window._lastClickedMosque;
  if (!m || !map) return;
  closeDetailPanel();
  map.flyTo([m.lat, m.lng], Math.max(map.getZoom() || 15, 16), { duration: 0.7 });
  setTimeout(() => {
    const marker = renderLayers.find(layer => layer?.mosque?.id == m.id);
    if (marker?.bringToFront) marker.bringToFront();
  }, 450);
}

async function enrichSelectedMosqueName(force = false) {
  const m = window._lastClickedMosque;
  if (!m) return;
  const old = m.name;
  const t = uiCopy();
  toast(t.resolvingName, 1800);
  try {
    const resolved = await enrichMosqueName(m, { force });
    if (resolved && resolved !== old) {
      populateDetailPanel(m);
      const bounds = map?.getBounds?.().pad(0.1);
      if (bounds) {
        const visible = [...mosqueDB.values()].filter(x => bounds.contains([x.lat, x.lng]));
        updateList(visible);
      }
      toast(t.nameUpdated(resolved), 2800);
    } else if (resolved) {
      toast(t.nameVerified(resolved), 2400);
    } else {
      toast(t.nameNotFound, 2600);
    }
  } catch (e) {
    toast(t.nameResolveFailed(e?.message || 'bilinmeyen hata'), 3200);
  }
}

function setManualStatus(msg) {
  const el = document.getElementById('dp-manual-status');
  if (el) el.textContent = msg;
}

function clearManualCaptureVisuals() {
  manualCapture.markers.forEach(mk => { try { map.removeLayer(mk); } catch {} });
  manualCapture.markers = [];
  if (manualCapture.line) { try { map.removeLayer(manualCapture.line); } catch {} }
  manualCapture.line = null;
  manualCapture.points = [];
}

function cancelManualAxisCapture() {
  if (!map) return;
  manualCapture.active = false;
  map.off('click', onManualMapClick);
  clearManualCaptureVisuals();
  setManualStatus(currentLang === 'en' ? 'Cancelled' : 'İptal edildi');
}

function startManualAxisCapture() {
  const m = window._lastClickedMosque;
  if (!m || !map) { toast(currentLang === 'en' ? 'Select a mosque first' : 'Önce bir cami seçin', 2000); return; }
  cancelManualAxisCapture();
  manualCapture.active = true;
  setManualStatus(currentLang === 'en' ? 'Select the 1st point on the map' : 'Haritada 1. noktayı seçin');
  map.on('click', onManualMapClick);
}

function onManualMapClick(e) {
  if (!manualCapture.active) return;
  const p = [e.latlng.lat, e.latlng.lng];
  manualCapture.points.push(p);
  const mk = L.circleMarker(p, { radius:6, color:'#fff', weight:1.5, fillColor:'#c9a84c', fillOpacity:1 }).addTo(map);
  manualCapture.markers.push(mk);
  if (manualCapture.points.length === 1) {
    setManualStatus(currentLang === 'en' ? 'Select the 2nd point' : '2. noktayı seçin');
    return;
  }
  const [a,b] = manualCapture.points;
  manualCapture.line = L.polyline([a,b], { color:'#c9a84c', weight:3, dashArray:'6 4' }).addTo(map);
  const brg = bearing(a[0], a[1], b[0], b[1]);
  const axis = toAxis180(brg);
  const m = window._lastClickedMosque;
  const mod = applyManualAxisSubmission(m, axis, 'map-2point');
  setManualStatus(`AI: ${mod.status.toUpperCase()} · ${currentLang === 'en' ? 'score' : 'skor'} ${(mod.score*100|0)}% · ${currentLang === 'en' ? 'axis' : 'aks'} ${axis.toFixed(1)}°`);
  manualCapture.active = false;
  map.off('click', onManualMapClick);
  renderAll();
  populateDetailPanel(m);
  toast(
    currentLang === 'en'
      ? `Manual axis ${mod.status === 'accepted' ? 'accepted' : mod.status === 'pending' ? 'sent for review' : 'rejected'}`
      : `Manuel aks ${mod.status === 'accepted' ? 'kabul edildi' : mod.status === 'pending' ? 'incelemeye alındı' : 'reddedildi'}`,
    2800
  );
}

function compassOverlayClick(e) {
  if (e.target === document.getElementById('cmps-overlay')) closeCompass();
}

function openCompass() {
  document.getElementById('cmps-overlay').classList.add('show');
  document.getElementById('btn-compass')?.classList.add('active');
  document.getElementById('compass-fab')?.classList.add('active');
  document.getElementById('btn-map-sync')?.classList.toggle('active', uiState.mapSyncWithCompass);
  startCompass();
}
function closeCompass() {
  document.getElementById('cmps-overlay').classList.remove('show');
  document.getElementById('btn-compass')?.classList.remove('active');
  if (!uiState.liveMapCompass) document.getElementById('compass-fab')?.classList.remove('active');
  if (!uiState.liveMapCompass) stopCompass();
  if (uiState.mapSyncWithCompass && !uiState.liveMapCompass) {
    uiState.mapSyncWithCompass = false;
    document.getElementById('btn-map-sync')?.classList.remove('active');
    applyMapHeadingRotation(null);
  }
  updateCompassFabUi();
}

async function requestCompassPermission() {
  try {
    if (typeof DeviceOrientationEvent !== 'undefined' && typeof DeviceOrientationEvent.requestPermission === 'function') {
      const p = await DeviceOrientationEvent.requestPermission();
      if (p !== 'granted') { toast(uiCopy().sensorDenied, 2200); return false; }
    }
    startCompass();
    return true;
  } catch {
    toast(uiCopy().sensorFailed, 2200);
    return false;
  }
}

function refreshCompassLocation() {
  if (!navigator.geolocation) return;
  navigator.geolocation.getCurrentPosition(pos => {
    setUserGeoState(pos.coords.latitude, pos.coords.longitude, true);
    compassState.loc = { lat: pos.coords.latitude, lng: pos.coords.longitude };
    compassState.qibla = qiblaAngle(compassState.loc.lat, compassState.loc.lng);
    drawCompass();
  }, () => {
    const c = map?.getCenter?.();
    if (c) {
      compassState.loc = { lat:c.lat, lng:c.lng };
      compassState.qibla = qiblaAngle(c.lat, c.lng);
      drawCompass();
    }
  }, { enableHighAccuracy:true, timeout:8000 });
}

function onDeviceOrientation(ev) {
  const raw = ev.webkitCompassHeading != null ? ev.webkitCompassHeading : (ev.absolute ? ev.alpha : null);
  if (raw == null) return;
  compassState.heading = (360 - raw + 360) % 360;
  applyMapHeadingRotation(compassState.heading);
  drawCompass();
}

function startCompass() {
  if (compassState.running) return;
  compassState.running = true;
  refreshCompassLocation();
  window.addEventListener('deviceorientation', onDeviceOrientation, true);
  drawCompass();
}

function stopCompass() {
  compassState.running = false;
  window.removeEventListener('deviceorientation', onDeviceOrientation, true);
}

function drawCompass() {
  const cv = document.getElementById('cmps-canvas');
  const rows = document.getElementById('cmps-rows');
  if (!cv || !rows) return;
  const ctx = cv.getContext('2d');
  const W = cv.width, H = cv.height, cx=W/2, cy=H/2, r=110;
  ctx.clearRect(0,0,W,H);
  ctx.beginPath(); ctx.arc(cx,cy,r,0,Math.PI*2); ctx.fillStyle='#1b4f7f'; ctx.fill();
  ctx.strokeStyle='#6a9ec9'; ctx.lineWidth=2; ctx.stroke();
  for (let d=0; d<360; d+=15) {
    const rr = toRad(d-90);
    const len = d%90===0?14:d%45===0?10:6;
    ctx.beginPath();
    ctx.moveTo(cx+Math.cos(rr)*(r-2), cy+Math.sin(rr)*(r-2));
    ctx.lineTo(cx+Math.cos(rr)*(r-len), cy+Math.sin(rr)*(r-len));
    ctx.strokeStyle = '#84b3d7'; ctx.lineWidth=1; ctx.stroke();
  }
  const heading = compassState.heading;
  const qibla = compassState.qibla;
  if (heading != null) {
    const h = toRad(heading-90);
    ctx.beginPath(); ctx.moveTo(cx,cy);
    ctx.lineTo(cx+Math.cos(h)*(r-28), cy+Math.sin(h)*(r-28));
    ctx.strokeStyle='#60a5fa'; ctx.lineWidth=3; ctx.stroke();
  }
  if (qibla != null) {
    const q = toRad(qibla-90);
    ctx.beginPath(); ctx.moveTo(cx,cy);
    ctx.lineTo(cx+Math.cos(q)*(r-20), cy+Math.sin(q)*(r-20));
    ctx.strokeStyle='#c9a84c'; ctx.lineWidth=3; ctx.setLineDash([6,4]); ctx.stroke(); ctx.setLineDash([]);
  }
  ctx.beginPath(); ctx.arc(cx,cy,4,0,Math.PI*2); ctx.fillStyle='#e8e4d8'; ctx.fill();

  const diff = (heading != null && qibla != null)
    ? Math.min(Math.abs(((qibla-heading)+360)%360), Math.abs(((heading-qibla)+360)%360)).toFixed(1)+'°'
    : '—';
  const t = uiCopy();
  rows.innerHTML = `
    <div class="lab-row"><span class="lab-k">${t.compassDevice}</span><span class="lab-v">${heading!=null?heading.toFixed(1)+'°':'—'}</span></div>
    <div class="lab-row"><span class="lab-k">${t.compassQibla}</span><span class="lab-v">${qibla!=null?qibla.toFixed(1)+'°':'—'}</span></div>
    <div class="lab-row"><span class="lab-k">${t.compassDiff}</span><span class="lab-v">${diff}</span></div>
    <div class="lab-row"><span class="lab-k">${t.compassSync}</span><span class="lab-v">${uiState.mapSyncWithCompass ? t.on : t.off}</span></div>
    <div class="lab-row"><span class="lab-k">${t.compassLoc}</span><span class="lab-v">${compassState.loc ? `${compassState.loc.lat.toFixed(4)}, ${compassState.loc.lng.toFixed(4)}` : '—'}</span></div>
  `;
}

function m3dOverlayClick(e) {
  if (e.target === document.getElementById('m3d-overlay')) close3D();
}

async function loadThree() {
  if (window.THREE) return;
  await loadScript('https://unpkg.com/three@0.160.0/build/three.min.js');
}

function dispose3D() {
  if (m3dState.raf) cancelAnimationFrame(m3dState.raf);
  m3dState.raf = 0;
  if (m3dState.renderer) {
    try { m3dState.renderer.dispose(); } catch {}
  }
  m3dState = { renderer:null, scene:null, camera:null, raf:0, obj:null };
}

async function open3D() {
  const m = window._lastClickedMosque;
  if (!m) { toast(currentLang === 'en' ? 'Select a mosque first' : 'Önce bir cami seçin', 2200); return; }
  document.getElementById('m3d-overlay').classList.add('show');
  await loadThree();
  render3DScene(m);
}

function close3D() {
  document.getElementById('m3d-overlay').classList.remove('show');
  dispose3D();
}

function render3DScene(m) {
  const canvas = document.getElementById('m3d-canvas');
  const side = document.getElementById('m3d-side');
  if (!canvas || !window.THREE) return;
  dispose3D();
  const THREE = window.THREE;
  const w = canvas.clientWidth || 700;
  const h = canvas.clientHeight || 420;
  const renderer = new THREE.WebGLRenderer({ canvas, antialias:true });
  renderer.setSize(w, h, false);
  const scene = new THREE.Scene();
  scene.background = new THREE.Color(0x255b89);
  const camera = new THREE.PerspectiveCamera(45, w/h, 1, 5000);
  camera.position.set(0, 180, 300);
  camera.lookAt(0, 0, 0);
  const amb = new THREE.AmbientLight(0xffffff, 0.7);
  scene.add(amb);
  const dir = new THREE.DirectionalLight(0xffffff, 0.8);
  dir.position.set(120, 220, 80);
  scene.add(dir);

  const grid = new THREE.GridHelper(360, 18, 0x333344, 0x1d1d2a);
  scene.add(grid);

  let obj = null;
  if (m.polyCoords && m.polyCoords.length >= 4) {
    const lat0 = m.lat, lng0 = m.lng;
    const pts = m.polyCoords.map(([la,ln]) => ({
      x:(ln-lng0) * Math.cos(toRad(lat0)) * 111320,
      z:(la-lat0) * 111320
    }));
    const shape = new THREE.Shape();
    shape.moveTo(pts[0].x, pts[0].z);
    for (let i=1; i<pts.length; i++) shape.lineTo(pts[i].x, pts[i].z);
    const geo = new THREE.ExtrudeGeometry(shape, { depth:22, bevelEnabled:false });
    geo.rotateX(-Math.PI/2);
    geo.translate(0, 0, 0);
    const mat = new THREE.MeshStandardMaterial({ color:0x4b5563, metalness:0.1, roughness:0.85 });
    obj = new THREE.Mesh(geo, mat);
    scene.add(obj);
  } else {
    const geo = new THREE.BoxGeometry(70, 22, 45);
    const mat = new THREE.MeshStandardMaterial({ color:0x4b5563 });
    obj = new THREE.Mesh(geo, mat);
    scene.add(obj);
  }

  const qDir = m.qibla;
  const aDir = m.axis ?? m.baseAxis;
  const mkLine = (deg, color, len, y=12) => {
    if (deg == null) return null;
    const r = toRad(deg);
    const p2 = new THREE.Vector3(Math.sin(r)*len, y, Math.cos(r)*len);
    const g = new THREE.BufferGeometry().setFromPoints([new THREE.Vector3(0,y,0), p2]);
    const mat = new THREE.LineBasicMaterial({ color });
    const line = new THREE.Line(g, mat);
    scene.add(line);
    return line;
  };
  mkLine(qDir, 0xc9a84c, 140, 15);
  mkLine(aDir, 0x7c6ad8, 120, 13);
  const iAxis = getInteriorAxis(m);
  mkLine(iAxis, 0x4ade80, 100, 11);

  side.innerHTML = `
    <div class="lab-row"><span class="lab-k">${currentLang === 'en' ? 'Mosque' : 'Cami'}</span><span class="lab-v">${escHtml(m.name)}</span></div>
    <div class="lab-row"><span class="lab-k">${currentLang === 'en' ? 'Qibla' : 'Kıble'}</span><span class="lab-v">${m.qibla.toFixed(2)}°</span></div>
    <div class="lab-row"><span class="lab-k">${currentLang === 'en' ? 'Final axis' : 'Nihai aks'}</span><span class="lab-v">${m.axis!=null?m.axis.toFixed(2)+'°':'—'}</span></div>
    <div class="lab-row"><span class="lab-k">${currentLang === 'en' ? 'Interior axis' : 'İç aks'}</span><span class="lab-v">${iAxis!=null?iAxis.toFixed(2)+'°':'—'}</span></div>
    <div class="lab-row"><span class="lab-k">${currentLang === 'en' ? 'Deviation' : 'Sapma'}</span><span class="lab-v">${m.diff!=null?m.diff.toFixed(2)+'°':'—'}</span></div>
    <div class="lab-row"><span class="lab-k">${currentLang === 'en' ? 'Confidence' : 'Güven'}</span><span class="lab-v">${m.confidence ?? '—'}/100</span></div>
  `;

  const tick = () => {
    if (obj) obj.rotation.y += 0.004;
    renderer.render(scene, camera);
    m3dState.raf = requestAnimationFrame(tick);
  };
  m3dState = { renderer, scene, camera, raf:0, obj };
  tick();
}



// ══════════════════════════════════════════════════════════════
//  LEADERBOARD (Adım 5)
// ══════════════════════════════════════════════════════════════

const LB_KEY = 'qibla-leaderboard-v2';
const LB_MODE_KEY = 'qibla-leaderboard-mode-v1';

// Pre-seeded cities with approximate data (will be replaced when user analyses them)
const LB_SEEDS = [
  { city:'İstanbul',  country:'Türkiye',  region:'turkey'  },
  { city:'Ankara',    country:'Türkiye',  region:'turkey'  },
  { city:'İzmir',     country:'Türkiye',  region:'turkey'  },
  { city:'Konya',     country:'Türkiye',  region:'turkey'  },
  { city:'Bursa',     country:'Türkiye',  region:'turkey'  },
  { city:'Cairo',     country:'Mısır',    region:'mideast' },
  { city:'Istanbul',  country:'Türkiye',  region:'turkey'  },
  { city:'Tehran',    country:'İran',     region:'mideast' },
  { city:'Baghdad',   country:'Irak',     region:'mideast' },
  { city:'Riyadh',    country:'S.Arabistan', region:'mideast' },
  { city:'Dubai',     country:'BAE',      region:'mideast' },
  { city:'Karachi',   country:'Pakistan', region:'asia'    },
  { city:'Lahore',    country:'Pakistan', region:'asia'    },
  { city:'Dhaka',     country:'Bangladeş',region:'asia'    },
  { city:'Jakarta',   country:'Endonezya',region:'asia'    },
  { city:'Casablanca',country:'Fas',      region:'africa'  },
  { city:'Lagos',     country:'Nijerya',  region:'africa'  },
  { city:'London',    country:'İngiltere',region:'europe'  },
  { city:'Berlin',    country:'Almanya',  region:'europe'  },
  { city:'Paris',     country:'Fransa',   region:'europe'  },
];

let lbData = [];       // array of entry objects
let lbRegion = 'all';
let lbSort = 'pct';
let lbDataset = safeStorageGet(LB_MODE_KEY, 'qibla') === 'admin' ? 'admin' : 'qibla';

// Entry schema:
// { city, country, region, pct, grade, count, withData, avg, min, max, median, perfect, lat, lng, analysedAt, tol }

function lbLoad() {
  try { lbData = JSON.parse(safeStorageGet(LB_KEY, '[]')) || []; } catch { lbData = []; }
}

function lbSave() {
  try { safeStorageSet(LB_KEY, JSON.stringify(lbData)); } catch {}
}

function lbFindEntry(city) {
  return lbData.find(e => trLower(e.city) === trLower(city));
}

function lbUpsert(entry) {
  const idx = lbData.findIndex(e => trLower(e.city) === trLower(entry.city));
  if (idx >= 0) lbData[idx] = entry;
  else lbData.push(entry);
  lbSave();
}

function lbDelete(city) {
  lbData = lbData.filter(e => trLower(e.city) !== trLower(city));
  lbSave();
}

function lbClearAll() {
  if (!confirm(currentLang === 'en' ? 'All ranking data will be deleted. Are you sure?' : 'Tüm sıralama verileri silinecek. Emin misiniz?')) return;
  lbData = [];
  lbSave();
  renderLeaderboard();
}

// Detect region from country/city name heuristic
function detectRegion(city, country) {
  const c = trLower(country || '');
  const ci = trLower(city || '');
  if (/turkiye|turkey|türkiye/.test(c+ci)) return 'turkey';
  if (/misir|egypt|irak|iraq|iran|suriye|syria|suudi|saudi|kuveyt|kuwait|katar|qatar|bae|uae|ürdün|jordan|lübnan|lebanon|yemen|oman/.test(c)) return 'mideast';
  if (/pakistan|hindistan|india|banglades|endonezya|indonesia|malezya|malaysia|afganistan|afghanistan/.test(c)) return 'asia';
  if (/fas|morocco|nijerya|nigeria|tanzanya|tanzania|kenya|senegal|tunus|tunisia|libya|cezayir|algeria|etiyopya|ethiopia/.test(c)) return 'africa';
  if (/ingiltere|england|uk|almanya|germany|fransa|france|hollanda|netherlands|ispanya|spain|italya|italy|belcika|belgium/.test(c)) return 'europe';
  return 'other';
}

function gradeColor(grade) {
  return grade==='A'?'#4ade80':grade==='B'?'#a3e635':grade==='C'?'#fbbf24':grade==='D'?'#f87171':'rgba(255,255,255,.50)';
}

function pctColor(pct) {
  if (pct === null) return 'rgba(255,255,255,.50)';
  if (pct >= 80) return '#4ade80';
  if (pct >= 60) return '#a3e635';
  if (pct >= 40) return '#fbbf24';
  return '#f87171';
}

// ── Open / close
function openLeaderboard() {
  lbLoad();
  document.getElementById('lb-overlay').classList.add('show');
  document.getElementById('btn-lb').classList.add('active');
  lbSetDataset(lbDataset, true);
  renderLeaderboard();
}

function closeLeaderboard() {
  document.getElementById('lb-overlay').classList.remove('show');
  document.getElementById('btn-lb').classList.remove('active');
}

function lbOverlayClick(e) {
  if (e.target === document.getElementById('lb-overlay')) closeLeaderboard();
}

// ── Filters & sort
function lbSetRegion(r) {
  lbRegion = r;
  document.querySelectorAll('.lb-filter').forEach(b => b.classList.toggle('active', b.dataset.region === r));
  renderLeaderboard();
}

function lbSetSort(s) {
  lbSort = s;
  document.querySelectorAll('.lb-sort').forEach(b => b.classList.toggle('active', b.dataset.sort === s));
  renderLeaderboard();
}

function lbSetDataset(mode, silent = false) {
  const t = uiCopy();
  lbDataset = mode === 'admin' ? 'admin' : 'qibla';
  safeStorageSet(LB_MODE_KEY, lbDataset);
  if (lbDataset === 'admin' && (lbSort === 'pct' || lbSort === 'avg')) lbSort = 'count';
  if (lbDataset === 'qibla' && lbSort === 'count') lbSort = 'pct';
  document.querySelectorAll('.lb-mode').forEach(b => b.classList.toggle('active', b.dataset.mode === lbDataset));
  document.querySelectorAll('.lb-sort').forEach(b => b.classList.toggle('active', b.dataset.sort === lbSort));
  const input = document.getElementById('lb-city-input');
  const addBtn = document.getElementById('lb-add-btn');
  if (input) {
    input.placeholder = lbDataset === 'admin'
      ? t.leaderboardProvincePlaceholder
      : t.leaderboardCityPlaceholder;
  }
  if (addBtn) addBtn.textContent = lbDataset === 'admin' ? t.leaderboardFetchCount : t.leaderboardAnalyze;
  if (!silent) renderLeaderboard();
}

function lbSelectAdminResult(items = []) {
  if (!items.length) return null;
  const prefType = new Set(['administrative','state','province','region','county','municipality']);
  const ranked = items.map(it => {
    let s = 0;
    const cls = trLower(it.class || '');
    const type = trLower(it.type || '');
    const osmType = trLower(it.osm_type || '');
    if (cls === 'boundary') s += 65;
    if (prefType.has(type)) s += 55;
    if (osmType === 'relation') s += 48;
    else if (osmType === 'way') s += 28;
    s += Number(it.importance || 0) * 30;
    return { it, s };
  }).sort((a,b) => b.s - a.s);
  return ranked[0]?.it || items[0];
}

function parseOverpassCount(elements = []) {
  const c = elements.find(x => x.type === 'count');
  const total = Number(c?.tags?.total ?? 0);
  return Number.isFinite(total) ? total : 0;
}

async function fetchMosqueCountByAreaId(areaId) {
  const q = `[out:json][timeout:90];
area(${areaId})->.a;
(
  nwr["amenity"="place_of_worship"]["religion"~"muslim|islam",i](area.a);
  nwr["amenity"="mosque"](area.a);
  nwr["building"="mosque"](area.a);
  nwr["place_of_worship"="mosque"](area.a);
  nwr["mosque"](area.a);
);
out count;`;
  const els = await fetchOverpassQuery(q);
  return parseOverpassCount(els);
}

async function fetchMosqueCountByBbox(s, w, n, e) {
  const q = `[out:json][timeout:90];
(
  nwr["amenity"="place_of_worship"]["religion"~"muslim|islam",i](${s},${w},${n},${e});
  nwr["amenity"="mosque"](${s},${w},${n},${e});
  nwr["building"="mosque"](${s},${w},${n},${e});
  nwr["place_of_worship"="mosque"](${s},${w},${n},${e});
  nwr["mosque"](${s},${w},${n},${e});
);
out count;`;
  const els = await fetchOverpassQuery(q);
  return parseOverpassCount(els);
}

async function lbCountAdminArea(queryText) {
  const t = uiCopy();
  const btn = document.getElementById('lb-add-btn');
  btn.disabled = true;
  const pw = document.getElementById('lb-progress-wrap');
  const pb = document.getElementById('lb-progress-bar');
  const pl = document.getElementById('lb-progress-label');
  pw.style.display = 'flex';
  pb.style.width = '8%';
  pl.textContent = t.leaderboardSearchingBoundary(queryText);
  try {
    const url = `https://nominatim.openstreetmap.org/search?q=${encodeURIComponent(queryText)}&format=jsonv2&limit=8&addressdetails=1`;
    const hits = await nominatimFetchJson(url, {'Accept-Language':'tr,en'});
    const best = lbSelectAdminResult(hits || []);
    if (!best) throw new Error(t.leaderboardBoundaryMissing);
    pb.style.width = '40%';
    pl.textContent = t.leaderboardBoundaryFound;

    const osmType = trLower(best.osm_type || '');
    const osmId = Number(best.osm_id);
    let total = 0;
    if (Number.isFinite(osmId) && (osmType === 'relation' || osmType === 'way')) {
      const areaId = (osmType === 'relation' ? 3600000000 : 2400000000) + osmId;
      total = await fetchMosqueCountByAreaId(areaId);
    } else if (Array.isArray(best.boundingbox) && best.boundingbox.length === 4) {
      const s = Number(best.boundingbox[0]), n = Number(best.boundingbox[1]);
      const w = Number(best.boundingbox[2]), e = Number(best.boundingbox[3]);
      total = await fetchMosqueCountByBbox(s, w, n, e);
    } else {
      throw new Error(t.leaderboardBoundaryUnreadable);
    }

    pb.style.width = '90%';
    const addr = best.address || {};
    const cityLike = addr.state || addr.county || addr.province || String(best.display_name || '').split(',')[0].trim() || queryText;
    const country = addr.country || '';
    const name = country ? `${cityLike} (${country})` : cityLike;
    const entry = {
      city: name,
      country,
      region: detectRegion(cityLike, country),
      pct: null,
      grade: '—',
      count: total,
      withData: null,
      avg: null, min: null, max: null, median: null, perfect: null,
      lat: Number(best.lat), lng: Number(best.lon),
      analysedAt: new Date().toISOString(),
      tol,
      mode: 'admin-count',
      source: 'overpass-area'
    };
    lbUpsert(entry);
    pb.style.width = '100%';
    pl.textContent = ` ${t.leaderboardCountResult(name, total)}`;
    await new Promise(res => setTimeout(res, 550));
    pw.style.display = 'none';
    renderLeaderboard();
    toast(` ${t.leaderboardCountDone(name, total)}`, 3600);
  } catch (err) {
    pw.style.display = 'none';
    toast(` ${t.leaderboardCountError(err?.message || 'bilinmeyen hata')}`, 5200);
  }
  btn.disabled = false;
}

// ── Filtered + sorted data
function lbFiltered() {
  let d = lbData.filter(e => (lbDataset === 'admin' ? e.mode === 'admin-count' : e.mode !== 'admin-count'));
  if (lbRegion !== 'all') d = d.filter(e => e.region === lbRegion);
  return d.slice().sort((a, b) => {
    if (lbDataset === 'admin') {
      if (lbSort === 'name') return trLower(a.city).localeCompare(trLower(b.city));
      return (b.count||0) - (a.count||0);
    }
    if (lbSort === 'pct') {
      if (a.pct === null && b.pct === null) return 0;
      if (a.pct === null) return 1;
      if (b.pct === null) return -1;
      return b.pct - a.pct;
    }
    if (lbSort === 'count') return (b.count||0) - (a.count||0);
    if (lbSort === 'avg') {
      if (a.avg === null && b.avg === null) return 0;
      if (a.avg === null) return 1;
      if (b.avg === null) return -1;
      return a.avg - b.avg; // lower avg = better
    }
    if (lbSort === 'name') return trLower(a.city).localeCompare(trLower(b.city));
    return 0;
  });
}

// ── Render
function renderLeaderboard() {
  const t = uiCopy();
  const filtered = lbFiltered();
  lbSetDataset(lbDataset, true);

  const hCity = document.getElementById('lb-h-city');
  const hBar = document.getElementById('lb-h-bar');
  const hPct = document.getElementById('lb-h-pct');
  const hNote = document.getElementById('lb-h-note');
  const hCount = document.getElementById('lb-h-count');
  const hAvg = document.getElementById('lb-h-avg');
  if (lbDataset === 'admin') {
    if (hCity) hCity.textContent = t.lbRegionCol;
    if (hBar) hBar.textContent = t.lbDensity;
    if (hPct) hPct.textContent = '—';
    if (hNote) hNote.textContent = t.lbType;
    if (hCount) hCount.textContent = t.lbMosquePrayer;
    if (hAvg) hAvg.textContent = t.lbSource;
  } else {
    if (hCity) hCity.textContent = t.lbCity;
    if (hBar) hBar.textContent = t.lbAccuracy;
    if (hPct) hPct.textContent = '%';
    if (hNote) hNote.textContent = t.lbNote;
    if (hCount) hCount.textContent = t.lbMosque;
    if (hAvg) hAvg.textContent = t.lbAvgShort;
  }

  // Summary strip
  const summary = document.getElementById('lb-summary');
  if (lbDataset === 'admin') {
    const adminRows = lbData.filter(e => e.mode === 'admin-count');
    const total = adminRows.length;
    const totalMosques = adminRows.reduce((s, e) => s + (e.count||0), 0);
    const top = adminRows.slice().sort((a,b)=>(b.count||0)-(a.count||0))[0];
    const avgCount = total ? Math.round(totalMosques / total) : null;
    summary.innerHTML = `
      <div class="lb-sum-item"><div class="lb-sum-val">${total}</div><div class="lb-sum-lbl">${t.lbTotalRegions}</div></div>
      <div class="lb-sum-item"><div class="lb-sum-val">${totalMosques.toLocaleString()}</div><div class="lb-sum-lbl">${t.lbTotalMosquesPrayer}</div></div>
      <div class="lb-sum-item"><div class="lb-sum-val">${top ? escHtml(top.city) : '—'}</div><div class="lb-sum-lbl">${t.lbTopRegion}</div></div>
      <div class="lb-sum-item"><div class="lb-sum-val">${avgCount!==null?avgCount.toLocaleString():'—'}</div><div class="lb-sum-lbl">${t.lbAvgRegionCount}</div></div>
    `;
  } else {
    const qRows = lbData.filter(e => e.mode !== 'admin-count');
    const total = qRows.length;
    const analysed = qRows.filter(e => e.pct !== null).length;
    const totalMosques = qRows.reduce((s, e) => s + (e.count||0), 0);
    const avgPct = analysed ? Math.round(qRows.filter(e=>e.pct!==null).reduce((s,e)=>s+e.pct,0)/analysed) : null;
    summary.innerHTML = `
      <div class="lb-sum-item"><div class="lb-sum-val">${total}</div><div class="lb-sum-lbl">${t.lbCity}</div></div>
      <div class="lb-sum-item"><div class="lb-sum-val">${analysed}</div><div class="lb-sum-lbl">${t.lbAnalysed}</div></div>
      <div class="lb-sum-item"><div class="lb-sum-val">${totalMosques.toLocaleString()}</div><div class="lb-sum-lbl">${t.lbTotalMosques}</div></div>
      <div class="lb-sum-item"><div class="lb-sum-val" style="color:${pctColor(avgPct)}">${avgPct!==null?avgPct+'%':'—'}</div><div class="lb-sum-lbl">${t.lbAvgAccuracy}</div></div>
    `;
  }

  // Updated timestamp
  const latestDate = lbData.map(e=>e.analysedAt).filter(Boolean).sort().reverse()[0];
  document.getElementById('lb-updated').textContent = latestDate ? t.lbUpdated(latestDate) : '';

  // Rows
  const container = document.getElementById('lb-rows');
  if (!filtered.length) {
    container.innerHTML = `<div class="lb-empty">
      <div class="lb-empty-icon"></div>
      <div>${lbData.length===0 ? t.lbEmptyCity : t.lbEmptyRegion}</div>
      ${lbData.length===0?`<div style="color:rgba(255,255,255,.50);font-size:11px;margin-top:8px">${t.lbExample}</div>`:''}
    </div>`;
    return;
  }

  const bestVal = lbDataset === 'admin'
    ? Math.max(...filtered.map(e=>e.count||0), 1)
    : Math.max(...filtered.map(e=>e.pct??0), 1);

  container.innerHTML = filtered.map((e, i) => {
    const rank = i + 1;
    const rankClass = rank===1?'lb-rank-1':rank===2?'lb-rank-2':rank===3?'lb-rank-3':'lb-rank-n';
    const rankIcon = rank===1?'':rank===2?'':rank===3?'':rank;
    const col = lbDataset === 'admin' ? '#60a5fa' : pctColor(e.pct);
    const barW = lbDataset === 'admin'
      ? Math.round(((e.count||0) / bestVal) * 100)
      : (e.pct !== null ? Math.round((e.pct/100)*100) : 0);
    const isCurrentCity = trLower(e.city) === trLower(currentCity);
    const needsAnalysis = e.pct === null;
    const dateStr = e.analysedAt ? new Date(e.analysedAt).toLocaleDateString('tr-TR',{day:'2-digit',month:'2-digit',year:'2-digit'}) : '—';
    const citySafe = escHtml(e.city);
    const countrySafe = escHtml(e.country || '');
    const cityEnc = encodeURIComponent(e.city);

    return `<div class="lb-row${isCurrentCity?' current-city':''}${needsAnalysis?' needs-analysis':''}"
         onclick="lbGoCity('${cityEnc}','${e.lat||''}','${e.lng||''}')">
      <span class="lbt-rank ${rankClass}">${rankIcon}</span>
      <span class="lbt-city">
        <span class="lb-city-name">${citySafe}${isCurrentCity?' <span style="font-size:9px;color:#c9a84c">●</span>':''}</span>
        <span class="lb-city-country">${countrySafe} ${e.region?'· '+regionLabel(e.region):''}</span>
      </span>
      <span class="lbt-bar">
        ${e.pct!==null
          ? `<div class="lb-bar-track"><div class="lb-bar-fill" style="width:${barW}%;background:${col}"></div></div>`
          : `<span style="font-size:9px;color:rgba(255,255,255,.50)">analiz bekleniyor</span>`}
      </span>
      <span class="lbt-pct" style="color:${col}">${lbDataset==='admin'?'—':(e.pct!==null?e.pct+'%':'—')}</span>
      <span class="lbt-not">${lbDataset==='admin'?'İl/State':(e.grade&&e.grade!=='—'?`<span style="color:${gradeColor(e.grade)};font-weight:700">${e.grade}</span>`:'—')}</span>
      <span class="lbt-count">${(e.count||0).toLocaleString()}</span>
      <span class="lbt-avg">${lbDataset==='admin'?(e.source || 'overpass'):(e.avg!==null?e.avg.toFixed(1)+'°':'—')}</span>
      <span class="lbt-date">${dateStr}</span>
      <span class="lbt-act">
        ${needsAnalysis
          ? `<button class="lb-act-btn" onclick="event.stopPropagation();${lbDataset==='admin'?'lbCountAdminArea':'lbAnalyseCity'}(decodeURIComponent('${cityEnc}'))">▶ Analiz</button>`
          : `<button class="lb-act-btn" onclick="event.stopPropagation();${lbDataset==='admin'?'lbCountAdminArea':'lbAnalyseCity'}(decodeURIComponent('${cityEnc}'))">↺</button>`}
        <button class="lb-act-btn danger" onclick="event.stopPropagation();lbRemove(decodeURIComponent('${cityEnc}'))"></button>
      </span>
    </div>`;
  }).join('');
}

function regionLabel(r) {
  return {turkey:'Türkiye',mideast:'Orta Doğu',asia:'Güney Asya',africa:'Afrika',europe:'Avrupa',other:'Diğer'}[r]||r;
}

// ── Navigate to city on map
function lbGoCity(cityEnc, lat, lng) {
  const city = decodeURIComponent(cityEnc);
  if (lat && lng) {
    map.setView([+lat, +lng], 13, {animate:true});
  }
  closeLeaderboard();
  document.getElementById('city-input').value = city;
  doSearch();
}

// ── Remove entry
function lbRemove(city) {
  lbDelete(city);
  renderLeaderboard();
}

// ── Add city via input
async function lbAddCity() {
  const input = document.getElementById('lb-city-input');
  const city = input.value.trim();
  if (!city) return;
  input.value = '';
  if (lbDataset === 'admin') await lbCountAdminArea(city);
  else await lbAnalyseCity(city);
}

// ── Core: analyse a city and store result
async function lbAnalyseCity(city) {
  const btn = document.getElementById('lb-add-btn');
  btn.disabled = true;

  // Show progress
  const pw = document.getElementById('lb-progress-wrap');
  const pb = document.getElementById('lb-progress-bar');
  const pl = document.getElementById('lb-progress-label');
  const t = uiCopy();
  pw.style.display = 'flex';
  pb.style.width = '5%';
  pl.textContent = currentLang === 'en' ? `Analyzing "${city}"...` : `"${city}" analiz ediliyor...`;

  try {
    pb.style.width = '15%'; pl.textContent = t.locatingCoords;
    const loc = await geocode(city);

    pb.style.width = '35%'; pl.textContent = t.loadingMosques;
    const r = 0.072; // ~8km radius
    const elements = await fetchBbox(loc.lat-r, loc.lng-r, loc.lat+r, loc.lng+r);

    pb.style.width = '75%'; pl.textContent = t.processingMosques(elements.length);
    await new Promise(res => setTimeout(res, 20));

    // Analyse into temp map
    const tempDB = new Map();
    for (const el of elements) {
      let lat0, lng0, polyCoords = null;
      if (el.type==='node') { lat0=el.lat; lng0=el.lon; }
      else if (el.type==='way'&&el.geometry) {
        const pts=el.geometry;
        lat0=pts.reduce((s,p)=>s+p.lat,0)/pts.length;
        lng0=pts.reduce((s,p)=>s+p.lon,0)/pts.length;
        polyCoords=pts.map(p=>[p.lat,p.lon]);
      } else continue;

      const qibla = qiblaAngle(lat0, lng0);
      let axis=null, diff=null;
      const dt = el.tags?.direction||el.tags?.['building:direction'];
      if (dt&&!isNaN(+dt)) { axis=+dt%180; diff=angDiff180(qibla%180,axis); }
      else if (polyCoords&&polyCoords.length>=4) {
        const res = buildingQiblaEdge(polyCoords, qibla);
        if (res) { axis=res.angle; diff=res.diff; }
      }
      tempDB.set(el.id, {
        diff, status: diff!==null?(diff<=tol?'correct':'wrong'):'unknown'
      });
    }

    pb.style.width = '90%'; pl.textContent = currentLang === 'en' ? 'Calculating score...' : 'Skor hesaplanıyor...';
    const st = computeStats(tempDB);

    // Detect country & region from nominatim display_name
    let country = '', region = 'other';
    try {
      const geoData = await nominatimFetchJson(`https://nominatim.openstreetmap.org/search?q=${encodeURIComponent(city)}&format=json&limit=1&addressdetails=1`, {'Accept-Language':'tr'});
      if (geoData[0]?.address) {
        country = geoData[0].address.country || '';
        region = detectRegion(city, country);
      }
    } catch {}

    const entry = {
      city, country, region,
      pct: st.pct, grade: st.grade,
      count: st.all, withData: st.withData,
      avg: st.avg, min: st.min, max: st.max, median: st.median, perfect: st.perfect,
      lat: loc.lat, lng: loc.lng,
      analysedAt: new Date().toISOString(),
      tol
    };

    lbUpsert(entry);
    pb.style.width = '100%'; pl.textContent = currentLang === 'en' ? `${city} added` : ` ${city} eklendi`;
    await new Promise(res => setTimeout(res, 600));
    pw.style.display = 'none';
    renderLeaderboard();
    toast(` ${t.addedToRanking(city, st.pct!==null ? (currentLang === 'en' ? st.pct + '% aligned' : st.pct + '% doğru') : t.dataInsufficient)}`, 4000);

  } catch(err) {
    pw.style.display = 'none';
    toast(' ' + err.message, 6000);
    console.error(err);
  }

  btn.disabled = false;
}

/* ═══ MOBILE SIDEBAR BOTTOM SHEET ═══ */
(function() {
  if (window.innerWidth > 768) return;

  const sidebar = document.querySelector('.sidebar');
  if (!sidebar) return;

  let startY = 0;
  let dragging = false;

  sidebar.addEventListener('touchstart', (e) => {
    if (!e.touches || !e.touches.length) return;
    startY = e.touches[0].clientY;
    dragging = true;
  }, { passive: true });

  sidebar.addEventListener('touchmove', (e) => {
    if (!dragging || !e.touches || !e.touches.length) return;
    const diff = e.touches[0].clientY - startY;
    if (diff < -20) {
      sidebar.classList.add('expanded');
    }
  }, { passive: true });

  sidebar.addEventListener('touchend', (e) => {
    if (!dragging) return;
    dragging = false;
    if (!e.changedTouches || !e.changedTouches.length) return;
    const diff = e.changedTouches[0].clientY - startY;
    if (diff > 40) {
      sidebar.classList.remove('expanded');
    }
  }, { passive: true });

  sidebar.addEventListener('click', () => {
    if (!sidebar.classList.contains('expanded')) {
      sidebar.classList.add('expanded');
    }
  });
})();

/* ═══ NUMBER COUNTER ANIMATION ═══ */
function animateCounterIO(element, target, duration = 800) {
  const start = 0;
  const startTime = performance.now();
  const isFloat = String(target).includes('.') && Number(target) % 1 !== 0;
  const suffix = element.dataset.suffix || '';

  function update(currentTime) {
    const elapsed = currentTime - startTime;
    const progress = Math.min(elapsed / duration, 1);
    const easeOut = 1 - Math.pow(1 - progress, 3);
    const current = start + (target - start) * easeOut;

    if (isFloat) {
      element.textContent = current.toFixed(1) + suffix;
    } else {
      element.textContent = Math.round(current).toLocaleString() + suffix;
    }

    if (progress < 1) {
      requestAnimationFrame(update);
    }
  }

  requestAnimationFrame(update);
}

function parseCounterTargetIO(el) {
  const raw = (el.dataset.target || el.textContent || '').trim();
  if (!raw) return null;
  const clean = raw
    .replace(/\s+/g, '')
    .replace(/\./g, '')
    .replace(',', '.')
    .replace(/[^0-9.-]/g, '');
  if (!clean) return null;
  const num = Number(clean);
  return Number.isFinite(num) ? num : null;
}

function bindAnimatedCountersIO(root = document) {
  if (typeof IntersectionObserver === 'undefined') return;

  const counterObserver = new IntersectionObserver((entries) => {
    entries.forEach(entry => {
      if (!entry.isIntersecting) return;
      const node = entry.target;
      if (node.dataset.counted === 'true') return;
      const target = parseCounterTargetIO(node);
      if (target === null) return;
      node.dataset.counted = 'true';
      animateCounterIO(node, target);
    });
  }, { threshold: 0.5 });

  root.querySelectorAll('.stat-card-value, .sc-score-center, .stat-num').forEach(el => {
    counterObserver.observe(el);
  });
}

function hideProjectContext(persist = true) {
  const el = document.getElementById('project-context');
  if (!el || el.classList.contains('is-hidden')) return;
  el.classList.add('is-hidden');
  if (persist) {
    try { localStorage.setItem(PROJECT_CONTEXT_DISMISSED_KEY, '1'); } catch (_) {}
  }
}

function initProjectContext() {
  const el = document.getElementById('project-context');
  if (!el) return;
  try {
    if (localStorage.getItem(PROJECT_CONTEXT_DISMISSED_KEY) === '1') {
      el.classList.add('is-hidden');
    }
  } catch (_) {}
  document.getElementById('project-context-close')?.addEventListener('click', () => hideProjectContext(true));
}

document.addEventListener('DOMContentLoaded', () => {
  bindAnimatedCountersIO(document);
  initProjectContext();

  const observerTargets = [
    document.querySelector('.stats-bar'),
    document.querySelector('.sidebar'),
    document.querySelector('.score-card')
  ].filter(Boolean);

  const mo = new MutationObserver(() => {
    bindAnimatedCountersIO(document);
  });

  observerTargets.forEach(target => {
    mo.observe(target, { childList: true, subtree: true });
  });
});

/* ═══ DETAIL PANEL CLOSE GUARANTEE ═══ */
document.addEventListener('click', (e) => {
  const dpPanel = document.querySelector('.dp-panel');
  const dpBackdrop = document.querySelector('.dp-backdrop');
  if (!dpPanel || !dpBackdrop) return;
  if (e.target === dpBackdrop) {
    closeDetailPanel();
    dpBackdrop.classList.remove('show');
  }
});

document.addEventListener('keydown', (e) => {
  if (e.key !== 'Escape') return;
  const dpPanel = document.querySelector('.dp-panel');
  const dpBackdrop = document.querySelector('.dp-backdrop');
  if (!dpPanel || !dpBackdrop) return;
  const openByClass = dpPanel.classList.contains('open');
  const openByStyle = dpPanel.style.display && dpPanel.style.display !== 'none';
  if (openByClass || openByStyle) {
    closeDetailPanel();
    dpBackdrop.classList.remove('show');
  }
});

/* ═══ TOLERANCE PILL PLACEMENT (desktop: sidebar, mobile: main) ═══ */
function syncTolerancePillPlacement() {
  const pill = document.querySelector('.tolerance-pill');
  if (!pill) return;
  const isDesktop = window.matchMedia('(min-width: 769px)').matches;
  const sidebar = document.querySelector('.sidebar');
  const main = document.querySelector('.main');
  const sidebarAnchor = document.querySelector('.sidebar .sb-head');
  const mainAnchor = document.querySelector('.mode-pills');
  if (isDesktop && sidebar && sidebarAnchor && pill.parentElement !== sidebar) {
    sidebar.insertBefore(pill, sidebarAnchor.nextSibling);
    return;
  }
  if (!isDesktop && main && mainAnchor && pill.parentElement !== main) {
    main.insertBefore(pill, mainAnchor.nextSibling);
  }
}

document.addEventListener('DOMContentLoaded', syncTolerancePillPlacement);
window.addEventListener('resize', syncTolerancePillPlacement);
