// 3B tur: yürüme, tıkla-git, duraklar, plan çekmecesi, açılış çizimi.
// Geometri kendi paket biçimimizde gelir (nicemlenmiş, gzip); açma ve şifre çözme işçide yapılır.
// Şifreli sürümde anahtar yalnızca bağlantının # işaretinden sonraki kısmında durur; sunucuya gitmez.
import * as THREE from 'three';
import { MeshBVH } from 'three-mesh-bvh';
import { EffectComposer } from 'three/addons/postprocessing/EffectComposer.js';
import { RenderPass } from 'three/addons/postprocessing/RenderPass.js';
import { OutputPass } from 'three/addons/postprocessing/OutputPass.js';
import { FullScreenQuad } from 'three/addons/postprocessing/Pass.js';
import { N8AOPass } from 'n8ao';

const $ = (id) => document.getElementById(id);
const CFG = JSON.parse($('cfg').textContent);
const SURUM = '10432e2e09';   // paylaşım betiği doldurur: önbellekteki eski dosya yeni sürümle karışmasın
const KES = (() => { try { return JSON.parse(sessionStorage.getItem('kesinti')) || { n: 0 }; } catch { return { n: 0 }; } })();   // ekran kartı çizimi kestiyse: kaç kez, nerede
const LITE = matchMedia('(pointer: coarse)').matches || (navigator.deviceMemory || 8) <= 4 || KES.n > 0;
const EYE = 1.62, RADIUS = 0.26, WALK = 2.6, RUN = 6, GRAVITY = -22, FOV = 66;
const toThree = (X, Y, Z) => new THREE.Vector3(X, Z, -Y);
class LockedError extends Error {}

// ---------- işçi: indir, çöz, aç, geometriyi kur ----------
function workerMain() {
  let keys = null;
  const enc = new TextEncoder();
  async function setKey(raw) {
    const base = await crypto.subtle.importKey('raw', raw, { name: 'HMAC', hash: 'SHA-256' }, false, ['sign']);
    const sub = (l) => crypto.subtle.sign('HMAC', base, enc.encode(l));
    keys = { enc: await crypto.subtle.importKey('raw', await sub('enc'), { name: 'AES-CTR' }, false, ['decrypt']),
      mac: await crypto.subtle.importKey('raw', await sub('mac'), { name: 'HMAC', hash: 'SHA-256' }, false, ['verify']) };
  }
  async function read(url, tell) {
    const res = await fetch(url);
    if (!res.ok) throw new Error('Dosya okunamadı (' + res.status + ')');
    const parts = []; let got = 0; const rd = res.body.getReader();
    for (;;) { const { done, value } = await rd.read(); if (done) break; parts.push(value); got += value.length; tell(got); }
    let u = new Uint8Array(got), o = 0;
    for (const p of parts) { u.set(p, o); o += p.length; }
    if (keys) {
      if (u.length < 48 || u[0] !== 84 || u[1] !== 85 || u[2] !== 82 || u[3] !== 49) throw new Error('Dosya biçimi tanınmadı.');
      const cut = u.length - 32;
      if (!await crypto.subtle.verify('HMAC', keys.mac, u.subarray(cut), u.subarray(0, cut))) throw new Error('KILIT');
      const counter = new Uint8Array(16); counter.set(u.subarray(4, 16));
      u = new Uint8Array(await crypto.subtle.decrypt({ name: 'AES-CTR', counter, length: 32 }, keys.enc, u.subarray(16, cut)));
    }
    if (u[0] === 31 && u[1] === 139) u = new Uint8Array(await new Response(new Blob([u]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer());
    return u;
  }
  function planes16(b, o, n) { const r = new Uint16Array(n); let a = 0; for (let i = 0; i < n; i++) { a = (a + b[o + i] + (b[o + n + i] << 8)) & 65535; r[i] = a; } return r; }
  function index(b, o, n) {
    const r = new Uint32Array(n); let a = 0;
    for (let i = 0; i < n; i++) { const z = b[o + i] | (b[o + n + i] << 8) | (b[o + 2 * n + i] << 16); a += (z >>> 1) ^ -(z & 1); r[i] = a; }
    return r;
  }
  function geo(b, base, r) {          // Revit (X,Y,Z) -> (X,Z,-Y)
    const n = r.v; let o = base + r.o; const pos = new Float32Array(n * 3), nor = new Int8Array(n * 4);
    const X = planes16(b, o, n), Y = planes16(b, o + 2 * n, n), Z = planes16(b, o + 4 * n, n), s = r.s, lo = r.lo; o += 6 * n;
    const c = [0, 0, 0];
    for (let i = 0; i < n; i++) {
      pos[i * 3] = lo[0] + X[i] / 65535 * s[0]; pos[i * 3 + 1] = lo[2] + Z[i] / 65535 * s[2]; pos[i * 3 + 2] = -(lo[1] + Y[i] / 65535 * s[1]);
      for (let k = 0; k < 3; k++) c[k] = (c[k] + b[o + k * n + i]) & 255;
      nor[i * 4] = c[0]; nor[i * 4 + 1] = c[2]; nor[i * 4 + 2] = Math.min(127, -((c[1] << 24) >> 24));
    }
    o += 3 * n; let uv = null;
    if (r.ul) {
      uv = new Float32Array(n * 2); const U = planes16(b, o, n), V = planes16(b, o + 2 * n, n); o += 4 * n;
      for (let i = 0; i < n; i++) { uv[i * 2] = r.ul[0] + U[i] / 65535 * r.us[0]; uv[i * 2 + 1] = r.ul[1] + V[i] / 65535 * r.us[1]; }
    }
    let idx = index(b, o, r.i); if (n < 65536) idx = new Uint16Array(idx);
    return { m: r.m, b: r.b, k: r.k, pos, nor, uv, idx };
  }
  const head = (u) => { const n = new DataView(u.buffer, u.byteOffset).getUint32(0, true); return [JSON.parse(new TextDecoder().decode(u.subarray(4, 4 + n))), 4 + n]; };
  const jobs = {
    json: (u) => [JSON.parse(new TextDecoder().decode(u)), []],
    raw: (u) => [u, [u.buffer]],
    pack(u) { const [h, o] = head(u); return [{ h, o, u }, [u.buffer]]; },
    static(u) { const [h, o] = head(u), g = h.g.map((r) => geo(u, o, r)); return [g, g.flatMap((x) => [x.pos.buffer, x.nor.buffer, x.idx.buffer, ...(x.uv ? [x.uv.buffer] : [])])]; },
    family(u) {
      const [h, o] = head(u), tr = [];
      const f = h.g.map((r) => {
        const mats = new Float32Array(r.x.length * 16);     // sütun sıralı; eksen değişimi C·T·C⁻¹
        r.x.forEach((t, i) => mats.set([t[0], t[8], -t[4], 0, t[2], t[10], -t[6], 0, -t[1], -t[9], t[5], 0, t[3], t[11], -t[7], 1], i * 16));
        tr.push(mats.buffer);
        const L = r.L.map((l) => l.map((q) => { const g = geo(u, o, q); tr.push(g.pos.buffer, g.nor.buffer, g.idx.buffer); if (g.uv) tr.push(g.uv.buffer); return g; }));
        return { mats, bc: [r.bc[0], r.bc[2], -r.bc[1]], br: r.br, L, steel: r.c, tas: r.k, ufak: r.u, h: r.h };
      });
      return [f, tr];
    },
    collider(u) {
      const d = new DataView(u.buffer, u.byteOffset), n = d.getUint32(0, true), m = d.getUint32(4, true), lo = [8, 12, 16].map((q) => d.getInt32(q, true));
      const c = []; for (let k = 0; k < 3; k++) { const o = 32 + k * 4 * n, l = planes16(u, o, n), h = planes16(u, o + 2 * n, n); c.push([l, h]); }
      const pos = new Float32Array(n * 3), at = (k, i) => (c[k][0][i] + c[k][1][i] * 65536 + lo[k]) * 0.004;
      for (let i = 0; i < n; i++) { pos[i * 3] = at(0, i); pos[i * 3 + 1] = at(2, i); pos[i * 3 + 2] = -at(1, i); }
      const idx = index(u, 32 + 12 * n, m), zem = d.getUint32(28, true); let ts = 0; while (ts < m && idx[ts] < zem) ts += 3; return [{ pos, idx, ts, cam: d.getUint32(20, true) }, [pos.buffer, idx.buffer]];
    },
    light(u) {
      const [h, o] = head(u), [nx, ny, nz] = h.n, N = nx * ny * nz, A = new Uint8Array(N * 4), B = new Uint8Array(N * 4);
      for (let t = 0; t < 2; t++) for (let c = 0; c < 4; c++) {
        const D = t ? B : A, s = o + (t * 4 + c) * N;
        for (let i = 0, a = 0; i < N; i++) { a = i % nx ? (a + u[s + i]) & 255 : u[s + i]; D[i * 4 + c] = a; }
      }
      return [{ h, A, B }, [A.buffer, B.buffer]];
    },
  };
  // ---- rota: yürünebilir hücreler üzerinde A*, sonra ipi germe
  let R = null;
  jobs.rota = (u) => {
    const [h, o] = head(u), { nx, ny, n } = h, C = nx * ny, st = new Uint32Array(C + 1), col = new Uint32Array(n), z = new Float32Array(n), nb = new Int32Array(n * 4).fill(-1), fl = u.slice(o + C + 2 * n, o + C + 3 * n), comp = u.slice(o + C + 3 * n, o + C + 4 * n);
    for (let c = 0; c < C; c++) { st[c + 1] = st[c] + u[o + c]; for (let i = st[c]; i < st[c + 1]; i++) col[i] = c; }
    for (let i = 0, a = 0; i < n; i++) { a = (a + u[o + C + i] + (u[o + C + n + i] << 8)) & 65535; z[i] = ((a << 16) >> 16) / 100; }
    for (let i = 0; i < n; i++) for (let w = 0; w < 2; w++) if (fl[i] & (1 << w)) {
      const c = col[i] + (w ? 1 : ny); let b = -1, bd = 0.7; for (let k = st[c]; k < st[c + 1]; k++) { const d = Math.abs(z[k] - z[i]); if (d < bd) { bd = d; b = k; } }
      if (b >= 0) { nb[i * 4 + w] = b; nb[b * 4 + 2 + w] = i; }
    }
    const kapi = new Map(); for (const [a, b, ...v] of h.kapi) { if (!kapi.has(a)) kapi.set(a, []); if (!kapi.has(b)) kapi.set(b, []); kapi.get(a).push([b, v]); kapi.get(b).push([a, v]); }
    R = { ...h, st, col, z, nb, fl, comp, kapi, G: new Float32Array(n), from: new Int32Array(n), tag: new Uint32Array(n), t: 0, hf: new Float32Array(1 << 21), hi: new Int32Array(1 << 21) }; return [1, []];
  };
  const X = (i) => R.lo[0] + ((R.col[i] / R.ny | 0) + 0.5) * R.g, Y = (i) => R.lo[1] + (R.col[i] % R.ny + 0.5) * R.g;
  function yakin(p, dz, rad) {
    const i0 = Math.floor((p[0] - R.lo[0]) / R.g), j0 = Math.floor((p[1] - R.lo[1]) / R.g); let b = -1, bd = 1e9;
    for (let i = Math.max(0, i0 - rad); i <= Math.min(R.nx - 1, i0 + rad); i++) for (let j = Math.max(0, j0 - rad); j <= Math.min(R.ny - 1, j0 + rad); j++) for (let c = i * R.ny + j, k = R.st[c]; k < R.st[c + 1]; k++) {
      const h = Math.abs(R.z[k] - p[2]); if (h > dz) continue; const d = Math.hypot(X(k) - p[0], Y(k) - p[1]) + h * 2; if (d < bd) { bd = d; b = k; }
    }
    return b;
  }
  function ara(a, b) {
    const { nb, fl, z, col, ny, G, from, tag, hf, hi, kapi } = R, t = ++R.t, bi = col[b] / ny | 0, bj = col[b] % ny; let n = 0;
    const push = (f, i) => { let k = n++; while (k) { const q = (k - 1) >> 1; if (hf[q] <= f) break; hf[k] = hf[q]; hi[k] = hi[q]; k = q; } hf[k] = f; hi[k] = i; };
    const pop = () => { const r = hi[0], f = hf[--n], i = hi[n]; let k = 0; for (;;) { let c = 2 * k + 1; if (c >= n) break; if (c + 1 < n && hf[c + 1] < hf[c]) c++; if (hf[c] >= f) break; hf[k] = hf[c]; hi[k] = hi[c]; k = c; } hf[k] = f; hi[k] = i; return r; };
    const H = (i) => { const x = Math.abs((col[i] / ny | 0) - bi), y = Math.abs(col[i] % ny - bj); return Math.max(x, y) + 0.4142 * Math.min(x, y); }, done = R.done ||= new Uint32Array(R.n);
    const go = (i, j, w) => { let c = w * (fl[j] & 8 ? 1.7 : fl[j] & 16 ? 1.2 : 1) + (fl[j] & 4 ? 6 : 0); const dz = Math.abs(z[j] - z[i]); if (dz > 0.42) c += 14; const g = G[i] + c; if (tag[j] !== t || g < G[j] - 1e-4) { tag[j] = t; G[j] = g; from[j] = i; if (n < hf.length - 1) push(g + H(j), j); } };
    tag[a] = t; G[a] = 0; from[a] = -1; push(H(a), a);
    while (n) {
      const i = pop(); if (done[i] === t) continue; done[i] = t; if (i === b) break;
      const e = nb[i * 4], u = nb[i * 4 + 1], w = nb[i * 4 + 2], d = nb[i * 4 + 3];
      for (const j of [e, u, w, d]) if (j >= 0) go(i, j, 1);
      for (const [p, q, s, r] of [[e, u, 1, 0], [u, w, 2, 1], [w, d, 3, 2], [d, e, 0, 3]]) if (p >= 0 && q >= 0) { const k = nb[p * 4 + s]; if (k >= 0 && k === nb[q * 4 + r]) go(i, k, 1.4142); }
      const kp = kapi.get(i); if (kp) for (const [j] of kp) go(i, j, H(i) && 4);
    }
    if (done[b] !== t) return null; const L = []; for (let i = b; i >= 0; i = from[i]) L.push(i); return L.reverse();
  }
  function hat(a, b, cik) {              // iki hücre arasında düz geçiş var mı; cik verilirse ara noktaları yazar
    const { nb, z, col, ny, fl } = R; let i = col[a] / ny | 0, j = col[a] % ny; const i1 = col[b] / ny | 0, j1 = col[b] % ny, dx = i1 - i, dy = j1 - j, sx = Math.sign(dx), sy = Math.sign(dy), ax = Math.abs(dx), ay = Math.abs(dy), x0 = X(a), y0 = Y(a), x1 = X(b), y1 = Y(b), top = ax + ay, i0 = i, j0 = j; let k = a, es = 0;
    for (let m = 0, p = 0, q = 0; m < top; m++) {
      const gx = q >= ay || (p < ax && (p + 0.5) * ay < (q + 0.5) * ax), v = nb[k * 4 + (gx ? (sx > 0 ? 0 : 2) : (sy > 0 ? 1 : 3))]; if (v < 0 || Math.abs(z[v] - z[k]) > 0.42) return false; if (fl[v] & 4 && !(fl[b] & 4)) return false;
      gx ? p++ : q++; k = v; if (cik) { const f = ((i0 + sx * p - i0) * dx + (j0 + sy * q - j0) * dy) / (dx * dx + dy * dy); cik.push([x0 + (x1 - x0) * f, y0 + (y1 - y0) * f, z[k]]); }
    }
    return k === b;
  }
  function yol(p, q) {
    if (!R) return null; const a = yakin(p, 1.2, 8), b = yakin(q, 0.6, 8); if (b < 0) return { yok: 1 }; const son = Math.hypot(X(b) - q[0], Y(b) - q[1]) < 0.35 ? q : [X(b), Y(b), R.z[b]];
    if (a < 0 || R.comp[a] !== R.comp[b]) return { isin: son }; const L = ara(a, b); if (!L) return { isin: son };
    const out = [[p[0], p[1], R.z[a]]]; let bas = 0;
    const parca = (i, e) => { while (i < e) { let k = i + 1, w = 1; while (k + w <= e && hat(L[i], L[k + w])) { k += w; w *= 2; } for (; w >= 1; w >>= 1) while (k + w <= e && hat(L[i], L[k + w])) k += w; const c = []; if (hat(L[i], L[k], c)) out.push(...c); else out.push([X(L[k]), Y(L[k]), R.z[L[k]]]); i = k; } };
    for (let i = 1; i < L.length; i++) { const kp = R.kapi.get(L[i - 1])?.find((x) => x[0] === L[i]); if (kp && Math.hypot(X(L[i]) - X(L[i - 1]), Y(L[i]) - Y(L[i - 1])) > R.g * 1.5) { parca(bas, i - 1); out.push([kp[1][0], kp[1][1], (R.z[L[i]] + R.z[L[i - 1]]) / 2], [X(L[i]), Y(L[i]), R.z[L[i]]]); bas = i; } }
    parca(bas, L.length - 1); out[out.length - 1] = [son[0], son[1], R.z[b]];
    for (let t = 0; t < 3; t++) for (let i = 1; i < out.length - 1; i++) for (let k = 0; k < 3; k++) out[i][k] = out[i][k] * 0.5 + (out[i - 1][k] + out[i + 1][k]) * 0.25;
    return { yol: new Float32Array(out.flat()) };
  }
  onmessage = async ({ data }) => {
    const { id, key, url, kind } = data;
    try {
      if (kind === 'yol') { postMessage({ id, out: yol(data.a, data.b) }); return; }
      if (key) { await setKey(key); postMessage({ id, out: 1 }); return; }
      const u = await read(url, (got) => postMessage({ id, got }));
      const [out, tr] = jobs[kind](u); postMessage({ id, out }, tr);
    } catch (e) { postMessage({ id, err: e.message }); }
  };
}
const workers = [], waiting = new Map(); let seq = 0, turn = 0;
{ const url = URL.createObjectURL(new Blob([`(${workerMain})()`], { type: 'text/javascript' }));
  for (let i = 0; i < (LITE ? 1 : 3); i++) { const w = new Worker(url); w.onmessage = ({ data: d }) => { const p = waiting.get(d.id); if (d.got) { p.tell?.(d.got); return; } waiting.delete(d.id); d.err ? p.no(d.err === 'KILIT' ? new LockedError('Bu anahtar bu turu açmıyor.') : new Error(d.err)) : p.ok(d.out); }; workers.push(w); } }
const ask = (w, msg, tell) => new Promise((ok, no) => { const id = ++seq; waiting.set(id, { ok, no, tell }); w.postMessage({ id, ...msg }); });
const assetUrl = (name) => new URL('assets/' + name + CFG.ext + (SURUM && '?v=' + SURUM), location.href.split('#')[0]).href;
const load = (name, kind, tell) => ask(workers[turn++ % workers.length], { url: assetUrl(name), kind }, tell);

function keyFromText(text) {
  const m = /(?:^|[#&?\s])k=([A-Za-z0-9_-]{43})(?![A-Za-z0-9_-])/.exec(text) || /^\s*#?([A-Za-z0-9_-]{43})\s*$/.exec(text);
  return m ? m[1] : /(?:^\s*|#)([a-km-zA-HJ-NP-Z2-9]{8})(?=$|[&\s])/.exec(text)?.[1] ?? null;      // kısa bağlantı: #8 karakter
}
const anahtarEk = (k) => (k.length === 43 ? 'k=' : '') + k;
// üye girişi: dosyaların anahtarı sayfada, bağlantı anahtarı + üye adı + şifreyle sarılı durur; üçü birlikte tutmadan çözülmez. Sekme kapanınca yeniden sorulur
const prf = async (k, ...p) => { const e = new TextEncoder(), l = p.map((x) => (typeof x === 'string' ? e.encode(x) : x)), u = new Uint8Array(l.reduce((a, x) => a + x.length, 0)); let o = 0; for (const x of l) { u.set(x, o); o += x.length; } return new Uint8Array(await crypto.subtle.sign('HMAC', await crypto.subtle.importKey('raw', k, { name: 'HMAC', hash: 'SHA-256' }, false, ['sign']), u)); };
async function kodAc(kod) {                         // kısa kod yavaş türetilir, deneyerek bulunamaz
  const e = new TextEncoder(), taban = await crypto.subtle.importKey('raw', e.encode(kod), 'PBKDF2', false, ['deriveBits']); return new Uint8Array(await crypto.subtle.deriveBits({ name: 'PBKDF2', hash: 'SHA-256', iterations: CFG.ui, salt: e.encode(CFG.ut + '|kod') }, taban, 256));
}
async function uyeAc(bag, ad, sifre) {
  const e = new TextEncoder(), taban = await crypto.subtle.importKey('raw', e.encode(sifre.normalize('NFC')), 'PBKDF2', false, ['deriveBits']);
  const t = new Uint8Array(await crypto.subtle.deriveBits({ name: 'PBKDF2', hash: 'SHA-256', iterations: CFG.ui, salt: e.encode(`${CFG.ut}|${ad.trim().normalize('NFC').replace(/İ/g, 'I').toUpperCase()}`) }, taban, 256)), k = await prf(bag, 'uye|', t);
  for (const u of CFG.uye) { const n = b64ac(u.n), c = b64ac(u.c); if (b64(await prf(k, 'mac|', n, c)) === u.m) { const s = await prf(k, 'sar|', n); return c.map((x, i) => x ^ s[i]); } } return null;
}
async function uyeGiris(bag) {
  try { const v = b64ac(sessionStorage.getItem('tur-oturum') || ''); if (v.length === 32 && b64((await prf(v, 'dogru')).slice(0, 9)) === CFG.ud) return v; } catch { /* yeniden sorulur */ }
  $('loadLine').hidden = true; $('giris').hidden = false; $('uyeAd').focus();
  const v = await new Promise((ok) => { $('giris').onsubmit = async (e) => {
    e.preventDefault(); if ($('uyeGir').disabled) return; $('uyeGir').disabled = true; $('uyeMsg').textContent = 'Denetleniyor'; let r = null, ileti = 'Üye adı ya da şifre yanlış.';
    try { r = await uyeAc(bag, $('uyeAd').value, $('uyeSifre').value); } catch (x) { console.error(x); ileti = 'Giriş denetlenemedi, tekrar deneyin.'; } $('uyeGir').disabled = false; if (r) { ok(r); return; } $('uyeMsg').textContent = ileti; $('uyeSifre').select();
  }; });
  try { sessionStorage.setItem('tur-oturum', b64(v)); } catch { /* yenilenince yeniden sorulur */ } $('uyeSifre').value = ''; $('uyeMsg').textContent = ''; $('giris').hidden = true; $('loadLine').hidden = false; return v;
}
async function unlock() {
  if (!CFG.enc) return;
  const k = keyFromText(location.hash);
  if (!k) throw new LockedError(location.hash.length > 1 ? 'Bağlantıdaki anahtar eksik ya da bozuk.' : '');
  if (!globalThis.crypto?.subtle) throw new Error('Bu sayfa güvenli (https) bağlantı ister.');
  let raw = k.length === 43 ? b64ac(k) : await kodAc(k); if (CFG.uye) raw = S.veri = await uyeGiris(raw);
  await Promise.all(workers.map((w) => ask(w, { key: raw })));
}

// ---------- sahne ----------
THREE.ShaderChunk.tonemapping_pars_fragment = THREE.ShaderChunk.tonemapping_pars_fragment.replace('color -= offset;', 'color -= offset * 0.4;');   // koyu renkler Revit'teki gibi kalsın
const canvas = $('view');
const renderer = new THREE.WebGLRenderer({ canvas, antialias: false, powerPreference: 'high-performance' });
renderer.toneMapping = THREE.NeutralToneMapping; renderer.toneMappingExposure = 0.85;
renderer.shadowMap.enabled = true; renderer.shadowMap.type = THREE.PCFSoftShadowMap; renderer.shadowMap.autoUpdate = false;
const scene = new THREE.Scene(), camera = new THREE.PerspectiveCamera(FOV, 1, 0.07, 1400);
camera.rotation.order = 'YXZ';
const SUN = new THREE.Vector3(-0.55, 0.67, 0.5).normalize();
const sun = new THREE.DirectionalLight(0xffedd2, 7);
sun.castShadow = true;
sun.shadow.mapSize.set(LITE ? 2048 : 4096, LITE ? 2048 : 4096); sun.shadow.bias = -0.0004; sun.shadow.normalBias = 0.05;
scene.add(sun, sun.target);
const GUN = { k: 1, c: { value: new THREE.Vector3(1, 1, 1) } };
function aimSun() {                                // gölge kutusunu her yönde binaya tam oturt; alçalınca ışık azalır ve ısınır
  const t = new THREE.Vector3(9, 0, 14), m = new THREE.Matrix4().lookAt(SUN, new THREE.Vector3(), new THREE.Vector3(0, 1, 0)).invert(), b = new THREE.Box3(), v = new THREE.Vector3(), c = sun.shadow.camera;
  for (const x of [-16, 34]) for (const y of [-5, 13]) for (const z of [-12, 41]) b.expandByPoint(v.set(x, y, z).sub(t).applyMatrix4(m));
  sun.target.position.copy(t); sun.position.copy(t).addScaledVector(SUN, b.max.z + 20); Object.assign(c, { left: b.min.x, right: b.max.x, bottom: b.min.y, top: b.max.y, near: 5, far: b.max.z - b.min.z + 40 }); c.updateProjectionMatrix();
  const y = SUN.y, s = Math.min(1, Math.max(0, y / 0.55)), w = s * s * (3 - 2 * s); sun.color.setRGB(1, 0.46 + 0.41 * w, 0.16 + 0.5 * w); GUN.k = 0.25 + 0.75 * Math.min(1, y / 0.4); const e = 0.45 + 0.55 * Math.min(1, y / 0.6); GUN.c.value.set(e * (1.12 - 0.12 * w), e, e * (0.9 + 0.1 * w));
}
aimSun();
const SKY = `vec3 sky(vec3 d, vec3 s){ float h=max(d.y,0.); float a=1.-smoothstep(.05,.5,s.y), g=.5+.5*dot(normalize(d.xz+1e-4),normalize(s.xz+1e-4)); vec3 c=mix(mix(vec3(.80,.88,.95),vec3(1.,.66,.40)*(.55+.45*g),a),mix(vec3(.16,.40,.80),vec3(.15,.27,.52),a),pow(h,.5)); c+=vec3(1.,.85,.6)*(pow(max(dot(d,s),0.),900.)*8.+pow(max(dot(d,s),0.),12.)*.12); return mix(c,vec3(.47,.46,.42),smoothstep(0.,-.06,d.y)); }`;
const skyMat = new THREE.ShaderMaterial({ side: THREE.BackSide, depthWrite: false, uniforms: { s: { value: SUN } }, vertexShader: 'varying vec3 d; void main(){ d=position; vec4 p=projectionMatrix*mat4(mat3(viewMatrix))*vec4(position,1.); gl_Position=p.xyww; }', fragmentShader: `varying vec3 d; uniform vec3 s; ${SKY} void main(){ gl_FragColor=vec4(sky(normalize(d),s)*1.15,1.); }` });
const dome = new THREE.Mesh(new THREE.SphereGeometry(1, 48, 24), skyMat); dome.frustumCulled = false; dome.renderOrder = -1; scene.add(dome);
let envRT = null;
function makeEnv() { const pm = new THREE.PMREMGenerator(renderer), s = new THREE.Scene(); const m = skyMat.clone(); m.vertexShader = 'varying vec3 d; void main(){ d=position; gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.); }'; m.uniforms.s.value = SUN; s.add(new THREE.Mesh(new THREE.SphereGeometry(10, 32, 16), m)); const o = envRT; envRT = pm.fromScene(s, 0.02); scene.environment = envRT.texture; o?.dispose(); m.dispose(); pm.dispose(); }
makeEnv();

const composer = new EffectComposer(renderer, new THREE.WebGLRenderTarget(4, 4, { type: THREE.HalfFloatType, stencilBuffer: true }));
const ao = new N8AOPass(scene, camera, 4, 4);
Object.assign(ao.configuration, { aoRadius: 0.9, distanceFalloff: 0.6, intensity: 1.7, gammaCorrection: false, halfRes: true, color: new THREE.Color(0x0a0806) }); ao.setQualityMode('Medium');
const duz = new RenderPass(scene, camera); duz.enabled = false;      // gölgelendirme kapatılırsa sahneyi bu çizer (yoksa ekran kararır)
composer.addPass(duz); composer.addPass(ao); composer.addPass(new OutputPass());
const ORAN = Math.min(devicePixelRatio, KES.n > 1 ? 0.85 : KES.n ? 1.25 : 1.5); let ratio = ORAN;
// netlik: gezerken kenarlar MSAA ile yumuşar; durunca aynı kare yarım pikselden küçük kaydırmalarla üst üste toplanır, ekranın tam çözünürlüğüne çıkar, sonra çizim seyrekleşir
const NET = { ac: !KES.n, n: 0, bos: 0, el: 0, iz: 0, iyi: 0, dene: 0, hi: 1, cam: new THREE.Matrix4(), prj: new THREE.Matrix4(), a: null, b: null, KARE: 48 };
const netRT = () => new THREE.WebGLRenderTarget(4, 4, { type: THREE.HalfFloatType, minFilter: THREE.LinearFilter, magFilter: THREE.LinearFilter, depthBuffer: false });
const netMal = (u, f) => new FullScreenQuad(new THREE.ShaderMaterial({ depthTest: false, depthWrite: false, toneMapped: false, uniforms: Object.fromEntries(Object.entries(u).map(([k, v]) => [k, { value: v }])), vertexShader: 'varying vec2 u; void main(){ u=uv; gl_Position=vec4(position.xy,0.,1.); }', fragmentShader: 'varying vec2 u; ' + f }));
if (NET.ac) {
  NET.a = netRT(); NET.b = netRT();
  NET.topla = netMal({ tY: null, tO: null, az: new THREE.Vector2(), cok: new THREE.Vector2(), kay: new THREE.Vector2(), tut: 0 }, `uniform sampler2D tY,tO; uniform vec2 az,cok,kay; uniform float tut;
void main(){ vec2 s=u*az-.5-kay; ivec2 i=clamp(ivec2(floor(s+.5)),ivec2(0),ivec2(az)-1); vec2 d=(s-vec2(i))*cok/az; float w=max(exp(-2.2*dot(d,d)),.001); gl_FragColor=(tut>0.?texture2D(tO,u)*tut:vec4(0.))+vec4(texelFetch(tY,i,0).rgb*w,w); }`);
  NET.son = netMal({ tY: null, tB: null, az: new THREE.Vector2(), cok: new THREE.Vector2(), kay: new THREE.Vector2(), k: 0, kes: 0.35, kon: 0.3 }, `uniform sampler2D tY,tB; uniform vec2 az,cok,kay; uniform float k,kes,kon;
vec3 al(vec2 p){ vec3 y=texture2D(tY,p-kay/az).rgb; if(k<=0.) return y; vec4 a=texture2D(tB,p); return mix(y,a.rgb/max(a.a,.0001),k); }
void main(){ vec2 e=1./cok; vec3 c=al(u),p=al(u+vec2(e.x,0.)),q=al(u-vec2(e.x,0.)),r=al(u+vec2(0.,e.y)),s=al(u-vec2(0.,e.y)); vec3 lo=min(c,min(min(p,q),min(r,s))),hi=max(c,max(max(p,q),max(r,s)));
 c=clamp(c+(c*4.-p-q-r-s)*kes*.5,lo-.02,hi+.02); c=clamp(c,0.,1.); c=mix(c,c*c*(3.-2.*c),kon); gl_FragColor=vec4(c,1.); }`);
  for (const o of ['pointerdown', 'pointerup', 'click', 'wheel', 'keydown', 'keyup']) addEventListener(o, () => { NET.el = performance.now() + 400; }, { capture: true, passive: true });
}
const halton = (i, b) => { let f = 1, r = 0; while (i > 0) { f /= b; r += f * (i % b); i = Math.floor(i / b); } return r; };
function netIz() {                                  // kamera dışında değişen her şeyin izi: açılan kat, seçim, ölçü çizgisi, imleç, beliren yazı
  let h = renderer.info.memory.geometries * 7 + renderer.info.memory.textures * 13 + ao.configuration.intensity + (ao.enabled ? 3 : 0);
  if (NET.say !== scene.children.length) { NET.say = scene.children.length; NET.l = scene.children.filter((c) => !c.isLight && c.userData.m === undefined); }
  for (const c of NET.l) { const m = c.matrixWorld.elements; h = (h * 1.0001 + (c.visible ? 1 + c.children.length * 3 + m[12] * 5 + m[13] * 11 + m[14] * 17 : 0)) % 1e7; }
  for (const x of gAd.m.values()) h += x.a || 0; const p = vol.kP.value; return h + p.x + p.y * 2 + p.z * 3 + p.w * 5;
}
const netAyni = (a, b) => { for (let i = 0; i < 16; i++) if (Math.abs(a.elements[i] - b.elements[i]) > 2e-6) return false; return true; };
function ciz(kirli) {
  const bt = ao.beautyRenderTarget, ms = LITE ? 2 : 4; if (bt && bt.samples !== ms) { bt.samples = ms; bt.dispose(); }
  if (!NET.ac || jiro.on) { composer.render(); return; }
  const iz = netIz(), dur = !kirli && iz === NET.iz && performance.now() > NET.el && netAyni(camera.matrixWorld, NET.cam) && netAyni(camera.projectionMatrix, NET.prj); NET.iz = iz; NET.cam.copy(camera.matrixWorld); NET.prj.copy(camera.projectionMatrix);
  if (!dur) { NET.n = 0; NET.bos = 0; } else if (NET.n >= NET.KARE && ++NET.bos % 8) return;
  const Y = composer.readBuffer, w = Y.width, h = Y.height, P = camera.projectionMatrix.elements, e8 = P[8], e9 = P[9], jx = dur ? halton(NET.n + 1, 2) - 0.5 : 0, jy = dur ? halton(NET.n + 1, 3) - 0.5 : 0;
  if (dur) { P[8] += 2 * jx / w; P[9] += 2 * jy / h; camera.projectionMatrixInverse.copy(camera.projectionMatrix).invert(); }
  composer.renderToScreen = false; composer.render(); composer.renderToScreen = true;
  if (dur) { P[8] = e8; P[9] = e9; camera.projectionMatrixInverse.copy(camera.projectionMatrix).invert(); }
  const tY = composer.readBuffer.texture, t = NET.topla.material.uniforms, o = NET.son.material.uniforms; o.k.value = 0;
  if (dur) {
    t.tY.value = tY; t.tO.value = NET.a.texture; t.az.value.set(w, h); t.cok.value.set(NET.a.width, NET.a.height); t.kay.value.set(jx, jy); t.tut.value = NET.n ? (NET.n >= NET.KARE ? 1 - 1 / NET.KARE : 1) : 0;
    renderer.setRenderTarget(NET.b); NET.topla.render(renderer); [NET.a, NET.b] = [NET.b, NET.a]; NET.n = Math.min(NET.KARE, NET.n + 1); o.k.value = Math.min(1, Math.max(0, (NET.n - 2) / 8));
  }
  o.tY.value = tY; o.tB.value = NET.a.texture; o.az.value.set(w, h); o.cok.value.set(NET.a.width, NET.a.height); o.kay.value.set(jx, jy); renderer.setRenderTarget(null); NET.son.render(renderer);
}
canvas.addEventListener('webglcontextlost', (e) => {      // bellek dolunca tarayıcı çizimi keser: aynı yerde, daha hafif ayarla yeniden aç
  e.preventDefault(); S.on = false; if (KES.n >= 3) { status('Ekran kartı belleği yetmiyor. Açık oyun ve programları kapatıp sayfayı yenileyin.'); return; }
  try { sessionStorage.setItem('kesinti', JSON.stringify({ n: KES.n + 1, t: Date.now(), p: S.ready || S.bvh ? [S.pos.x, S.pos.y, S.pos.z, S.yaw, S.pitch, S.fly] : null })); } catch { status('Görüntü kesildi. Sayfayı yenileyin.'); return; }
  status('Görüntü kesildi, kaldığınız yerden açılıyor'); setTimeout(() => location.reload(), 1200);
});
function resize() {
  NET.hi = NET.ac ? Math.max(ratio, Math.min(devicePixelRatio, 2)) : ratio; renderer.setPixelRatio(NET.hi); renderer.setSize(innerWidth, innerHeight, false); NET.n = 0; NET.a?.setSize(canvas.width, canvas.height); NET.b?.setSize(canvas.width, canvas.height); composer.setPixelRatio(ratio); composer.setSize(innerWidth, innerHeight);
  camera.aspect = innerWidth / innerHeight; camera.updateProjectionMatrix(); drawIntro(); fovYaz(); if (!$('plan').hidden) drawPlan();
}
addEventListener('resize', resize);

// ---------- malzemeler ----------
const vol = { tA: { value: null }, tB: { value: null }, vLo: { value: new THREE.Vector3() }, vSt: { value: new THREE.Vector3() }, vN: { value: new THREE.Vector3() }, vR: { value: 4 }, tF: { value: null }, tM: { value: null }, fP: { value: 1 }, fR: { value: [] }, fU: { value: [] }, fZ: { value: [] }, tC: { value: null }, tD: { value: null }, cN: { value: new THREE.Vector3() }, bL: { value: [] }, bN: { value: [] }, kP: { value: new THREE.Vector4() }, kE: { value: 1 }, kS: { value: 0.56 }, kR: { value: new THREE.Vector3(0.52, 0.51, 0.49) }, vS: { value: 0 }, vG: GUN.c };
const mats = [], textures = new Map();
function patch(m, fade) {
  m.onBeforeCompile = (sh) => {
    Object.assign(sh.uniforms, vol);
    sh.vertexShader = sh.vertexShader.replace('#include <common>', '#include <common>\nvarying vec3 vWP;')
      .replace('#include <project_vertex>', '#include <project_vertex>\n{ vec4 w=vec4(transformed,1.);\n#ifdef USE_INSTANCING\n w=instanceMatrix*w;\n#endif\n vWP=(modelMatrix*w).xyz; }');
    sh.fragmentShader = sh.fragmentShader.replace('#include <common>', `#include <common>
varying vec3 vWP; uniform highp sampler3D tA,tB; uniform vec3 vLo,vSt,vN; uniform float vR,fP,fZ[4]; uniform sampler2D tF,tM; uniform vec4 fR[4],fU[4],bL[1]; uniform highp sampler3D tC,tD; uniform vec3 cN,bN[1],vG; uniform float vS,kE,kS; uniform vec4 kP; uniform vec3 kR;
vec3 cube(vec4 a, vec4 b, vec3 n, out vec3 amb){ a*=a; b.xy*=b.xy; vec3 t=vec3(b.z,max(0.,1.-b.z-b.w),b.w); t/=max(.05,dot(t,vec3(.2126,.7152,.0722))); t=mix(vec3(1.),t,.6); amb=t*(a.x+a.y+a.z+a.w+b.x+b.y)/6.*vR; vec3 q=n*n; return t*vR*(q.x*(n.x>0.?a.x:a.y)+q.y*(n.y>0.?a.z:a.w)+q.z*(n.z>0.?b.x:b.y)); }
vec3 pisIrr(vec3 w, out vec3 amb){
 vec3 n=vec3(w.x,-w.z,w.y), p=vec3(vWP.x,-vWP.z,vWP.y), g=p+n*.33;
 for(int i=0;i<1;i++){ vec3 u=(g-bL[i].xyz)/.3; if(all(greaterThan(u,vec3(-.4)))&&all(lessThan(u,bN[i]-.6))){ u=(clamp(u,vec3(0.),bN[i]-1.)+vec3(.5,.5,.5+bL[i].w))/cN; return cube(texture(tC,u),texture(tD,u),n,amb); } }
 vec3 u=((p+n*vec3(1.,1.,.9)-vLo)/vSt+.5)/vN; return cube(texture(tA,u),texture(tB,u),n,amb); }
vec3 volIrr(vec3 w, out vec3 amb){                     // taslak görünüm: her yerde eşit, yumuşak ışık
 float f=1.,ic=9.; if(vS<.5){ vec3 e=pisIrr(w,amb); ic=dot(amb,vec3(.2126,.7152,.0722)); f=mix(.74,1.,smoothstep(0.,1.,(log2(dot(amb,vec3(.2126,.7152,.0722))+.004)+7.5)/7.5)); }
 f*=1.17*(1.+.05*w.x-.045*w.z);                         // yönü farklı duvarlar az da olsa ayrı tonda
 vec3 g=mix(vec3(1.),vG,.45)*mix(vec3(1.035,1.,.93),vec3(1.),smoothstep(.35,1.5,ic)); amb=vec3(.62)*f*g; return mix(vec3(.60,.585,.565),vec3(.80,.81,.83),w.y*.5+.5)*f*g; }`)
      .replace('#include <normal_fragment_begin>', THREE.ShaderChunk.normal_fragment_begin.replace('gl_FrontFacing ? 1.0 : - 1.0', 'dot( vNormal, vViewPosition ) < 0.0 ? - 1.0 : 1.0'))
      .replace('#include <lights_fragment_maps>', `{ vec3 wN=inverseTransformDirection(geometryNormal,viewMatrix), amb; vec3 e=volIrr(wN,amb);
 irradiance+=e*PI;
 #if defined(USE_ENVMAP)
 vec3 rf=getIBLRadiance(geometryViewDir,geometryNormal,material.roughness); radiance+=mix(vec3(dot(rf,vec3(.2126,.7152,.0722))),rf,.35)*amb*.45;
 #endif
}`);
    sh.fragmentShader = sh.fragmentShader.replace('#include <opaque_fragment>', `#if NUM_CLIPPING_PLANES > 0
 { float d=dot(kP.xyz,vWP)+kP.w,a=dot(kP.xyz,cameraPosition)+kP.w; if(a<0.){ if(opacity>.97&&dot(vNormal,vViewPosition)<0.) outgoingLight=kR*kE; outgoingLight=mix(outgoingLight,vec3(.8,.79,.77)*kE,.06+kS*smoothstep(1.,24.,d)); } }
#endif
#include <opaque_fragment>`);
    if (fade < 0.99) sh.fragmentShader = sh.fragmentShader.replace('#include <map_fragment>', `#ifdef USE_MAP\n diffuseColor.rgb=mix(diffuseColor.rgb,texture2D(map,vMapUv).rgb,${fade.toFixed(3)});\n#endif`);
  };
  m.customProgramCacheKey = () => 'tur' + (fade < 0.99 ? fade.toFixed(2) : '');
}
function makeMaterials(rows) {
  for (const r of rows) {
    const glass = r.op < 0.98;
    const m = new THREE.MeshStandardMaterial({ color: new THREE.Color().setRGB(r.c[0] / 255, r.c[1] / 255, r.c[2] / 255, THREE.SRGBColorSpace), roughness: r.r, metalness: r.m, side: THREE.DoubleSide, shadowSide: THREE.DoubleSide, envMapIntensity: 1 });
    if (r.t) m.map = textures.get(r.t.f) || null;
    if (r.cut) { m.alphaMap = textures.get(r.cut.f + 'a') || null; m.alphaTest = 0.4; }
    if (glass && !r.cut) { m.transparent = true; m.opacity = r.op; m.depthWrite = false; m.metalness = 0; }
    if (r.e) { m.emissive.setRGB(1, 0.96, 0.9); m.emissiveIntensity = 2; }
    m.color.addScalar(0.008); patch(m, r.fade ?? 1); m.userData.glass = glass && !r.cut; m.userData.ds = !!r.ds; mats.push(m);
  }
}
async function loadTextures({ h, o, u }, rows) {
  const use = new Set(rows.filter((r) => r.t).map((r) => r.t.f)), cut = new Set(rows.filter((r) => r.cut).map((r) => r.cut.f));
  await Promise.all(Object.entries(h).map(async ([f, [a, n]]) => {
    const bmp = await createImageBitmap(new Blob([u.subarray(o + a, o + a + n)], { type: 'image/jpeg' }), { imageOrientation: 'flipY' });
    for (const [set, tag, cs] of [[use, '', THREE.SRGBColorSpace], [cut, 'a', THREE.NoColorSpace]]) if (set.has(f)) {
      const t = new THREE.Texture(bmp); t.flipY = false; t.wrapS = t.wrapT = THREE.RepeatWrapping; t.colorSpace = cs; t.anisotropy = 8; t.needsUpdate = true; textures.set(f + tag, t);
    }
  }));
}
function setLight({ h, A, B }, f) {
  const mk = (d, h) => { const t = new THREE.Data3DTexture(d, h.n[0], h.n[1], h.n[2]); t.minFilter = t.magFilter = THREE.LinearFilter; t.unpackAlignment = 1; t.needsUpdate = true; return t; };
  vol.tA.value = mk(A, h); vol.tB.value = mk(B, h); vol.tC.value = mk(f.A, f.h); vol.tD.value = mk(f.B, f.h); vol.cN.value.fromArray(f.h.n); vol.bL.value = f.h.b.map((b) => new THREE.Vector4(...b.lo, b.z)); vol.bN.value = f.h.b.map((b) => new THREE.Vector3(...b.n)); vol.vLo.value.fromArray(h.lo); vol.vSt.value.fromArray(h.st); vol.vN.value.fromArray(h.n); vol.vR.value = h.range; S.vol = { A, B, h };
}
async function setFloor(z, { h, o, u }) {
  const px = 0.05; for (const [ad, un] of [['zemin', vol.tF], ['maske', vol.tM]]) { const [a, n] = h[ad], t = new THREE.Texture(await createImageBitmap(new Blob([u.subarray(o + a, o + a + n)], { type: 'image/jpeg' }), { imageOrientation: 'flipY' })); t.flipY = false; t.generateMipmaps = false; t.minFilter = THREE.LinearFilter; t.needsUpdate = true; un.value = t; }
  vol.fP.value = z.range;
  vol.fZ.value = z.r.map((r) => r[0]); vol.fR.value = z.r.map((r) => new THREE.Vector4(r[1], r[2], r[3] * px, r[4] * px)); vol.fU.value = z.r.map((r) => new THREE.Vector4(r[5] / z.w, r[6] / z.h, r[3] / z.w, r[4] / z.h));
}
// göz uyumu: bulunulan ve bakılan yerin aydınlığına göre pozlama
const look = new THREE.Vector3();
function lumAt(p) { const { A, B, h } = S.vol, i = [p.x, -p.z, p.y].map((v, k) => Math.max(0, Math.min(h.n[k] - 1, Math.round((v - h.lo[k]) / h.st[k])))), q = (i[2] * h.n[1] * h.n[0] + i[1] * h.n[0] + i[0]) * 4; let t = 0; for (let c = 0; c < 4; c++) t += A[q + c] ** 2; return (t + B[q] ** 2 + B[q + 1] ** 2) / 65025 / 6 * h.range; }
function expose(k) {
  vol.kE.value = 0.85 / renderer.toneMappingExposure;
  renderer.toneMappingExposure = 1; sun.intensity = (S.str ? 0.6 : 1.15) * GUN.k;   // taslak görünüm: sabit pozlama, hafif gölge
}
function toGeo(g) {
  const b = new THREE.BufferGeometry(); b.setAttribute('position', new THREE.BufferAttribute(g.pos, 3)); b.setAttribute('normal', new THREE.BufferAttribute(g.nor, 4, true));
  if (g.uv) b.setAttribute('uv', new THREE.BufferAttribute(g.uv, 2)); b.setIndex(new THREE.BufferAttribute(g.idx, 1)); return b;
}
const mimari = [], sabit = [], ufak = [];                                 // Taşıyıcı görünümünde gizlenen sabit parçalar
function dress(mesh, m) { const q = mats[m]; mesh.castShadow = !q.userData.glass; mesh.receiveShadow = true; if (q.userData.glass) mesh.renderOrder = 2; }
// Çelik modelde levha, bulon ve aşıklar metal malzemeyle siyah görünüyor; hepsi kolon-kiriş grisini kullanır
let celikM = -1; const cM = (m, cel) => cel && celikM >= 0 && !mats[m].map ? celikM : m;   // çeliğin tamamı turda beyaz (kullanıcı isteği); Revit'teki malzeme değişmez
function addStatic(list, tas) { list.forEach((g, no) => { const b = toGeo(g), gm = cM(g.m, tas); if (!b.attributes.uv && (mats[gm].map || mats[gm].alphaMap)) return; b.computeBoundingSphere(); const o = new THREE.Mesh(b, mats[gm]); o.matrixAutoUpdate = false; dress(o, gm); o.userData = { m: gm, pk: tas ? 'celik' : 'yapi', no }; sabit.push(o); if (g.k === 2) { ufak.push(o); o.castShadow = false; } if (!tas && !g.k) { mimari.push(o); o.userData.mim = true; o.visible = !S.str; } scene.add(o); }); }

// ---------- yerleşik aileler: görünen örnekleri seç, uzaktakini sade çiz ----------
const fams = [];
function addFamilies(list, dosya) {
  for (const [sira, f] of list.entries()) {
    const n = f.mats.length / 16, c = new Float32Array(n * 4), v = new THREE.Vector3(), M = new THREE.Matrix4();
    for (let i = 0; i < n; i++) { M.fromArray(f.mats, i * 16); v.fromArray(f.bc).applyMatrix4(M); c.set([v.x, v.y, v.z, f.br * M.getMaxScaleOnAxis()], i * 4); }
    const L = f.L.map((l) => {
      const at = new THREE.InstancedBufferAttribute(new Float32Array(n * 16), 16); at.setUsage(THREE.DynamicDrawUsage);
      const ms = l.map((g) => { const gm = cM(g.m, f.steel), o = new THREE.InstancedMesh(toGeo(g), mats[gm], 0); o.instanceMatrix = at; o.frustumCulled = false; o.matrixAutoUpdate = false; o.visible = false; dress(o, gm); o.userData = { m: gm }; scene.add(o); return o; });
      return { at, ms, n: 0 };
    });
    fams.push({ m: f.mats, c, n, L, steel: f.steel, tas: f.tas, ufak: f.ufak, esik: LITE ? 0.022 : f.ufak ? 0.02 : 0.01, no: [dosya, sira], bc: f.bc }); if (f.h) f.h.forEach((h, i) => kanatEkle(fams[fams.length - 1], i, h));
  }
  dirty = true;
}
const frus = new THREE.Frustum(), pv = new THREE.Matrix4(), last = new THREE.Matrix4(); let dirty = true;
// 3B planda alt katlardaki eşya: üstünü örten ilk katın kotu; o kat kesitin altındaysa eşya zaten görünmez, çizilmez
let ortG = null;
function ortuIz() {                                 // her katın mahalleri 1 m'lik karelerde
  if (!ortG) { ortG = S.site.kat.map(([k, , z]) => { const h = new Set(); for (const r of S.site.oda) if (r.k === k && r.o.length) { const X = r.o.map((p) => p[0]), Y = r.o.map((p) => p[1]); for (let x = Math.floor(Math.min(...X)); x <= Math.max(...X); x++) for (let y = Math.floor(Math.min(...Y)); y <= Math.max(...Y); y++) if (inPoly(x + 0.5, y + 0.5, r.o)) h.add(x * 4096 + y); } return [z, h]; }).sort((a, b) => a[0] - b[0]); } return ortG;
}
function ortuluKutu(b) {                            // kutunun üstünü bütünüyle örten ilk kat
  for (const [k, h] of ortuIz()) { if (k < b.max.y + 0.1) continue; let v = true; for (let x = Math.floor(b.min.x); v && x <= b.max.x; x++) for (let y = Math.floor(-b.max.z); y <= -b.min.z; y++) if (!h.has(x * 4096 + y)) { v = false; break; } if (v) return k; } return 1e9;
}
function ortulu(f) {
  const G = ortuIz(), o = new Float32Array(f.n).fill(1e9); for (let i = 0; i < f.n; i++) { const x = f.c[i * 4], y = f.c[i * 4 + 1], z = -f.c[i * 4 + 2]; if (f.c[i * 4 + 3] > 3) continue; const a = Math.floor(x) * 4096 + Math.floor(z); for (const [k, h] of G) if (k > y + 0.3 && h.has(a)) { o[i] = k; break; } } return o;
}
function pick(all) {
  pv.multiplyMatrices(camera.projectionMatrix, camera.matrixWorldInverse);
  if (!all && !dirty && pv.equals(last)) return;
  last.copy(pv); dirty = all; frus.setFromProjectionMatrix(pv);
  const P = frus.planes, cx = camera.position.x, cy = camera.position.y, cz = camera.position.z, k = 1 / Math.tan(camera.fov * Math.PI / 360);
  for (const o of ufak) { const q = o.geometry.boundingSphere; o.visible = !all && q.center.distanceTo(camera.position) - q.radius < 14; }   // bulon ve kaynaklar yalnız yakında
  const uc = !all && K3, en = uc ? (LITE ? 0.0055 : 0.004) : 0;
  for (const f of fams) {
    const c = f.c, L = f.L, ort = uc && !f.tas && (f.ort ||= ortulu(f)); for (const l of L) l.n = 0; if (uc && f.ufak) { for (const l of L) for (const o of l.ms) o.visible = false; continue; }
    for (let i = 0; i < (S.str && !f.tas || all && f.ufak ? 0 : f.n); i++) {
      const x = c[i * 4], y = c[i * 4 + 1], z = c[i * 4 + 2], r = c[i * 4 + 3]; let lv = L.length - 1;
      if (!all) {
        if (uc && (y - r > uc.u || ort && ort[i] < uc.u - 0.5)) continue; let out = false; for (let j = 0; j < 6; j++) { const p = P[j]; if (p.normal.x * x + p.normal.y * y + p.normal.z * z + p.constant < -r) { out = true; break; } } if (out) continue;
        const s = r * k / Math.max(0.1, Math.hypot(x - cx, y - cy, z - cz)); if (s < (en || f.esik)) continue; if (s > (LITE ? 0.3 : 0.12)) lv = 0;
      }
      const l = L[lv], a = l.at.array, o = l.n++ * 16, q = i * 16, m = f.m; for (let j = 0; j < 16; j++) a[o + j] = m[q + j];
    }
    for (const l of L) { if (l.n) { l.at.clearUpdateRanges(); l.at.addUpdateRange(0, l.n * 16); l.at.needsUpdate = true; } for (const o of l.ms) { o.count = l.n; o.visible = l.n > 0; } }
  }
}
const tiny = new THREE.WebGLRenderTarget(4, 4);
function setStr(on) {                               // yalnız betonarme ve çelik; yürüme zemini kalır, mimari duvarlar engel olmaz
  if (on === S.str || !S.on) return; S.str = on; vol.vS.value = on ? 1 : 0; for (const o of mimari) o.visible = !on; $('strBtn').setAttribute('aria-pressed', on);
  if (on && !S.bvhStr) { const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.BufferAttribute(S.colPos, 3)); g.setIndex(new THREE.BufferAttribute(S.strIdx, 1)); S.bvhStr = new MeshBVH(g); S.strIdx = null; }
  S.bvh = on ? S.bvhStr : S.bvhTam; S.son = null; stopGo(); bakeShadow(); camera.updateMatrixWorld(); expose(1); if (kes) kesUygula();
}
$('strBtn').onclick = () => setStr(!S.str);
function bakeShadow() { if (K3) uc3Gizle(false); pick(true); renderer.shadowMap.needsUpdate = true; renderer.setRenderTarget(tiny); renderer.render(scene, camera); renderer.setRenderTarget(null); if (K3) uc3Gizle(true); dirty = true; }

// ---------- işaretler ----------
const ringMat = (c, o) => new THREE.MeshBasicMaterial({ color: c, transparent: true, opacity: o, depthTest: false, toneMapped: false });
const ringGeo = new THREE.RingGeometry(0.2, 0.27, 48).rotateX(-Math.PI / 2);
const hoverRing = new THREE.Mesh(ringGeo, ringMat(0xffffff, 0.9));
hoverRing.visible = false; hoverRing.renderOrder = 10; scene.add(hoverRing);

// ---------- durum, yürüme ----------
const S = { site: null, plan: null, bvh: null, on: false, pos: new THREE.Vector3(), vel: new THREE.Vector3(), yaw: 0, pitch: 0, ground: false, keys: new Set(), target: null, path: null, str: false, bvhTam: null, bvhStr: null, arac: null, olc: null, bak: null, kot: null, fly: false, hop: null, land: null, yer: -1, plk: '030', yolNo: 0, rota: false, cam: Infinity, stall: 0, room: null, kat: null, stop: 0, tab: '', pk: '030', safe: null, thumbs: null };
const seg = new THREE.Line3(), box = new THREE.Box3(), v1 = new THREE.Vector3(), v2 = new THREE.Vector3(), v3 = new THREE.Vector3(), mv = new THREE.Vector3();
function inPoly(x, y, p) { let c = false; for (let i = 0, j = p.length - 1; i < p.length; j = i++) { const [a, b] = p[i], [d, e] = p[j]; if ((b > y) !== (e > y) && x < ((d - a) * (y - b)) / (e - b) + a) c = !c; } return c; }
function physics(dt) {
  S.vel.y = S.ground ? dt * GRAVITY : Math.max(-30, S.vel.y + dt * GRAVITY); S.pos.addScaledVector(S.vel, dt).addScaledVector(mv, dt);
  seg.start.set(S.pos.x, S.pos.y - 0.1, S.pos.z); seg.end.set(S.pos.x, S.pos.y - EYE + RADIUS, S.pos.z);
  box.makeEmpty().expandByPoint(seg.start).expandByPoint(seg.end).expandByScalar(RADIUS);
  S.bvh.shapecast({ intersectsBounds: (b) => b.intersectsBox(box), intersectsTriangle: (t) => { const d = t.closestPointToSegment(seg, v1, v2); if (d < RADIUS) { const n = v2.sub(v1).normalize(); seg.start.addScaledVector(n, RADIUS - d); seg.end.addScaledVector(n, RADIUS - d); } } });
  const d = v3.set(seg.start.x, seg.start.y + 0.1, seg.start.z).sub(S.pos); S.ground = d.y > Math.abs(dt * S.vel.y * 0.25);
  const l = Math.max(0, d.length() - 1e-5); d.normalize().multiplyScalar(l); S.pos.add(d); kanatEngel(S.pos);
  if (S.ground) S.vel.set(0, 0, 0); else { d.normalize(); S.vel.addScaledVector(d, -d.dot(S.vel)); }
}
// boşluk koruması: önünde zemin yoksa (galeri kenarı, saha sonu) adım atma
const down = new THREE.Ray(new THREE.Vector3(), new THREE.Vector3(0, -1, 0));
function solid(dx, dz) { down.origin.set(S.pos.x + dx, S.pos.y - 0.6, S.pos.z + dz); const h = S.bvh.raycastFirst(down, THREE.DoubleSide); return !!h && h.distance < EYE + (S.str ? 0.05 : 0.7); }
function ledge() {
  const l = mv.length(); if (!l || !S.ground) return; const k = 0.38 / l; if (solid(mv.x * k, mv.z * k)) return;
  if (!solid(0, 0)) return; const x = Math.sign(mv.x) * 0.38, z = Math.sign(mv.z) * 0.38; if (x && Math.abs(mv.x) > l * 0.2 && solid(x, 0)) mv.z = 0; else if (z && Math.abs(mv.z) > l * 0.2 && solid(0, z)) mv.x = 0; else mv.set(0, 0, 0);
}
let eyeY = 0;
function step(dt) {
  const k = S.keys, J = S.kol, f = (k.has('KeyW') || k.has('ArrowUp')) - (k.has('KeyS') || k.has('ArrowDown')) || (J ? J.y : 0), r = (k.has('KeyD') || k.has('ArrowRight')) - (k.has('KeyA') || k.has('ArrowLeft')) || (J ? J.x : 0);
  mv.set(0, 0, 0); if (S.fly) return fly(dt, k, f, r);
  if (S.land != null) { const q = S.land + EYE + 0.02 - S.pos.y, h = Math.min(Math.abs(q), (4 + Math.abs(q) * 5) * dt); S.pos.y += Math.sign(q) * h; if (Math.abs(q) - h < 0.01) { S.land = null; S.vel.set(0, 0, 0); S.ground = true; } eyeY = S.pos.y; camera.position.copy(S.pos); camera.rotation.set(S.pitch, S.yaw, 0); return; }
  if (f || r) { stopGo(); hideHelp(); const s = Math.sin(S.yaw), c = Math.cos(S.yaw); mv.set(-s * f + c * r, 0, -c * f - s * r).normalize().multiplyScalar(k.has('ShiftLeft') || k.has('ShiftRight') || J?.g > 0.96 ? RUN : WALK * (J ? J.g : 1)); }
  else if (S.path) { follow(dt); if (kanatEngel(S.pos)) { stopGo(); note('Bu kapıyı kapalı tuttunuz. Geçmek için kapıya tıklayıp açın'); } (S.son ||= new THREE.Vector3()).copy(S.pos); eyeY = Math.abs(S.pos.y - eyeY) > 1 ? S.pos.y : eyeY + (S.pos.y - eyeY) * Math.min(1, dt * 12); camera.position.set(S.pos.x, eyeY, S.pos.z); camera.rotation.set(S.pitch, S.yaw, 0); return; }
  else if (S.target) {
    v1.set(S.target.x - S.pos.x, 0, S.target.z - S.pos.z); const d = v1.length();
    if (d < 0.15) stopGo(); else mv.copy(v1).multiplyScalar(Math.min(RUN, Math.max(1, d * 2.4)) / d);
  }
  ledge(); const bx = S.pos.x, bz = S.pos.z; for (let i = 0; i < 5; i++) physics(dt / 5);
  if (S.target) { S.stall = Math.hypot(S.pos.x - bx, S.pos.z - bz) < mv.length() * dt * 0.15 ? S.stall + dt : 0; if (S.stall > 0.4) stopGo(); }
  if (S.ground && solid(0, 0)) (S.son ||= new THREE.Vector3()).copy(S.pos); else if (S.son && S.pos.y < S.son.y - 2) { S.pos.copy(S.son); S.vel.set(0, 0, 0); stopGo(); }   // boşluğa düşeni son bastığı yere koy
  if (S.pos.y < -28 && S.safe) place(S.safe);
  eyeY = Math.abs(S.pos.y - eyeY) > 1 ? S.pos.y : eyeY + (S.pos.y - eyeY) * Math.min(1, dt * 14);
  camera.position.set(S.pos.x, eyeY, S.pos.z); camera.rotation.set(S.pitch, S.yaw, 0);
}
// ---------- uçuş: Enscape'teki gibi; yerçekimi ve duvar yok, bakılan yöne gidilir ----------
function fly(dt, k, f, r) {
  if (S.bak && !(f || r)) { const b = S.bak, q = 1 - Math.exp(-dt * 5); S.pos.lerp(b.p, q); S.yaw += Math.atan2(Math.sin(b.y - S.yaw), Math.cos(b.y - S.yaw)) * q; S.pitch += (b.e - S.pitch) * q; if (S.pos.distanceTo(b.p) < 0.004) S.bak = null; S.vel.set(0, 0, 0); eyeY = S.pos.y; camera.position.copy(S.pos); camera.rotation.set(S.pitch, S.yaw, 0); return; } S.bak = null;
  const u = (k.has('KeyE') || k.has('PageUp')) - (k.has('KeyQ') || k.has('PageDown')), c = Math.cos(S.pitch), hiz = k.has('ShiftLeft') || k.has('ShiftRight') || S.kol?.g > 0.96 ? 20 : 6 * (S.kol && !u ? S.kol.g : 1);
  if (f || r || u) { S.hop = null; hideHelp(); const s = Math.sin(S.yaw), q = Math.cos(S.yaw); mv.set(-s * c * f + q * r, Math.sin(S.pitch) * f + u, -q * c * f - s * r).normalize().multiplyScalar(hiz); }
  else if (S.hop) { mv.copy(S.hop).sub(S.pos); const d = mv.length(); if (d < 0.05) { S.hop = null; mv.set(0, 0, 0); S.vel.set(0, 0, 0); } else mv.multiplyScalar(Math.min(28, 0.6 + d * 2.2) / d); }
  S.vel.lerp(mv, 1 - Math.exp(-dt * 9)); S.pos.addScaledVector(S.vel, dt);
  S.pos.x = Math.max(-140, Math.min(290, S.pos.x)); S.pos.y = Math.max(-27, Math.min(140, S.pos.y)); S.pos.z = Math.max(-230, Math.min(110, S.pos.z));
  eyeY = S.pos.y; camera.position.copy(S.pos); camera.rotation.set(S.pitch, S.yaw, 0);
}
function setFly(on) {
  if (on === S.fly || !S.on) return; stopGo(); S.hop = null; S.land = null; S.son = null; S.vel.set(0, 0, 0); S.keys.clear(); S.fly = on; document.body.classList.toggle('ucus', on); $('flyBtn').setAttribute('aria-pressed', on); closeCards(); if (on) return;
  down.origin.copy(S.pos); let h = null; for (let i = 0; i < 20 && (h = S.bvh.raycastFirst(down, THREE.DoubleSide)) && (h.face.a >= S.cam || Math.abs(h.face.normal.y) < 0.7); i++) { down.origin.y = h.point.y - 0.02; h = null; }
  if (h) { S.land = h.point.y; return; } const y = S.safe || stops()[0]; $('fade').classList.add('on'); setTimeout(() => { place(y); where(true); $('fade').classList.remove('on'); }, 240);
}
function stopGo() { S.yolNo++; S.target = null; S.stall = 0; if (S.path) { S.path = null; S.vel.set(0, 0, 0); S.ground = true; ma = 9; } }
// ---------- tıklanan yere kendi yolunu bulup gitme ----------
function at(s, o) { const { p, d } = S.path; let a = 0, b = d.length - 1; s = Math.max(0, Math.min(d[b], s)); while (b - a > 1) { const m = (a + b) >> 1; d[m] <= s ? (a = m) : (b = m); } const f = (s - d[a]) / Math.max(1e-6, d[b] - d[a]); return o.set(p[a * 3] + (p[b * 3] - p[a * 3]) * f, p[a * 3 + 2] + (p[b * 3 + 2] - p[a * 3 + 2]) * f, -(p[a * 3 + 1] + (p[b * 3 + 1] - p[a * 3 + 1]) * f)); }
async function goTo(p) {
  if (S.fly) { S.hop = p.clone(); S.hop.y += EYE; hoverRing.visible = false; hideHelp(); return; }
  stopGo(); const no = S.yolNo; hoverRing.visible = false; hideHelp();
  if (!S.rota) { S.target = p.clone(); return; }
  const r = await ask(workers[0], { kind: 'yol', a: [S.pos.x, -S.pos.z, S.pos.y - EYE], b: [p.x, -p.z, p.y] }); if (no !== S.yolNo || !S.on) return;
  if (!r || r.yok) { stopGo(); note('Buraya yürünemiyor'); return; }
  if (r.isin) { const y = S.yaw; $('fade').classList.add('on'); setTimeout(() => { place({ p: r.isin, a: y + Math.PI / 2 }); where(true); step(0.001); camera.updateMatrixWorld(); expose(1); $('fade').classList.remove('on'); }, 240); return; }
  const q = r.yol, n = q.length / 3, d = new Float32Array(n); for (let i = 1; i < n; i++) d[i] = d[i - 1] + Math.hypot(q[i * 3] - q[i * 3 - 3], q[i * 3 + 1] - q[i * 3 - 2], q[i * 3 + 2] - q[i * 3 - 1]);
  const L = d[n - 1]; if (L < 0.2) { stopGo(); return; } const duz = Math.hypot(q[0] - q[n * 3 - 3], q[1] - q[n * 3 - 2], q[2] - q[n * 3 - 1]);
  S.path = { p: q, d, L, s: 0, v: 0, max: Math.min(9, Math.max(3.2, L / 11)), bak: L > duz * 1.03 || L > 25 };
}
const d1 = new THREE.Vector3(), d2 = new THREE.Vector3(), d3 = new THREE.Vector3();
function follow(dt) {
  const P = S.path; at(P.s, d1); at(P.s + 0.8 + P.v * 0.25, d2); at(P.s + 1.6 + P.v * 0.6, d3); d3.sub(d2).setY(0); d2.sub(d1).setY(0); const c = d2.lengthSq() > 0.01 && d3.lengthSq() > 0.01 ? d2.normalize().dot(d3.normalize()) : 1;
  const v = Math.min(P.max, 2.4 + (P.max - 2.4) * Math.max(0, (c - 0.6) / 0.4), Math.sqrt(8 * Math.max(0, P.L - P.s)) + 0.4); P.v += Math.max(-12 * dt, Math.min(5 * dt, v - P.v)); P.s += P.v * dt;
  at(P.s, S.pos).y += EYE + 0.01; S.vel.set(0, 0, 0);
  if (P.bak && performance.now() > (S.elle || 0)) { at(P.s + 1.5 + P.v * 0.55, d2).sub(at(P.s, d1)).setY(0); if (d2.lengthSq() > 0.16) { let q = Math.atan2(-d2.x, -d2.z) - S.yaw; q = Math.atan2(Math.sin(q), Math.cos(q)); const k = 1 - Math.exp(-dt * 2.8); S.yaw += q * k; S.pitch += (-0.05 - S.pitch) * k * 0.6; } }
  if (P.s >= P.L - 0.02) stopGo();
}
let noteT = 0, noteAcik = false; function note(t) { noteAcik = true; durumYaz(t); clearTimeout(noteT); noteT = setTimeout(() => { noteAcik = false; durumYaz(S.durumY || ''); }, 3500); }   // ileti, yükleme yazısının önüne geçer
const ray = new THREE.Raycaster(), ndc = new THREE.Vector2();
function floorHit(e) {
  ndc.set(e.clientX / innerWidth * 2 - 1, 1 - e.clientY / innerHeight * 2); ray.setFromCamera(ndc, camera);
  const r = ray.ray; let far = 260;
  for (let i = 0; i < 12; i++) {                    // cam ve tel arkasındaki zemine de tıklanır
    const h = S.bvh.raycastFirst(r, THREE.DoubleSide); if (!h || (far -= h.distance) < 0) return null;
    if (h.face.a < S.cam) return Math.abs(h.face.normal.y) > 0.75 && r.direction.y < 0 ? h.point : null; r.origin.copy(h.point).addScaledVector(r.direction, 0.02);
  }
  return null;
}
// ---------- açılıp kapanan parçalar: kapı, pencere, akıllı tahta, servis panjuru. Ekseni ve açıklığı Revit'teki parametrenin iki hâlinden ölçülür (tools/kanat_ayir.py) ----------
// kapılar yaklaşınca açılır, uzaklaşınca kapanır; kişi açık ya da kapalı sabitleyebilir
const KAN = new Map(), kanF = new Set(), KTUR = ['Kapı', 'Pencere', 'Akıllı tahta', 'Servis penceresi']; let kanS = null, kanOy = false, kanHiz = 0; const kanP = new THREE.Vector3(1e9, 0, 0), kM1 = new THREE.Matrix4(), kM2 = new THREE.Matrix4(), kV = new THREE.Vector3();
function kanatEkle(f, i, h) {
  let k = KAN.get(h.e); if (!k) KAN.set(h.e, k = { e: h.e, t: h.t, a: 0, hedef: h.a || 0, mod: h.t === 0 ? 'oto' : '', c: 0, L: [], p: new THREE.Vector3() });
  if (h.m === 'c') k.per = true; (f.kan ||= new Map()).set(i, k); kanF.add(f); k.L.push({ f, i, h, m: f.m.slice(i * 16, i * 16 + 16) }); k.p.set(0, 0, 0); for (const l of k.L) k.p.add(kV.fromArray(l.f.c, l.i * 4)); k.p.divideScalar(k.L.length); k.r = Math.max(...k.L.map((l) => l.f.c[l.i * 4 + 3]));
}
function kanatKoy(k) {
  for (const { f, i, h, m } of k.L) {
    if (h.m === 'd') { kM1.makeRotationY(h.v[2] * RAD * k.a); kV.set(h.v[0], 0, -h.v[1]); const q = kV.clone().applyMatrix4(kM1); kM1.setPosition(kV.x - q.x, 0, kV.z - q.z); }
    else if (h.m === 'k') kM1.makeTranslation(h.v[0] * k.a, h.v[2] * k.a, -h.v[1] * k.a);
    else if (h.m === 'c') { const [x, y, nx, ny, s, t] = h.v, e = (s - 1) * k.c, q = t * k.c - e * (x * nx + y * ny); kM1.set(1 + e * nx * nx, 0, -e * nx * ny, q * nx, 0, 1, 0, 0, -e * nx * ny, 0, 1 + e * ny * ny, -q * ny, 0, 0, 0, 1); }   // perde: pencerenin menteşe tarafına toplanır
    else { const o = 1 - (1 - h.v[1]) * k.a; kM1.makeScale(1, o, 1).setPosition(0, h.v[0] * (1 - o), 0); }
    kM1.multiply(kM2.fromArray(m)).toArray(f.m, i * 16); kV.fromArray(f.bc).applyMatrix4(kM1).toArray(f.c, i * 4);
  }
  dirty = true;
}
function kanatKare(dt) {
  if (!KAN.size || S.str || K3 || kes) return; kanHiz += ((kanP.x < 1e8 ? Math.min(9, S.pos.distanceTo(kanP) / Math.max(dt, 0.001)) : 0) - kanHiz) * Math.min(1, dt * 6); kanP.copy(S.pos); let oy = false;
  for (const k of KAN.values()) {
    if (k.mod === 'oto') { const r = (k.hedef ? 1.9 : 1.1) + Math.min(0.8, kanHiz * 0.12); k.hedef = Math.abs(k.p.y - S.pos.y + 0.5) < 1.6 && (k.p.x - S.pos.x) ** 2 + (k.p.z - S.pos.z) ** 2 < r * r ? 1 : 0; }
    let q = k.hedef - k.a; if (k.per) { const c = (k.hedef > 0.01 || k.a > 0.02) - k.c; if (c) { k.c = Math.abs(c) < 0.003 ? k.c + c : k.c + Math.sign(c) * Math.min(Math.abs(c), Math.max(0.6, Math.abs(c) * 5) * dt); if (!q || (q > 0 && k.c < 0.97)) { q = 0; kanatKoy(k); oy = true; } } }   // önce perde toplanır, sonra pencere açılır; kapanırken tersi
    if (!q) continue; k.a = Math.abs(q) < 0.003 ? k.hedef : k.a + Math.sign(q) * Math.min(Math.abs(q), Math.max(0.35, Math.abs(q) * 5) * dt); kanatKoy(k); oy = true;
  }
  if (kanS && kanS.p.distanceTo(S.pos) > 9) kanatKart(null); if (!oy && kanOy) { renderer.shadowMap.needsUpdate = true; bakeShadow(); camera.updateMatrixWorld(); } kanOy = oy;
}
// kapalı sabitlenen kapıdan geçilmez
function kanatDur(k) { return k.t === 0 && k.mod === 'kapa' && k.a < 0.5 && Math.abs(k.p.y - S.pos.y + 0.5) < 1.6; }
function kanatEngel(p) {
  for (const k of KAN.values()) { if (!kanatDur(k)) continue; for (const { h } of k.L) { if (!h.u) continue; const ax = h.v[0], az = -h.v[1], ux = h.u[0], uz = -h.u[1], l = ux * ux + uz * uz, t = Math.max(0, Math.min(1, ((p.x - ax) * ux + (p.z - az) * uz) / l)), dx = p.x - ax - ux * t, dz = p.z - az - uz * t, m = Math.hypot(dx, dz), R = RADIUS + 0.06; if (m < R && m > 1e-5) { p.x += dx / m * (R - m); p.z += dz / m * (R - m); return true; } } } return false;
}
function kanatVur(e, menzil = 12) {                 // imlecin altındaki açılır parça; önünde duvar varsa yok sayılır
  if (!KAN.size || S.str || K3 || kes) return null; ndc.set(e.clientX / innerWidth * 2 - 1, 1 - e.clientY / innerHeight * 2); ray.setFromCamera(ndc, camera); const o = ray.ray.origin, d = ray.ray.direction; let en = menzil, b = null;
  for (const f of kanF) for (const [i, k] of f.kan) {
    const c = f.c, x = c[i * 4] - o.x, y = c[i * 4 + 1] - o.y, z = c[i * 4 + 2] - o.z, R = c[i * 4 + 3], q = x * d.x + y * d.y + z * d.z; if (q < -R || q - R > en || x * x + y * y + z * z - q * q > R * R) continue;
    kM1.fromArray(f.m, i * 16).invert(); const O = o.clone().applyMatrix4(kM1), D = d.clone().transformDirection(kM1), s = kV.copy(d).applyMatrix3(new THREE.Matrix3().setFromMatrix4(kM1)).length();
    for (const w of f.L[0].ms) { const g = w.geometry, r = ucgen(g.attributes.position.array, g.index.array, O, D, en * s, () => true); if (r) { en = r.t / s; b = k; } }
  }
  if (!b) return null; const h = S.bvh.raycastFirst(ray.ray, THREE.DoubleSide); return h && h.distance < en - 0.3 && h.face.a < S.cam ? null : b;
}
function kanatKur(k, mod, hedef) { k.mod = mod; if (hedef !== undefined) k.hedef = hedef; kanatYaz(); }
function kanatTikla(k) { const ac = k.hedef < 0.5; kanatKur(k, k.t === 0 ? (ac ? 'ac' : 'kapa') : '', ac ? 1 : 0); kanatKart(k); hideHelp(); }
function kanatKart(k) { if (k && innerWidth <= 900 && !$('plan').hidden) closePlan(); kanS = k; $('kanat').hidden = !k; document.body.classList.toggle('kanatA', !!k); if (k) kanatYaz(); }
function kanatYaz() {
  const k = kanS; if (!k) return; $('kanAd').textContent = KTUR[k.t]; const kapi = k.t === 0; $('kanOto').hidden = !kapi; $('kanSec').classList.toggle('uclu', kapi);
  for (const b of $('kanSec').children) b.setAttribute('aria-pressed', b.dataset.kan === (kapi ? (k.mod === 'ac' && k.hedef < 0.5 ? 'kapa' : k.mod) : k.hedef >= 0.5 ? 'ac' : 'kapa')); if (document.activeElement !== $('kanKay')) $('kanKay').value = Math.round(k.hedef * 100);
}
for (const b of $('kanSec').children) b.onclick = () => { const k = kanS, m = b.dataset.kan; if (k) kanatKur(k, k.t === 0 ? m : '', m === 'oto' ? undefined : +(m === 'ac')); };
$('kanKay').oninput = (e) => { const k = kanS, v = e.target.value / 100; if (k) kanatKur(k, k.t === 0 ? (v < 0.05 ? 'kapa' : 'ac') : '', v); }; $('kanKap').onclick = () => kanatKart(null);
let drag = null; const fingers = new Map();
canvas.addEventListener('pointerdown', (e) => { if (!S.on || K3) return; canvas.setPointerCapture(e.pointerId); fingers.set(e.pointerId, e); drag = { x: e.clientX, y: e.clientY, n: 0, slop: e.pointerType === 'touch' ? 12 : 4 }; canvas.classList.add('drag'); closeCards(); });
canvas.addEventListener('pointermove', (e) => {
  if (!S.on || K3) return;
  if (fingers.size === 2 && fingers.has(e.pointerId)) { const g = () => { const [a, b] = [...fingers.values()]; return Math.hypot(a.clientX - b.clientX, a.clientY - b.clientY); }; const a = g(); fingers.set(e.pointerId, e); zoom(a / Math.max(1, g())); if (drag) drag.n = 99; return; }
  if (drag) {
    const dx = e.clientX - drag.x, dy = e.clientY - drag.y; drag.n += Math.abs(dx) + Math.abs(dy); drag.x = e.clientX; drag.y = e.clientY;
    if (drag.n > drag.slop) { const k = (jiro.kam ? 0.0045 : e.pointerType === 'touch' ? -0.0045 : -0.0028) * camera.fov / FOV;   // görüntü parmağın/farenin gittiği yöne döner; kamera kıyasında proje parmağı izler (hizalama)
      S.yaw += dx * k; if (jiro.on && jiro.off !== null) jiro.off += dx * k; S.pitch = Math.max(-1.4, Math.min(1.4, S.pitch + dy * k)); S.elle = performance.now() + 3500; S.bak = null; hoverRing.visible = false; if (drag.n > 250) hideHelp(); }
  } else if (e.pointerType === 'mouse' && S.arac) { if (S.arac === 'olc') aracGez(e); } else if (e.pointerType === 'mouse') { const k = kanatVur(e), p = !k && floorHit(e); canvas.classList.toggle('tikla', !!k); hoverRing.visible = !!p && !S.path && !S.hop && !S.target; if (p) hoverRing.position.copy(p).y += 0.02; }
});
const up = (e, go) => { canvas.classList.remove('drag'); fingers.delete(e.pointerId); if (go && drag && drag.n <= drag.slop) { if (S.arac === 'olc') olcTikla(e); else if (S.arac === 'incele') incele(e); else if (S.arac === 'not' && N.yerles) notKoy(e); else { const k = !S.arac && kanatVur(e), p = !k && floorHit(e); if (k) kanatTikla(k); else if (p) goTo(p); } } drag = null; };
canvas.addEventListener('pointerup', (e) => up(e, true)); canvas.addEventListener('pointercancel', (e) => up(e, false)); canvas.addEventListener('pointerleave', () => { hoverRing.visible = false; });
function zoom(f) { camera.fov = Math.max(28, Math.min(FOVB, camera.fov * f)); camera.updateProjectionMatrix(); fovYaz(); }
// ---- görüş açısı: kişi bir kez seçer, bu cihazda hatırlanır. Dikey açı saklanır, ekranın uzun kenarının açısı yazılır
const FOVB = 95, FV = { v: FOV }; try { const f = +localStorage.getItem('tur-fov'); if (f >= 40 && f <= FOVB) FV.v = f; } catch { /* kayıt kapalı */ }
function fovYaz() { const a = camera.aspect, u = a > 1 ? 2 * Math.atan(Math.tan(camera.fov * RAD / 2) * a) / RAD : camera.fov, t = Math.round(u) + '°'; for (const b of document.querySelectorAll('.fovT')) if (b.textContent !== t) b.textContent = t; if (document.activeElement !== $('fovKay')) $('fovKay').value = camera.fov; }
function fovSec(v) { FV.v = v; camera.fov = v; camera.updateProjectionMatrix(); fovYaz(); N.t = 0; try { localStorage.setItem('tur-fov', v); } catch { /* seçim yalnız bu açılışta geçerli olur */ } }
$('fovKay').oninput = (e) => fovSec(+e.target.value); $('fovSifir').onclick = () => { fovSec(FOV); $('fovKay').value = FOV; }; $('fovBtn').onclick = () => { closeCards(); show('fov', 'fovBtn', true); fovYaz(); }; $('fovKap').onclick = () => show('fov', 'fovBtn', false);
canvas.addEventListener('wheel', (e) => { e.preventDefault(); if (S.on && !K3) zoom(Math.exp(e.deltaY * 0.0008)); }, { passive: false });
addEventListener('keydown', (e) => {
  if (!S.on || /^(INPUT|TEXTAREA)$/.test(e.target.tagName) || e.ctrlKey || e.metaKey || e.altKey) return;
  if (K3 && !K3.cik && !['Escape', 'KeyM', 'KeyL', 'KeyT'].includes(e.code)) { const x = (e.code === 'ArrowRight') - (e.code === 'ArrowLeft'), y = (e.code === 'ArrowDown') - (e.code === 'ArrowUp'), h = K3.h, u = h.uz * 0.08; if (x || y) { e.preventDefault(); h.x += (Math.cos(h.az) * x + Math.sin(h.az) * y) * u; h.z += (-Math.sin(h.az) * x + Math.cos(h.az) * y) * u; uc3Tut(0, 0, 0, 0); } return; }
  if (e.code === 'Escape') { closeCards(); closePlan(); if (S.arac) setArac(null); } else if (e.code === 'KeyI') setArac('incele'); else if (e.code === 'KeyO') setArac('olc'); else if (e.code === 'KeyN') setArac('not'); else if (e.code === 'KeyT') setStr(!S.str); else if (e.code === 'Space') { if (e.target.closest?.('button:focus-visible')) return; e.preventDefault(); if (!e.repeat) setFly(!S.fly); } else if (e.code === 'KeyM') togglePlan(); else if (e.code === 'KeyL') togglePlaces(); else { S.keys.add(e.code); if (e.code.startsWith('Arrow')) e.preventDefault(); }
});
addEventListener('click', (e) => { if (e.detail && document.activeElement?.tagName === 'BUTTON') document.activeElement.blur(); });
$('flyBtn').onclick = () => setFly(!S.fly);
for (const b of document.querySelectorAll('#flyPad [data-tus]')) { const k = b.dataset.tus, birak = () => S.keys.delete(k); b.onpointerdown = (e) => { e.preventDefault(); b.setPointerCapture(e.pointerId); S.keys.add(k); }; b.onpointerup = b.onpointercancel = b.onlostpointercapture = birak; b.oncontextmenu = (e) => e.preventDefault(); }
// ---------- dokunmatik: köşedeki yön kolu; öteki parmak etrafa bakar ----------
const dokunmatik = () => { document.body.classList.add('dokun'); };
if (matchMedia('(pointer:coarse)').matches) dokunmatik(); else addEventListener('pointerdown', (e) => { if (e.pointerType === 'touch') dokunmatik(); }, true);
{
  const kol = $('kol'), top = $('kolTop'); let id = null;
  const it = (e) => { const b = kol.getBoundingClientRect(), R = b.width / 2, x = e.clientX - b.left - R, y = e.clientY - b.top - R, m = Math.hypot(x, y), u = R * 0.62, g = Math.min(1, m / u), q = m > u ? u / m : 1; top.style.transform = `translate(${x * q}px,${y * q}px)`; const a = Math.max(0, (g - 0.14) / 0.86); S.kol = a > 0 ? { x: x / m, y: -y / m, g: Math.max(0.2, a) } : null; kol.classList.toggle('kos', a > 0.96); };
  const birak = (e) => { if (e && e.pointerId !== id) return; id = null; S.kol = null; top.style.transform = ''; kol.classList.remove('tut', 'kos'); };
  kol.addEventListener('pointerdown', (e) => { if (!S.on || id !== null) return; e.preventDefault(); id = e.pointerId; kol.setPointerCapture(id); kol.classList.add('tut'); it(e); });
  kol.addEventListener('pointermove', (e) => { if (e.pointerId === id) it(e); }); for (const n of ['pointerup', 'pointercancel', 'lostpointercapture']) kol.addEventListener(n, birak);
  kol.oncontextmenu = (e) => e.preventDefault(); addEventListener('blur', () => birak()); document.addEventListener('visibilitychange', () => birak());
}
addEventListener('keyup', (e) => S.keys.delete(e.code)); addEventListener('blur', () => S.keys.clear());

// ---------- mekânlar ----------
const stops = () => S.site.durak, katAd = (k) => (S.site.kat.find((x) => x[0] === k) || [0, 'Dış mekân'])[1], two = (n) => String(n).padStart(2, '0');
const alanYaz = (m) => (m > 0 ? `${m.toLocaleString(yerel(), { maximumFractionDigits: m < 1000 ? 1 : 0 })} m²` : ''), alanEl = (m) => (m > 0 ? [el('span', 'alan', alanYaz(m))] : []), durakM = (d) => S.site.oda[d.r]?.m;   // mahal alanı Revit'ten
function place(d) { if (K3) uc3Kapat(hold); stopGo(); S.son = null; if (kes) kesKapat(false); S.bak = null; S.hop = S.land = null; S.pos.copy(toThree(d.p[0], d.p[1], d.p[2] + EYE + 0.06)); eyeY = S.pos.y; S.vel.set(0, 0, 0); S.yaw = d.a - Math.PI / 2; S.pitch = d.e || -0.03; camera.fov = FV.v; camera.updateProjectionMatrix(); fovYaz(); S.safe = d; }
function goStop(i, fade = true) {
  const n = stops().length; S.stop = (i + n) % n; const d = stops()[S.stop];
  const go = () => { place(d); where(true, S.stop); step(0.001); camera.updateMatrixWorld(); expose(1); }; if (!fade) return go();
  $('fade').classList.add('on'); setTimeout(() => { go(); $('fade').classList.remove('on'); }, 240);
}
// planın katı: göz hangi kat döşemesinin üstündeyse o; duvardan ya da boşluktan geçerken titremez. Bina dışında null
let katK = null;
function planKati(x = S.pos.x, y = -S.pos.z, h = S.pos.y) {
  katK ||= S.site.kat.map(([k, , z]) => { const b = [1e9, 1e9, -1e9, -1e9]; for (const r of S.site.oda) if (r.k === k) for (const [x, y] of r.o) { b[0] = Math.min(b[0], x); b[1] = Math.min(b[1], y); b[2] = Math.max(b[2], x); b[3] = Math.max(b[3], y); } return { k, z, b }; }).concat(stops().filter((d) => d.kutu).map((d) => ({ k: d.pk, z: d.p[2], b: d.kutu })));   // avlu kendi katının planında
  let en = null; for (const q of katK) { const [a, b, c, d] = q.b; if (x > a - 0.6 && x < c + 0.6 && y > b - 0.6 && y < d + 0.6 && h > q.z + (S.plk === q.k ? -0.1 : 0.2) && (!en || q.z > en.z)) en = q; } const zk = S.site.kat.find((q) => q[0] === '030')[2]; if (en && en.z < zk - 1 && h > zk + 0.3) return null; return en?.k ?? null;   // bodrum planı zeminden geniştir: bina dibinde, dışarıda duran kişi bodrumda sayılmaz
}
function planIzle(onceki) {                         // açık plan kat değişince kendiliğinden değişir; elle seçilen sekmeye kat değişene dek dokunmaz
  if (S.plk === onceki || $('plan').hidden || S.yerSec || S.pk === S.plk) return; const m = PZ.z > 1 ? PZ.s * PZ.z : 0; S.pk = S.plk; openPlan(); if (m) { PZ.z = Math.max(1, m / PZ.s); PZ.x = S.pos.x; PZ.y = -S.pos.z; drawPlan(); }
}
function where(force, at) {
  const x = S.pos.x, y = -S.pos.z, z = S.pos.y - EYE; let room = null, kat = null, best = 1e9;
  for (const [k, , kz] of S.site.kat) { const dz = z - kz; if (dz < -0.7 || dz > 13) continue; for (const r of S.site.oda) if (r.k === k && dz < best - 0.01 && r.o.length && inPoly(x, y, r.o)) { room = r; kat = k; best = dz; } if (kat === k) { const small = S.site.oda.find((r) => r.k === k && r.m < 1500 && r.o.length && inPoly(x, y, r.o)); if (small) room = small; } }
  if (best > 3.9 && room && room.m < 1500) room = null;
  const ust = room && S.site.kat.filter((q) => q[2] > S.site.kat.find((v) => v[0] === kat)[2] && z > q[2] - 0.35).sort((a, b) => b[2] - a[2])[0];   // üst katta, mahal çizgisinin dışındaki pencere nişinde alt katın adı yazmasın
  if (ust) { const uk = ust[0], eski = kat; let bd = 3; room = null; kat = null; for (const r of S.site.oda) if (r.k === uk) r.o.forEach(([a, b], i) => { const [c, d] = r.o[(i + 1) % r.o.length], t = Math.max(0, Math.min(1, ((x - a) * (c - a) + (y - b) * (d - b)) / ((c - a) ** 2 + (d - b) ** 2 || 1))), q = Math.hypot(a + (c - a) * t - x, b + (d - b) * t - y); if (q < bd) { bd = q; room = r; kat = uk; } }); if (!room) kat = eski; }
  const du = stops()[S.stop]; if (du?.r >= 0 && Math.hypot(du.p[0] - x, du.p[1] - y, du.p[2] - z) < 0.35) { room = S.site.oda[du.r]; kat = du.k; }   // durak mahal sınırındaysa yazı komşuya kaymasın
  if (!room) { const m = S.site.mer?.find((m) => x > m.b[0] && x < m.b[2] && y > m.b[1] && y < m.b[3] && z > m.b[4] && z < m.b[5]); if (m) { room = m.r ||= { ad: m.ad, no: '', k: '030', m: 0, o: [] }; kat = planKati() || '030'; } }   // merdiven mahal değildir; adı dış mekâna kaymasın
  let yer = -1; if (!room) { let bd = 25; stops().forEach((d, i) => { if (d.k !== 'dis') return; if (d.kutu) { const [a, b, c, e] = d.kutu; if (Math.abs(z - d.p[2]) < 2.5 && x > a && x < c && y > b && y < e) { bd = -1; yer = i; } } else { const q = Math.hypot(d.p[0] - x, d.p[1] - y, d.p[2] - z); if (q < bd) { bd = q; yer = i; } } }); }
  const onceki = S.plk, pk = planKati() || (room ? null : '030'); if (!force && room === S.room && kat === S.kat && yer === S.yer) { if (pk && pk !== S.plk) { S.plk = pk; if ($('plan').hidden || S.pk === pk) ma = 9; else planIzle(onceki); if (!$('plan').hidden) pins(); } return; } S.yer = yer;
  S.room = room; S.kat = kat; const ri = room ? S.site.oda.indexOf(room) : -1; let si = ri >= 0 ? stops().findIndex((d) => d.r === ri) : -1;
  if (si < 0) si = yer;
  if (at != null) si = at; if (si >= 0) S.stop = si; const d = si >= 0 ? stops()[si] : null;
  S.plk = (at == null && pk) || d?.pk || (d?.k === 'dis' ? '030' : kat || '030'); $('wKat').textContent = d ? katAd(d.pk || d.k) : katAd(kat); $('wAd').replaceChildren(d ? d.ad : room ? room.ad : 'Dış mekân', ' ', ...alanEl(d ? durakM(d) : room?.m)); $('wNo').textContent = (d ? d.no : room?.no) || '';   // Revit'teki mahal pozu
  if (d) S.safe = d; if (S.arac === 'not') onayDuz(); if (!$('places').hidden) mark(); if (!$('plan').hidden) { if (S.plk !== S.pk && force) { S.pk = S.plk; openPlan(); } else { planIzle(onceki); ma = 9; pins(); } }
}
const el = (t, c, x) => { const e = document.createElement(t); if (c) e.className = c; if (x != null) e.textContent = x; return e; };
function tabs(box, list, cur, on) { box.replaceChildren(...list.map(([k, a, z]) => { const b = el('button', '', a); if (z != null) b.append(' ', el('small', '', kotY(z) + ' m')); b.dataset.k = k; if (/^$/.test(k)) b.classList.add('ara'); b.setAttribute('aria-pressed', k === cur); b.onclick = () => on(k); return b; })); box.querySelector('[aria-pressed=true]')?.scrollIntoView({ inline: 'nearest', block: 'nearest' }); }
const katlar = () => S.site.kat.slice().sort((a, b) => b[2] - a[2]);                     // üstten alta; düğmede adın altına betonarme döşeme üst kotu (m) yazılır, model seviyesiyle aynı
const katYeni = (t) => t?.replace(/(\d)\. bodrum asma( kat)?/gi, '-$1 Asma Kat').replace(/(\d)\. bodrum( kat)?(?! paket)/gi, '-$1 Bodrum Kat').replace(/(\d)\. ASMA KAT/g, '$1. Asma Kat').replace(/ZEMİN KAT/g, 'Zemin Kat');   // Revit seviyesi ve eski notlardaki kat adı da aynı yazılsın
function listPlaces() {
  const outs = stops().some((d) => d.k === 'dis') ? [['dis', 'Dış mekân']] : [];
  tabs($('placeTabs'), [['', 'Tümü'], ...outs, ...katlar()], S.tab, (k) => { S.tab = k; listPlaces(); });
  $('placeList').replaceChildren(...stops().map((d, i) => [d, i]).filter(([d]) => !S.tab || d.k === S.tab).map(([d, i]) => {
    const li = el('li'), b = el('button', notSinif(d)), s = el('span'), url = S.thumbs?.[i]; let im;
    if (url) { im = el('img'); im.src = url; im.alt = ''; im.loading = 'lazy'; } else im = el('div', 'noimg');
    s.append(...(d.no ? [el('small', '', d.no)] : []), d.ad, ' ', ...alanEl(durakM(d))); b.append(im, s); b.title = d.ad; b.dataset.i = i; b.onclick = () => { closeCards(); goStop(i); }; li.append(b); return li;
  })); mark();
}
function mark() { for (const b of $('placeList').querySelectorAll('button')) b.classList.toggle('here', +b.dataset.i === S.stop); $('placeList').querySelector('.here')?.scrollIntoView({ inline: 'center', block: 'nearest' }); }
$('placeList').addEventListener('wheel', (e) => { if (!e.deltaX) { $('placeList').scrollLeft += e.deltaY; e.preventDefault(); } }, { passive: false });
const show = (id, btn, on) => { $(id).hidden = !on; $(btn).setAttribute('aria-expanded', on); };
function hideHelp() { show('help', 'helpBtn', false); }
function closeCards() { hideHelp(); kanatKart(null); show('places', 'placesBtn', false); show('fov', 'fovBtn', false); }
function togglePlaces() { const on = $('places').hidden; closeCards(); show('places', 'placesBtn', on); if (on) listPlaces(); }
$('placesBtn').onclick = togglePlaces; $('helpBtn').onclick = () => { const on = $('help').hidden; closeCards(); show('help', 'helpBtn', on); };
$('prevBtn').onclick = () => { closeCards(); goStop(S.stop - 1); }; $('nextBtn').onclick = () => { closeCards(); goStop(S.stop + 1); };
$('fullBtn').onclick = () => document.fullscreenElement ? document.exitFullscreen() : document.documentElement.requestFullscreen?.().catch(() => {});
for (const b of document.querySelectorAll('[data-close]')) b.onclick = () => (b.closest('#plan') ? closePlan() : b.closest('.aracK') ? setArac(null) : closeCards());

// ---------- plan ----------
const RENK = [[/WC|Banyo|Lavabo|Çamaşır/i, '#cfe0e2'], [/^Hol|Giriş|Rüzgar|Dinlenme|Mescit/i, '#f1dfc0'], [/Yatakhane/i, '#cddbe6'], [/Çalışma|Kütüphane|Rehber|Tüzder/i, '#dcd6ea'], [/Mutfak|Yemekhane|Çayhane|Kiler|Soğuk/i, '#f3cfb6'], [/Isı|Sistem/i, '#dedbd3']];
function sacakCiz(g, k, V, w, a) { if (!S.site.plan[k].sacak) return; g.lineWidth = w; g.strokeStyle = `rgba(90,72,54,${a})`; strokeSegs(g, k, 'sacak', V); }   // saçak: planın en silik çizgisi, duvarın altında
function segs(k, n) { const [o, c] = S.site.plan[k][n], u = S.plan, a = new Uint16Array(u.buffer.slice(u.byteOffset + o, u.byteOffset + o + c * 8)); return { a, c }; }
function strokeSegs(g, k, n, V, upto = 1, bas = 0) { const { a, c } = segs(k, n), m = Math.floor(c * upto); g.beginPath(); for (let i = Math.floor(c * bas); i < m; i++) { g.moveTo(V.x((a[i] - 3000) * 0.02), V.y((a[c + i] - 3000) * 0.02)); g.lineTo(V.x((a[2 * c + i] - 3000) * 0.02), V.y((a[3 * c + i] - 3000) * 0.02)); } g.stroke(); }
function bounds(k, halls) { let a = 1e9, b = 1e9, c = -1e9, d = -1e9; for (const r of S.site.oda) if (r.k === k && (halls || r.m < 1500)) for (const [x, y] of r.o) { a = Math.min(a, x); b = Math.min(b, y); c = Math.max(c, x); d = Math.max(d, y); } return [a, b, c, d]; }
function fit([a, b, c, d], w, h, pad) { const s = Math.min((w - 2 * pad) / (c - a), (h - 2 * pad) / (d - b)), ox = (w - s * (c - a)) / 2, oy = (h - s * (d - b)) / 2; return { s, x: (X) => ox + (X - a) * s, y: (Y) => oy + (d - Y) * s }; }
function ctxOf(c) { const r = Math.min(devicePixelRatio, 2), w = c.clientWidth, h = c.clientHeight; c.width = w * r; c.height = h * r; const g = c.getContext('2d'); g.setTransform(r, 0, 0, r, 0, 0); g.lineCap = 'round'; return [g, w, h]; }
// zemin kat planının çevresi: bahçe, sert zemin, yol, ağaç (plan.bin içindeki sınıf haritasından bir kez boyanır)
const BAHCE = [null, '#dde5cd', '#dfe0c8', '#e5ded0', '#efe5cf', '#cdcbc7', '#e2dfd9', '#c8c4bc', '#968c7e', '#d9cfbf', '#cdb89c', '#b3c69e', '#c8d9de', '#e0dbd1'];
let bahceC = null;
function bahce(k) {
  const q = S.site.plan[k]?.bahce; if (!q || !S.plan) return null; if (bahceC) return bahceC; const [o, w, h, x0, y0, s] = q, c = document.createElement('canvas'); c.width = w; c.height = h; const g = c.getContext('2d'), d = g.createImageData(w, h), P = new Uint32Array(d.data.buffer), R = BAHCE.map((r) => (r ? (0xff000000 | parseInt(r.slice(5, 7), 16) << 16 | parseInt(r.slice(3, 5), 16) << 8 | parseInt(r.slice(1, 3), 16)) >>> 0 : 0));
  for (let y = 0; y < h; y++) for (let x = 0, i = (h - 1 - y) * w, j = o + y * w; x < w; x++) P[i + x] = R[S.plan[j + x]]; g.putImageData(d, 0, 0); return (bahceC = { c, T: [x0, y0, x0 + w * s, y0 + h * s], B: [-10, -41.5, 35, 6.5] });   // T: haritanın tamamı, B: planda görünen pencere
}
function bahceCiz(g, k, V) {                       // haritanın üstüne bina içi kâğıt rengi; mahaller sonra boyanır
  const b = bahce(k); if (!b) return; const [x0, y0, x1, y1] = b.T, [p0, q0, p1, q1] = b.B; g.save(); g.beginPath(); g.rect(V.x(p0), V.y(q1), V.s * (p1 - p0), V.s * (q1 - q0)); g.clip(); g.imageSmoothingQuality = 'high'; g.drawImage(b.c, V.x(x0), V.y(y1), V.s * (x1 - x0), V.s * (y1 - y0));
  g.lineWidth = Math.max(0.4, Math.min(0.8, V.s * 0.05)); g.strokeStyle = 'rgba(90,72,54,.35)'; if (S.site.plan[k].vaz) strokeSegs(g, k, 'vaz', V); g.restore();
}
let introP = 0, introS = null;
function drawIntro() {                             // yükleme ekranı: zemin kat planı arsanın içinde; yüklendikçe çizilir, dik ekranda 3B plan gibi yan döner
  if (!S.plan || $('intro').classList.contains('gone')) return; const c = $('introCv'), o = `${c.clientWidth} ${c.clientHeight} ${devicePixelRatio}`;
  if (introS?.o !== o) {
    const [g, w, h] = ctxOf(c), H = h - 90, dik = H > w, B = [1e9, 1e9, -1e9, -1e9], { a, c: n } = segs('030', 'vaz'); for (let i = 0; i < 4 * n; i++) { const e = Math.floor(i / n) % 2, x = (a[i] - 3000) * 0.02; if (x < B[e]) B[e] = x; if (x > B[e + 2]) B[e + 2] = x; }
    if (dik) g.transform(0, -1, 1, 0, 0, H); introS = { o, g, V: fit(B, dik ? H : w, dik ? w : H, Math.min(w, h) * 0.05), p: {} };
  }
  const { g, V, p } = introS, ciz = (n, en, renk, u) => { u = Math.max(0, Math.min(1, u)); if (u <= (p[n] || 0)) return; g.lineWidth = en; g.strokeStyle = renk; strokeSegs(g, '030', n, V, u, p[n] || 0); p[n] = u; };
  ciz('vaz', 0.8, 'rgba(196,180,150,.62)', introP * 2); ciz('duvar', 1, 'rgba(255,248,236,.92)', introP * 1.8 - 0.4); ciz('esya', 0.5, 'rgba(214,160,104,.8)', introP * 1.6 - 0.6);
}
let PV = null, planBg = null;
// planın yakınlığı: z = bütün plana göre kat, x/y = kutunun ortasındaki plan noktası (m). Parmak oynarken çizim esnetilir, durunca o yakınlıkta yeniden çizilir
const PZ = { z: 1, x: 0, y: 0, k: '', s: 1, en: 8, B: null, f: new Map(), t: 0, son: 0 };
function planSinir() {
  const F = PZ.F; PZ.z = Math.max(1, Math.min(PZ.en, PZ.z)); if (PZ.z < 1.02) { PZ.z = 1; PZ.x = PZ.ox; PZ.y = PZ.oy; }
  else { PZ.x = Math.max(F[0], Math.min(F[2], PZ.x)); PZ.y = Math.max(F[1], Math.min(F[3], PZ.y)); }
  $('planEks').disabled = PZ.z <= 1; $('planArt').disabled = PZ.z >= PZ.en * 0.999;
}
function planEsnet() {
  planSinir(); const s = PZ.s * PZ.z; $('planKat').style.transform = `translate(${(PV.cx - PZ.x) * s}px,${(PZ.y - PV.cy) * s}px) scale(${s / PV.s})`;
  clearTimeout(PZ.t); PZ.t = setTimeout(planNet, 160);
}
function planNet() { clearTimeout(PZ.t); PZ.t = 0; ma = 9; if (!$('plan').hidden) drawPlan(); }
function planYakin(q, px, py) {                    // px,py: kutuda sabit kalacak nokta
  const w = $('planBox').clientWidth, h = $('planBox').clientHeight, s = PZ.s * PZ.z, X = PZ.x + (px - w / 2) / s, Y = PZ.y - (py - h / 2) / s;
  PZ.z = Math.max(1, Math.min(PZ.en, PZ.z * q)); const n = PZ.s * PZ.z; PZ.x = X - (px - w / 2) / n; PZ.y = Y + (py - h / 2) / n; planEsnet();
}
{
  const box = $('planBox'), f = PZ.f, yer = (e) => { const b = box.getBoundingClientRect(); return { x: e.clientX - b.left, y: e.clientY - b.top }; }; let yol = 0;
  box.addEventListener('pointerdown', (e) => { if (!PV || e.target.closest('button')) return; if (!f.size) yol = 0; f.set(e.pointerId, yer(e)); });
  box.addEventListener('pointermove', (e) => {
    const a = f.get(e.pointerId); if (!a) return; if (e.pointerType === 'mouse' && !e.buttons) { f.delete(e.pointerId); return; } const n = yer(e);
    if (f.size === 1) { yol += Math.hypot(n.x - a.x, n.y - a.y); if (yol < (e.pointerType === 'mouse' ? 5 : 10)) { f.set(e.pointerId, n); return; } const s = PZ.s * PZ.z; if (PZ.z > 1) { PZ.x -= (n.x - a.x) / s; PZ.y += (n.y - a.y) / s; planEsnet(); } }
    else if (f.size === 2) {
      const o = [...f].find(([i]) => i !== e.pointerId)[1], d0 = Math.hypot(a.x - o.x, a.y - o.y), d1 = Math.hypot(n.x - o.x, n.y - o.y), s = PZ.s * PZ.z; yol = 99;
      PZ.x -= (n.x - a.x) / 2 / s; PZ.y += (n.y - a.y) / 2 / s; planYakin(d1 / Math.max(8, d0), (n.x + o.x) / 2, (n.y + o.y) / 2);
    }
    f.set(e.pointerId, n); if (!box.hasPointerCapture(e.pointerId)) try { box.setPointerCapture(e.pointerId); } catch { /* parmak kalkmış olabilir */ }
  });
  const birak = (e) => { if (!f.delete(e.pointerId) || f.size) return; if (yol >= (e.pointerType === 'mouse' ? 5 : 10)) PZ.son = performance.now() + 350; if (PZ.t) planNet(); };
  for (const n of ['pointerup', 'pointercancel']) box.addEventListener(n, birak);
  box.addEventListener('wheel', (e) => { if (!PV) return; e.preventDefault(); const p = yer(e); planYakin(Math.exp(-e.deltaY * (e.ctrlKey ? 0.01 : 0.0016)), p.x, p.y); }, { passive: false });
  const orta = (kat) => () => { if (!PV) return; let q = kat; if (q > 1 && PZ.z === 1 && S.plk === S.pk) { PZ.z = 1.8 * q; PZ.x = S.pos.x; PZ.y = -S.pos.z; q = 1; }   // ilk basış bulunulan yere yakınlaşır
    planYakin(q, box.clientWidth / 2, box.clientHeight / 2); planNet(); }; $('planArt').onclick = orta(1.8); $('planEks').onclick = orta(1 / 1.8);
}
function drawPlan() {
  if (K3 && !K3.cik) { uc3Kat(S.pk); return; }
  const k = S.pk, box = $('planBox'), big = $('plan').classList.contains('big'), B = bounds(k, k === '010' || k === '020' || big), avlu = stops().filter((d) => d.kutu && d.pk === k);
  for (const { kutu: [a, b, c, e] } of avlu) { B[0] = Math.min(B[0], a); B[1] = Math.min(B[1], b); B[2] = Math.max(B[2], c); B[3] = Math.max(B[3], e); }
  const bh = bahce(k); if (bh) for (const i of [0, 1]) { B[i] = Math.min(B[i], bh.B[i]); B[i + 2] = Math.max(B[i + 2], bh.B[i + 2]); } const sk = S.site.plan[k].sk; if (sk) { B[0] = Math.min(B[0], sk[0]); B[1] = Math.min(B[1], sk[1]); B[2] = Math.max(B[2], sk[2]); B[3] = Math.max(B[3], sk[3]); }
  $('plan').classList.toggle('yersec', !!S.yerSec); if (innerWidth <= 900) box.style.height = Math.round(innerHeight * (big || S.yerSec ? 0.58 : 0.44)) + 'px';
  else if (!big) box.style.height = Math.max(230, Math.min(innerHeight * (bh ? 0.52 : 0.44), box.clientWidth * (B[3] - B[1]) / (B[2] - B[0]) + 30)) + 'px'; else box.style.height = Math.max(230, Math.min(innerHeight * 0.62, box.clientWidth * (B[3] - B[1]) / (B[2] - B[0]) + 32)) + 'px';   // büyük: çizim paneli doldurur
  const [g, w, h] = ctxOf($('planCv')); PV = fit(B, w, h, 16); PZ.s = PV.s; PZ.en = Math.max(4, 30 / PV.s); PZ.ox = (B[0] + B[2]) / 2; PZ.oy = (B[1] + B[3]) / 2; const H = bounds(k, true); PZ.F = [Math.min(B[0], H[0]), Math.min(B[1], H[1]), Math.max(B[2], H[2]), Math.max(B[3], H[3])];
  if (PZ.k !== k) { PZ.k = k; PZ.z = 1; } planSinir(); { const s = PZ.s * PZ.z, { x, y } = PZ; PV = { s, cx: x, cy: y, x: (X) => w / 2 + (X - x) * s, y: (Y) => h / 2 + (y - Y) * s }; } $('planKat').style.transform = ''; bahceCiz(g, k, PV);
  for (const d of avlu) { const [a, b, c, e] = d.kutu; g.fillStyle = '#e6dfd1'; g.fillRect(PV.x(a), PV.y(e), PV.s * (c - a), PV.s * (e - b)); }
  for (const r of S.site.oda) if (r.k === k && r.o.length) { g.beginPath(); r.o.forEach(([x, y], i) => (i ? g.lineTo(PV.x(x), PV.y(y)) : g.moveTo(PV.x(x), PV.y(y)))); g.closePath(); g.fillStyle = r.m > 1500 ? '#efeae0' : (RENK.find((q) => q[0].test(r.ad)) || [0, '#dfe7d3'])[1]; g.fill(); }
  sacakCiz(g, k, PV, Math.max(0.5, Math.min(0.8, PV.s * 0.05)), 0.38); g.lineWidth = Math.min(0.7, PV.s * 0.04); g.strokeStyle = 'rgba(90,72,54,.6)'; strokeSegs(g, k, 'esya', PV); g.lineWidth = Math.max(0.7, Math.min(1.5, PV.s * 0.09)); g.strokeStyle = '#2a231c'; strokeSegs(g, k, 'duvar', PV);
  g.fillStyle = '#2a231c'; g.textAlign = 'center'; for (const d of avlu) { const dar = d.kutu[2] - d.kutu[0] < 45, ad = ceviri(d.ad), t = dar ? (DIL.k === 'en' ? ad.replace(/ (?=\S+$)/, '\n').split('\n') : ad.split(/(?<=\.\s\S+) /)) : [ad]; g.font = `600 ${big ? 15 : 11}px "Segoe UI",system-ui,sans-serif`; t.forEach((q, i) => g.fillText(q, PV.x(dar ? (d.kutu[0] + d.kutu[2]) / 2 : d.et[0]), PV.y(d.et[1]) + (i - (t.length - 1) / 2) * (big ? 17 : 13))); }
  planBg = g.getImageData(0, 0, $('planCv').width, $('planCv').height); pins();
}
function pins() {
  if (!PV) return; const list = stops().map((d, i) => [d, i]).filter(([d]) => (d.pk || (d.k === 'dis' ? '030' : d.k)) === S.pk), here = (i) => i === S.stop && S.plk === S.pk;
  // onaylı mekân yeşil nokta, not kendi yerinde numaralı iğne; noktaya dokunma kesilmez, iğneye dokununca not açılır
  const yesil = !N.yetki ? [] : tumYer().filter((d) => (d.pk || (d.k === 'dis' ? '030' : d.k)) === S.pk && onayli(durakNo(d))).map((d) => { const c = S.site.oda[d.r]?.p || d.et || d.p, b = el('i', 'onayli'); b.style.left = PV.x(c[0]) + 'px'; b.style.top = PV.y(c[1]) + 'px'; return b; });
  const igneler = N.igne.filter((x) => x.k === S.pk && !x.taslak).map((x) => { const b = x.b.cloneNode(true); b.hidden = false; b.style.transform = ''; b.style.left = PV.x(x.p.x) + 'px'; b.style.top = PV.y(-x.p.z) + 'px'; b.onclick = () => { closePlan(); if (S.arac !== 'not') setArac('not'); notOku(x.id, true); }; return b; });
  $('planPins').replaceChildren(...yesil, ...igneler);
  $('planList').replaceChildren(...list.map(([d, i]) => { const li = el('li'), b = el('button', (here(i) ? 'here ' : '') + notSinif(d)); const ad = el('span', '', d.ad + ' '); ad.append(...alanEl(durakM(d))); b.append(el('b', d.no ? '' : 'yok', d.no || ''), ad); b.onclick = () => goStop(i); li.append(b); return li; }));
}
let mx = 0, my = 0, ma = 9;
function me() {                                    // bulunulan yer ve bakış konisi
  if (!planBg || $('plan').hidden || (S.pos.x === mx && S.pos.z === my && S.yaw === ma)) return; mx = S.pos.x; my = S.pos.z; ma = S.yaw;
  const g = $('planCv').getContext('2d'); g.putImageData(planBg, 0, 0); if (S.plk !== S.pk) return;
  const x = PV.x(mx), y = PV.y(-my), a = -S.yaw - Math.PI / 2, R = 46, q = g.createRadialGradient(x, y, 2, x, y, R); q.addColorStop(0, 'rgba(178,86,31,.75)'); q.addColorStop(1, 'rgba(178,86,31,0)');
  g.fillStyle = q; g.beginPath(); g.moveTo(x, y); g.arc(x, y, R, a - 0.55, a + 0.55); g.fill(); g.fillStyle = '#b2561f'; g.strokeStyle = '#fff'; g.lineWidth = 2; g.beginPath(); g.arc(x, y, 5, 0, 7); g.fill(); g.stroke();
}
// ---------- küçük harita: bulunulan yer ortada, koni bakılan yön ----------
const mini = { m: new Map(), x: 0, z: 0, a: 9, k: '', w: 0, n: 0 };
function miniPlan(k) {                             // katın planını bir kez çiz, sonra kaydır
  let c = mini.m.get(k); if (c) return c; const B = bounds(k, true), s = 6, avlu = stops().filter((d) => d.kutu && d.pk === k);
  for (const { kutu: [a, b, x, y] } of avlu) { B[0] = Math.min(B[0], a); B[1] = Math.min(B[1], b); B[2] = Math.max(B[2], x); B[3] = Math.max(B[3], y); }
  const bh = bahce(k); if (bh) for (const i of [0, 1]) { B[i] = Math.min(B[i], bh.B[i] + 4); B[i + 2] = Math.max(B[i + 2], bh.B[i + 2] - 4); } B[0] -= 4; B[1] -= 4; B[2] += 4; B[3] += 4; const cv = document.createElement('canvas'); cv.width = (B[2] - B[0]) * s; cv.height = (B[3] - B[1]) * s; const g = cv.getContext('2d'), V = { s, x: (X) => (X - B[0]) * s, y: (Y) => (B[3] - Y) * s }; bahceCiz(g, k, V);
  for (const d of avlu) { const [a, b, x, y] = d.kutu; g.fillStyle = '#e6dfd1'; g.fillRect(V.x(a), V.y(y), s * (x - a), s * (y - b)); }
  for (const o of S.site.oda) if (o.k === k && o.o.length) { g.beginPath(); o.o.forEach(([x, y], i) => (i ? g.lineTo(V.x(x), V.y(y)) : g.moveTo(V.x(x), V.y(y)))); g.closePath(); g.fillStyle = o.m > 1500 ? '#efeae0' : (RENK.find((q) => q[0].test(o.ad)) || [0, '#dfe7d3'])[1]; g.fill(); }
  sacakCiz(g, k, V, 0.8, 0.4); g.lineWidth = 0.6; g.strokeStyle = 'rgba(90,72,54,.45)'; strokeSegs(g, k, 'esya', V); g.lineWidth = 1.6; g.strokeStyle = '#2a231c'; strokeSegs(g, k, 'duvar', V);
  c = { cv, V }; if (mini.m.size > 1) mini.m.delete(mini.m.keys().next().value); mini.m.set(k, c); return c;
}
function miniCiz() {
  const b = $('mini'), k = S.plk || '030', w = b.clientWidth; if (!w || !S.plan || (S.pos.x === mini.x && S.pos.z === mini.z && S.yaw === mini.a && k === mini.k && w === mini.w && N.sur === mini.n)) return;
  Object.assign(mini, { x: S.pos.x, z: S.pos.z, a: S.yaw, k, w, n: N.sur }); const { cv, V } = miniPlan(k), [g, W] = ctxOf($('miniCv')), m = k === '010' || k === '020' || S.kat == null ? 64 : 40, q = W / m, c = W / 2;
  g.fillStyle = '#f6f1e7'; g.fillRect(0, 0, W, W); g.drawImage(cv, c - V.x(S.pos.x) * q / V.s, c - V.y(-S.pos.z) * q / V.s, cv.width * q / V.s, cv.height * q / V.s);
  const a = -S.yaw - Math.PI / 2, R = W * 0.44, f = g.createRadialGradient(c, c, 2, c, c, R); f.addColorStop(0, 'rgba(178,86,31,.7)'); f.addColorStop(1, 'rgba(178,86,31,0)');
  g.fillStyle = f; g.beginPath(); g.moveTo(c, c); g.arc(c, c, R, a - 0.55, a + 0.55); g.fill(); g.fillStyle = '#b2561f'; g.strokeStyle = '#fff'; g.lineWidth = 2; g.beginPath(); g.arc(c, c, 5.5, 0, 7); g.fill(); g.stroke();
  g.strokeStyle = '#fff'; g.lineWidth = 1.5; for (const x of N.igne) if (x.k === k && !x.taslak) { g.fillStyle = x.bit ? '#2e7d4f' : '#1463b8'; g.beginPath(); g.arc(c + (V.x(x.p.x) - V.x(S.pos.x)) * q / V.s, c + (V.y(-x.p.z) - V.y(-S.pos.z)) * q / V.s, 5, 0, 7); g.fill(); g.stroke(); }
}
$('mini').onclick = () => { closeCards(); S.pk = S.plk || '030'; openPlan(); };
function openPlan() { if ($('plan').hidden) PZ.k = ''; show('plan', 'planBtn', true); tabs($('planTabs'), katlar(), S.pk, (k) => { S.pk = k; openPlan(); }); ma = 9; drawPlan(); }
function closePlan() { if (K3 && !K3.cik) uc3Kapat(); show('plan', 'planBtn', false); if (S.yerSec) { S.yerSec = false; if (!jiro.on) sahaKapat(); } }
function togglePlan() { if ($('plan').hidden) { S.pk = S.plk || '030'; openPlan(); } else closePlan(); }
$('planBtn').onclick = togglePlan; $('bigBtn').onclick = () => { $('plan').classList.toggle('big'); PZ.k = ''; openPlan(); };

// ---------- araçlar: yalnız düğmesine basılınca çalışır. İncele (parça bilgisi, kesit) ve Ölç (mesafe, kot) ----------
const katman = new THREE.Group(); scene.add(katman); const olcu = new THREE.Group(); scene.add(olcu);
const cizgiM = new THREE.LineBasicMaterial({ color: 0xff8a3c, depthTest: false, transparent: true, toneMapped: false }), inceM = new THREE.LineDashedMaterial({ color: 0xffffff, depthTest: false, transparent: true, opacity: 0.8, dashSize: 0.08, gapSize: 0.06, toneMapped: false });
const noktaM = new THREE.MeshBasicMaterial({ color: 0xff8a3c, depthTest: false, transparent: true, toneMapped: false }), secM = new THREE.MeshBasicMaterial({ color: 0xff8a3c, transparent: true, opacity: 0.3, depthWrite: false, side: THREE.DoubleSide, toneMapped: false, polygonOffset: true, polygonOffsetFactor: -2, polygonOffsetUnits: -2 }), kenarM = new THREE.LineBasicMaterial({ color: 0xff8a3c, toneMapped: false });
const noktaG = new THREE.SphereGeometry(1, 16, 12), kP = new THREE.Plane(), imlec = new THREE.Mesh(noktaG, noktaM); imlec.visible = false; imlec.renderOrder = 12; scene.add(imlec);
let oge = null, ogeP = null, etiket = [], ilkNokta = null, onIz = null, secili = null, kes = null, araT = 0;
function ogeYukle() { return ogeP ||= load('oge.bin', 'json').then((o) => {
  let a = 0; o.el[0] = o.el[0].map((v) => (a += v)); for (const n of ['yapi', 'celik']) o[n] = o[n].map((r) => { let e = 0; const E = [], son = []; let t = 0; for (let i = 0; i < r.length; i += 2) { e += r[i]; t += r[i + 1]; E.push(e); son.push(t); } return { E, son }; });
  return (oge = o);
}).catch((e) => { ogeP = null; throw e; }); }
// ışın – üçgen: çizilen her şeyin içinden, görünür en yakın yüzey (kesilen taraf ve gizlenen mimari atlanır)
const O = new THREE.Vector3(), Y = new THREE.Vector3(), iM = new THREE.Matrix4(), sp = new THREE.Sphere();
function ucgen(P, I, o, d, max, kabul) {
  let en = max, tr = -1; const n = I.length, ox = o.x, oy = o.y, oz = o.z, dx = d.x, dy = d.y, dz = d.z;
  for (let i = 0; i < n; i += 3) {
    const a = I[i] * 3, b = I[i + 1] * 3, c = I[i + 2] * 3, ax = P[a], ay = P[a + 1], az = P[a + 2], ex = P[b] - ax, ey = P[b + 1] - ay, ez = P[b + 2] - az, fx = P[c] - ax, fy = P[c + 1] - ay, fz = P[c + 2] - az;
    const px = dy * fz - dz * fy, py = dz * fx - dx * fz, pz = dx * fy - dy * fx, det = ex * px + ey * py + ez * pz; if (det > -1e-12 && det < 1e-12) continue;
    const k = 1 / det, tx = ox - ax, ty = oy - ay, tz = oz - az, u = (tx * px + ty * py + tz * pz) * k; if (u < 0 || u > 1) continue;
    const qx = ty * ez - tz * ey, qy = tz * ex - tx * ez, qz = tx * ey - ty * ex, v = (dx * qx + dy * qy + dz * qz) * k; if (v < 0 || u + v > 1) continue;
    const t = (fx * qx + fy * qy + fz * qz) * k; if (t > 1e-4 && t < en && kabul(t)) { en = t; tr = i; }
  }
  return tr < 0 ? null : { t: en, i: tr };
}
function vur(e) {
  ndc.set(e.clientX / innerWidth * 2 - 1, 1 - e.clientY / innerHeight * 2); ray.setFromCamera(ndc, camera); const o = ray.ray.origin, d = ray.ray.direction; let en = 400, h = null;
  const pd = kes ? kP.normal.dot(d) : 0, p0 = kes ? kP.distanceToPoint(o) : 0, kabul = (s) => kes ? (t) => p0 + pd * t * s > -1e-4 : () => true, dunya = kabul(1);
  for (const m of sabit) { if (!m.visible) continue; const g = m.geometry; sp.copy(g.boundingSphere); O.copy(sp.center).sub(o); const b = O.dot(d), q = O.lengthSq() - b * b; if (q > sp.radius ** 2 || b < -sp.radius || b - sp.radius > en) continue; const r = ucgen(g.attributes.position.array, g.index.array, o, d, en, dunya); if (r) { en = r.t; h = { m, i: r.i, g }; } }
  for (const f of fams) {
    if (S.str && !f.tas) continue; const c = f.c;
    for (let i = 0; i < f.n; i++) {
      const x = c[i * 4] - o.x, y = c[i * 4 + 1] - o.y, z = c[i * 4 + 2] - o.z, R = c[i * 4 + 3], b = x * d.x + y * d.y + z * d.z; if (b < -R || b - R > en || x * x + y * y + z * z - b * b > R * R) continue;
      iM.fromArray(f.m, i * 16).invert(); O.copy(o).applyMatrix4(iM); Y.copy(d).transformDirection(iM); const k = v1.copy(d).applyMatrix3(new THREE.Matrix3().setFromMatrix4(iM)).length(), kb = kabul(1 / k);
      for (const w of f.L[0].ms) { const g = w.geometry, r = ucgen(g.attributes.position.array, g.index.array, O, Y, en * k, kb); if (r) { en = r.t / k; h = { f, n: i, w, i: r.i, g }; } }
    }
  }
  const kv = kes && kesVur(o, d, en); if (kv) return kv; if (!h) return null; const P = h.g.attributes.position.array, I = h.g.index.array; h.kose = [0, 1, 2].map((q) => new THREE.Vector3().fromArray(P, I[h.i + q] * 3)); if (h.f) { iM.fromArray(h.f.m, h.n * 16); h.kose.forEach((q) => q.applyMatrix4(iM)); }
  h.p = o.clone().addScaledVector(d, en); h.t = en; h.nor = new THREE.Triangle(...h.kose).getNormal(new THREE.Vector3()); if (h.nor.dot(d) > 0) h.nor.negate(); h.mal = h.f ? h.w.userData.m : h.m.userData.m; return h;
}
const ekran = (p) => { v2.copy(p).project(camera); return v2.z < 1 ? [(v2.x + 1) / 2 * innerWidth, (1 - v2.y) / 2 * innerHeight] : null; };
function yapis(h, e) { let en = 13, r = null; for (const k of h.kose) { if (kes && kP.distanceToPoint(k) < -1e-3) continue; const q = ekran(k); if (!q) continue; const d = Math.hypot(q[0] - e.clientX, q[1] - e.clientY); if (d < en) { en = d; r = k; } } return r; }
const santim = (v) => Math.abs(v * 100).toLocaleString(yerel(), { maximumFractionDigits: 1 }), kotY = (v) => (Math.abs(v) < 0.0005 ? '±' : v < 0 ? '−' : '+') + Math.abs(v).toLocaleString(yerel(), { minimumFractionDigits: 2, maximumFractionDigits: 3 });   // ikisi de metre alır; uzunluk cm, kot m yazılır
// ---- etiketler ve çizgiler
function yazi(p, html, sinif = '') { const b = el('div', 'etk ' + sinif); b.innerHTML = html; $('etkler').append(b); const r = { p: p.clone(), b }; etiket.push(r); return r; }
function etiketler() {
  for (const { p, b } of etiket) { const q = ekran(p); b.hidden = !q; if (q) b.style.transform = `translate(${q[0].toFixed(1)}px,${q[1].toFixed(1)}px)`; }
  for (const g of [imlec, ...olcu.children]) if (g.isMesh) g.scale.setScalar(Math.max(0.004, g.position.distanceTo(camera.position) * 0.0055 * camera.fov / FOV));
}
function nokta(p, g = olcu) { const m = new THREE.Mesh(noktaG, noktaM); m.position.copy(p); m.renderOrder = 12; g.add(m); return m; }
function cizgi(a, b, mat, g = olcu) { const l = new THREE.Line(new THREE.BufferGeometry().setFromPoints([a, b]), mat); if (mat === inceM) l.computeLineDistances(); l.renderOrder = 11; l.frustumCulled = false; g.add(l); return l; }
function mesafeYaz(a, b) { const y = Math.hypot(a.x - b.x, a.z - b.z), z = b.y - a.y; return `<b>${santim(a.distanceTo(b))} cm</b>` + (y > 0.005 && Math.abs(z) > 0.005 ? `<i>yatay ${santim(y)} · düşey ${santim(z)}</i>` : ''); }
function onIzSil() { if (onIz) { olcu.remove(onIz.l); onIz.l.geometry.dispose(); onIz.e.b.remove(); etiket = etiket.filter((x) => x !== onIz.e); onIz = null; } }
function olcuSil() { onIzSil(); ilkNokta = null; imlec.visible = false; olcu.children.slice().forEach((m) => { olcu.remove(m); if (m.geometry !== noktaG) m.geometry.dispose(); }); etiket.forEach((x) => x.b.remove()); etiket = []; }
function olcTikla(e) {
  const h = vur(e); if (!h) return; const p = (yapis(h, e) || h.p).clone();
  if (S.olc === 'kot') { nokta(p); const k = S.kot || oge?.kot; yazi(p, `<span><em>Project Base Point</em><b>${kotY(p.y - (k?.pbp || 0))} m</b></span>` + (k?.sp != null ? `<span><em>Survey Point</em><b>${kotY(p.y - k.sp)} m</b></span>` : ''), 'kot'); olcYardim(); return; }
  if (!ilkNokta) { ilkNokta = p; nokta(p); $('olc').classList.remove('bildi'); $('olcYazi').textContent = 'İkinci noktaya tıklayın'; return; }
  onIzSil(); const a = ilkNokta; ilkNokta = null; if (a.distanceTo(p) < 0.002) return; nokta(p); cizgi(a, p, cizgiM); const c = new THREE.Vector3(p.x, a.y, p.z); if (Math.abs(p.y - a.y) > 0.005 && Math.hypot(p.x - a.x, p.z - a.z) > 0.005) { cizgi(a, c, inceM); cizgi(c, p, inceM); }
  yazi(a.clone().lerp(p, 0.5), mesafeYaz(a, p)); olcYardim();
}
function aracGez(e) {
  const t = performance.now(); if (t - araT < 45) return; const h = vur(e); araT = performance.now(); if (S.arac !== 'olc') { imlec.visible = false; return; }
  if (!h) { imlec.visible = false; return; } const y = yapis(h, e), p = y || h.p; imlec.position.copy(p); imlec.visible = true; imlec.material = y ? noktaB : noktaM;
  if (S.olc === 'mesafe' && ilkNokta) { onIzSil(); onIz = { l: cizgi(ilkNokta, p, cizgiM), e: yazi(ilkNokta.clone().lerp(p, 0.5), mesafeYaz(ilkNokta, p)) }; }
}
const noktaB = noktaM.clone(); noktaB.color.set(0x4cc3ff);
function olcYardim() { $('olc').classList.toggle('bildi', etiket.length > 0); $('olcYazi').textContent = S.olc === 'kot' ? 'Kotunu görmek istediğiniz noktaya tıklayın' : 'İki noktaya tıklayın; köşelere kendiliğinden yapışır'; }
function olcSec(k) { S.olc = k; onIzSil(); ilkNokta = null; for (const b of document.querySelectorAll('[data-olc]')) b.setAttribute('aria-pressed', b.dataset.olc === k); olcYardim(); if (k === 'kot') ogeYukle().catch(() => {}); }
// ---- parça seçimi
function parcaNo(h) { if (!oge) return -1; if (h.no !== undefined) return h.no; if (h.f) return oge.aile[h.f.no[0]]?.[h.f.no[1]]?.[h.n] ?? -1; const r = oge[h.m.userData.pk][h.m.userData.no], t = h.i / 3; let a = 0, b = r.son.length - 1; while (a < b) { const m = (a + b) >> 1; r.son[m] > t ? (b = m) : (a = m + 1); } return r.E[a]; }
function secimSil() { katman.children.slice().forEach((m) => { katman.remove(m); m.geometry.dispose(); }); secili = null; kesSec(); $('incele').classList.remove('dolu'); }
function parcaCiz(no) {                             // elemanın bütün parçalarını topla: vurgulama ve ölçü için
  const kutu = new THREE.Box3(); let tri = 0; const ekle = (P, I, M) => { const g = new THREE.BufferGeometry(), p = new Float32Array(I.length * 3); for (let i = 0; i < I.length; i++) { v1.fromArray(P, I[i] * 3); if (M) v1.applyMatrix4(M); v1.toArray(p, i * 3); kutu.expandByPoint(v1); } g.setAttribute('position', new THREE.BufferAttribute(p, 3)); tri += I.length / 3; const m = new THREE.Mesh(g, secM); m.renderOrder = 8; katman.add(m); if (I.length < 45000) { const l = new THREE.LineSegments(new THREE.EdgesGeometry(g, 25), kenarM); l.renderOrder = 9; katman.add(l); } };
  for (const m of sabit) { const r = oge[m.userData.pk][m.userData.no]; for (let k = 0; k < r.E.length; k++) if (r.E[k] === no) ekle(m.geometry.attributes.position.array, m.geometry.index.array.subarray((k ? r.son[k - 1] : 0) * 3, r.son[k] * 3)); }
  for (const f of fams) { const L = oge.aile[f.no[0]]?.[f.no[1]]; if (L) L.forEach((q, i) => { if (q === no) for (const w of f.L[0].ms) ekle(w.geometry.attributes.position.array, w.geometry.index.array, new THREE.Matrix4().fromArray(f.m, i * 16)); }); }
  return kutu;
}
const FN = { Structure: 'ana katman', Substrate: 'alt katman', Insulation: 'yalıtım', Finish1: 'dış kaplama', Finish2: 'iç kaplama', Membrane: 'membran', StructuralDeck: 'trapez' };
async function incele(e) {
  const h = vur(e); secimSil(); if (!h) return; if (!oge) { $('incYazi').textContent = 'Ürün bilgileri yükleniyor'; try { await ogeYukle(); } catch { $('incYazi').textContent = 'Ürün bilgileri yüklenemedi, tekrar tıklayın'; return; } }
  const no = parcaNo(h); if (no < 0) return; secili = { h, no, kutu: parcaCiz(no) }; kesSec(); incYaz();
}
function incYaz() {
  const { h, no, kutu } = secili, [id, dosya, kat, tip, bil] = oge.el.map((c) => c[no]), [kad, tad, T] = oge.tip[tip], B = oge.bilgi[bil], b = kutu.getSize(new THREE.Vector3()), k = S.kot || oge.kot, [aile, tur] = tad.includes(' : ') ? tad.split(' : ') : ['', tad];
  $('incAd').textContent = $('incKisa').textContent = tur || kad; $('incKat').textContent = kad; const cm = (v) => (/^\d+([.,]\d+)?$/.test(v) ? santim(v.replace(',', '.') / 100) + ' cm' : v), R = [];
  const ek = (a, v) => { if (v && v !== '-') R.push([a, v]); };
  ek('Aile', aile && !/^(Basic Wall|Floor|Foundation Slab|Compound Ceiling|Rectangular Mullion|System Panel)$/.test(aile) ? aile : ''); ek('Kat', katYeni(oge.kat[kat])); ek('Malzeme', B.mz || oge.mal[h.mal]);
  ek('Kapı/pencere ölçüsü', T.gn && T.by ? `${cm(T.gn)} × ${cm(T.by)}` : ''); ek('Kalınlık', B.kl && cm(B.kl)); ek('Uzunluk', B.uz && cm(B.uz)); ek('Yükseklik', B.yk && cm(B.yk)); ek('Alan', ondalik(B.al)); ek('Hacim', ondalik(B.hc)); if (!B.uz && !B.al) ek('Dış ölçü', `${santim(b.x)} × ${santim(b.z)} × ${santim(b.y)} cm`);
  ek('Alt / üst kot', `${kotY(kutu.min.y - (k?.pbp || 0))} / ${kotY(kutu.max.y - (k?.pbp || 0))} m`); ek('Yangın dayanımı', T.yd || (tad.match(/EI ?\d+/) || [''])[0]); ek('Üretici', T.mk); ek('Model', T.md); ek('Açıklama', T.ac); ek('Poz', B.poz); ek('Revit dosyası', oge.dosya[dosya].replace('_WIP', '')); ek('Revit no', String(id));
  $('incListe').replaceChildren(...R.flatMap(([a, v]) => [el('dt', '', a), el('dd', '', v)])); const L = T.kat || []; $('incKatman').hidden = L.length < 1; $('incKatman').replaceChildren(el('h3', '', L.length > 1 ? 'Katmanlar (dıştan içe)' : 'Katman'), ...L.map(([m, c, f]) => { const li = el('div'); li.append(el('b', '', c ? c.toLocaleString(yerel()) + ' cm' : '—'), el('span', '', m || 'Malzeme girilmemiş'), el('i', '', FN[f] || '')); return li; }));
  $('incele').classList.add('dolu');
}
// ---- kesit yüzeyi: görünen her parça düzlemle gerçekten kesilir; dolu yüz ve dış çizgi düzlemin üstünde durur, arkadakini örter
const kY = new THREE.Group(), kesR = { value: 1 }, kesA = { value: 0.06 }; scene.add(kY); let kesV = null, kesT = 0;
const kesMat = (o, cizgi, tarama, opacity = 1) => { const m = new THREE.MeshBasicMaterial({ vertexColors: true, transparent: true, opacity, depthWrite: true, side: THREE.DoubleSide, toneMapped: false, polygonOffset: true, polygonOffsetFactor: -o, polygonOffsetUnits: -o * 3 });
  m.onBeforeCompile = (s) => { s.uniforms.kE = vol.kE; s.uniforms.kesR = kesR; s.uniforms.kesA = kesA;
    s.vertexShader = s.vertexShader.replace('#include <common>', '#include <common>\nuniform float kesR; attribute vec2 kuv; varying vec2 vK;' + (cizgi ? ' attribute vec3 yan;' : '')).replace('#include <begin_vertex>', '#include <begin_vertex>\nvK=kuv;' + (cizgi ? `transformed+=yan*max(.0004,kesR*${cizgi.toFixed(2)}*distance(cameraPosition,position));` : ''));
    s.fragmentShader = s.fragmentShader.replace('#include <common>', '#include <common>\nuniform float kE,kesA; varying vec2 vK;').replace('#include <opaque_fragment>', (tarama ? 'float h=(vK.x+vK.y)*.7071/kesA,w=max(fwidth(h),.0001),c=(1.-smoothstep(.06,.06+w*1.4,abs(fract(h)-.5)))*(1.-smoothstep(.25,.6,w)); outgoingLight*=mix(1.,.5,c);' : '') + 'outgoingLight*=kE;\n#include <opaque_fragment>'); };
  m.customProgramCacheKey = () => 'kes' + cizgi + tarama; return m; };
const kesM = [[kesMat(1, 1.5, 0), kesMat(2, 0, 1, 0.8)], [kesMat(4, 0.8, 0), kesMat(3, 0, 0, 0.92)], [kesMat(6, 0.7, 0), kesMat(5, 0, 0)]];     // beton (çizgi altta: bitişik betonlar tek parça görünür), mimari, çelik: [çizgi, dolgu]
for (const [s, m] of kesM.entries()) for (const [t, q] of m.entries()) Object.assign(q, { stencilWrite: true, stencilFunc: THREE.AlwaysStencilFunc, stencilRef: s < 2 && t ? 1 : 0, stencilZPass: THREE.ReplaceStencilOp });
// dolu yüzeyin hemen arkasında kalan çelik (ankraj, bulon, levha): yalnız dolgunun içinde, düz gölge gibi
const kesHM = new THREE.MeshBasicMaterial({ vertexColors: true, transparent: true, side: THREE.DoubleSide, toneMapped: false, depthWrite: false, depthFunc: THREE.GreaterDepth, stencilWrite: true, stencilFunc: THREE.EqualStencilFunc, stencilRef: 1, stencilZPass: THREE.IncrementStencilOp }), KHD = 1.5;
kesHM.onBeforeCompile = (s) => { s.uniforms.kE = vol.kE; s.fragmentShader = s.fragmentShader.replace('#include <common>', '#include <common>\nuniform float kE;').replace('#include <opaque_fragment>', 'outgoingLight*=kE;\n#include <opaque_fragment>'); };
function kesHayalet(n, w) {
  const P = [], C = [], D = [], ekle = (g, a, b, M, d) => { const G = g.attributes.position.array, I = g.index.array, k = Math.max(0.14, 0.62 - Math.max(0, d) * 0.34); if (P.length > 2.7e6) return; D.push([P.length / 3, b - a, d]); for (let i = a; i < b; i++) { v1.fromArray(G, I[i] * 3); if (M) v1.applyMatrix4(M); P.push(v1.x, v1.y, v1.z); C.push(0.035, 0.045, 0.06, k); } };
  for (const o of sabit) { if (o.userData.pk !== 'celik') continue; const g = o.geometry, b = g.boundingSphere, ds = n.dot(b.center) + w; if (ds > KHD + b.radius || ds < -b.radius || b.center.distanceTo(kes.p) > 25 + b.radius) continue; const r = oge.celik[o.userData.no], k = kesKutu(g, r); for (let e = 0; e < r.E.length; e++) { const j = e * 6; v3.set(k[j] + k[j + 3], k[j + 1] + k[j + 4], k[j + 2] + k[j + 5]).multiplyScalar(0.5); const d = n.dot(v3) + w, y = Math.abs(n.x) * (k[j + 3] - v3.x) + Math.abs(n.y) * (k[j + 4] - v3.y) + Math.abs(n.z) * (k[j + 5] - v3.z); if (d - y < KHD && d + y > 0.002 && v3.distanceTo(kes.p) < 25) ekle(g, e ? r.son[e - 1] * 3 : 0, r.son[e] * 3, null, d - y); } }
  for (const f of fams) if (f.steel) for (let i = 0; i < f.n; i++) { const c = f.c, d = n.x * c[i * 4] + n.y * c[i * 4 + 1] + n.z * c[i * 4 + 2] + w, R = c[i * 4 + 3]; if (d - R > KHD || d + R < 0.002 || Math.hypot(c[i * 4] - kes.p.x, c[i * 4 + 1] - kes.p.y, c[i * 4 + 2] - kes.p.z) > 25) continue; iM.fromArray(f.m, i * 16); for (const o of f.L[0].ms) ekle(o.geometry, 0, o.geometry.index.count, iM, Math.min(d, KHD)); }
  if (!P.length) return; const I = new Uint32Array(P.length / 3); let q = 0; for (const [a, b] of D.sort((x, y) => x[2] - y[2])) for (let i = 0; i < b; i++) I[q++] = a + i;      // yakındaki önce: her noktayı bir kez boyar
  const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(P, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(C, 4)); g.setIndex(new THREE.BufferAttribute(I, 1)); const m = new THREE.Mesh(g, kesHM); m.frustumCulled = false; m.renderOrder = 4; kY.add(m);
}
function kesKutu(g, r) {                            // geometrideki her elemanın kutusu (bir kez hesaplanır)
  if (g.userData.kt) return g.userData.kt; const P = g.attributes.position.array, I = g.index.array, k = g.userData.kt = new Float32Array(r.E.length * 6); let i = 0;
  for (let e = 0; e < r.E.length; e++) { const q = [1e9, 1e9, 1e9, -1e9, -1e9, -1e9]; for (; i < r.son[e] * 3; i++) for (let j = 0; j < 3; j++) { const x = P[I[i] * 3 + j]; if (x < q[j]) q[j] = x; if (x > q[j + 3]) q[j + 3] = x; } k.set(q, e * 6); } return k;
}
const kesRenk = new Map();
function kesRengi(m, s) {
  if (s === 0) return [0.5, 0.49, 0.47]; if (s === 2) return [0.11, 0.12, 0.135]; let c = kesRenk.get(m); if (c) return c; const q = mats[m]; c = q.color.toArray();
  if (q.userData.glass) c = [0.28, 0.5, 0.6]; else if (q.map?.image) { const v = document.createElement('canvas'); v.width = v.height = 8; const g = v.getContext('2d', { willReadFrequently: true }); g.drawImage(q.map.image, 0, 0, 8, 8); const d = g.getImageData(0, 0, 8, 8).data, t = [0, 0, 0]; for (let i = 0; i < 256; i += 4) for (let k = 0; k < 3; k++) t[k] += (d[i + k] / 255) ** 2.2 / 64; c = c.map((x, i) => x * t[i]); }
  c = c.map((x) => 0.02 + Math.min(1, x) * 0.4); kesRenk.set(m, c); return c;
}
// bir geometrinin düzlemle kesişimi: parça parça [x0,y0,x1,y1,yön], y0<=y1; yön dış yüzün x'e göre tarafı
function kesDilim(g, a, b, N, w, U, V, X, ek) {
  const P = g.attributes.position.array, I = g.index.array, R = g.attributes.normal.array, nx = N.x, ny = N.y, nz = N.z, D = [0, 0, 0], Q = [0, 0, 0, 0];
  for (let i = a; i < b; i += 3) {
    const i0 = I[i], i1 = I[i + 1], i2 = I[i + 2]; D[0] = P[i0 * 3] * nx + P[i0 * 3 + 1] * ny + P[i0 * 3 + 2] * nz + w; D[1] = P[i1 * 3] * nx + P[i1 * 3 + 1] * ny + P[i1 * 3 + 2] * nz + w; D[2] = P[i2 * 3] * nx + P[i2 * 3 + 1] * ny + P[i2 * 3 + 2] * nz + w;
    const s0 = D[0] >= 0, s1 = D[1] >= 0, s2 = D[2] >= 0; if (s0 === s1 && s1 === s2) continue; let q = 0;
    for (let k = 0; k < 3; k++) { const l = k === 2 ? 0 : k + 1; if ((D[k] >= 0) === (D[l] >= 0)) continue; let A = I[i + k], B = I[i + l], da = D[k], db = D[l]; if (A > B) { [A, B] = [B, A]; [da, db] = [db, da]; } const t = da / (da - db), x = P[A * 3] + (P[B * 3] - P[A * 3]) * t, y = P[A * 3 + 1] + (P[B * 3 + 1] - P[A * 3 + 1]) * t, z = P[A * 3 + 2] + (P[B * 3 + 2] - P[A * 3 + 2]) * t; Q[q++] = U[0] * x + U[1] * y + U[2] * z + U[3]; Q[q++] = V[0] * x + V[1] * y + V[2] * z + V[3]; }
    if (Q[1] > Q[3]) { let t = Q[0]; Q[0] = Q[2]; Q[2] = t; t = Q[1]; Q[1] = Q[3]; Q[3] = t; } const rx = R[i0 * 4] + R[i1 * 4] + R[i2 * 4], ry = R[i0 * 4 + 1] + R[i1 * 4 + 1] + R[i2 * 4 + 1], rz = R[i0 * 4 + 2] + R[i1 * 4 + 2] + R[i2 * 4 + 2];
    ek(Q[0], Q[1], Q[2], Q[3], (X[0] * rx + X[1] * ry + X[2] * rz) * (Q[3] - Q[1]) - (X[3] * rx + X[4] * ry + X[5] * rz) * (Q[2] - Q[0]) > 0 ? 1 : -1);
  }
}
// dolgu: yatay şeritler; içeride olma sayısı dış yüz yönünden, olmazsa çift-tek kuralından
function kesTara(L) {
  const Y = [], S2 = [], T = []; for (let i = 0; i < L.length; i += 5) Y.push(L[i + 1], L[i + 3]); Y.sort((a, b) => a - b); const G = []; for (const y of Y) if (!G.length || y - G[G.length - 1] > 0.0008) G.push(y);
  const bul = (y) => { let a = 0, b = G.length - 1; while (a < b) { const m = (a + b + 1) >> 1; G[m] <= y + 1e-9 ? (a = m) : (b = m - 1); } return a; };
  for (let i = 0; i < L.length; i += 5) { const a = bul(L[i + 1]), b = bul(L[i + 3]); if (b > a) S2.push({ a, b, x: L[i], k: (L[i + 2] - L[i]) / (G[b] - G[a]), s: L[i + 4] }); }
  S2.sort((p, q) => p.a - q.a); let act = [], j = 0, kotu = 0, top = 0;
  for (let g = 0; g < G.length - 1; g++) {
    act = act.filter((s) => s.b > g); while (j < S2.length && S2[j].a === g) act.push(S2[j++]); if (!act.length) continue; const h = G[g + 1] - G[g], ym = h / 2; for (const s of act) { s.p = s.x + s.k * (G[g] - G[s.a]); s.m = s.p + s.k * ym; } act.sort((p, q) => p.m - q.m); top += h;
    let w = 0, ok = true; for (const s of act) { w -= s.s; if (w < 0) { ok = false; break; } } ok = ok && w === 0; if (!ok && act.length & 1) { kotu += h; continue; }
    w = 0; let bas = null; act.forEach((s, i) => { const once = ok ? w > 0 : i & 1; w -= s.s; const son = ok ? w > 0 : !(i & 1); if (!once && son) bas = s; else if (once && !son && s.m - bas.m > 1e-5) T.push(bas.p, s.p, bas.p + bas.k * h, s.p + s.k * h, G[g], G[g + 1]); });
  }
  return { T, kotu, top };
}
let kesSon = 0; const uKesM = kesMat(3, 0, 0), uDolgu = [[0.03, 0.028, 0.026], [0.085, 0.075, 0.066]], uBos = [0.15, 0.135, 0.12]; uKesM.transparent = false;      // 3B planda kesilen duvarın içi: betonarme koyu, duvar bir ton açık
// 3B planda iki duvar arasında kalan, 45 cm'den dar ve uzunlamasına giden boşluklar (tesisat, giydirme arkası): [x0, x1, y0, y1]
function bosluk(T, ek) {
  const D = [], duvar = new Map(); for (const [no, m, L, i] of T) { let w = duvar.get(no); if (w === undefined) duvar.set(no, w = oge.tip[oge.el[3][no]]?.[0] === 'Duvar'); if (!w || mats[m].userData.glass || Math.abs(L[i] - L[i + 2]) > 0.01 || Math.abs(L[i + 1] - L[i + 3]) > 0.01) continue; D.push([Math.max(L[i], L[i + 2]), Math.min(L[i + 1], L[i + 3]), L[i + 4], L[i + 5]]); }
  for (const e of [0, 2]) {                          // önce x, sonra y yönünde karşılıklı yüzler
    const f = 2 - e, sol = D.slice().sort((p, q) => p[e] - q[e]), G = new Map();
    for (const p of D) { const a = p[e + 1]; let l = 0, h = sol.length; while (l < h) { const m = (l + h) >> 1; sol[m][e] < a + 0.01 ? (l = m + 1) : (h = m); }
      for (; l < sol.length && sol[l][e] <= a + 0.45; l++) { const q = sol[l], u = Math.max(p[f], q[f]), v = Math.min(p[f + 1], q[f + 1]); if (v - u < 0.02) continue; const k = Math.round(a * 100) + '/' + Math.round(q[e] * 100); let g = G.get(k); if (!g) G.set(k, g = []); g.push([a, q[e], u, v]); } }
    const R = []; for (const g of G.values()) { g.sort((x, y) => x[2] - y[2]); let c = null; for (const r of g) if (c && r[2] < c[3] + 0.02) c[3] = Math.max(c[3], r[3]); else { if (c) R.push(c); c = r.slice(); } R.push(c); }
    ek(R.filter((r) => r[3] - r[2] > Math.max(0.5, (r[1] - r[0]) * 1.2)).map((r) => (e ? [r[2], r[3], r[0], r[1]] : r)));
  }
}
// malzemede ds: çatı penceresi yanağındaki taşyünü; iç yüzleri sadeleşmede düştüğü için arası dolu sanılıyor, planda boyanmaz
function kesitYap(hizli = false) {                    // hizli: kaydırırken yalnız yakın çevre, durunca tamamı
  hizli = hizli === true; clearTimeout(kesSon); if (hizli) kesSon = setTimeout(kesitYap, 160); const R = hizli ? 9 : LITE ? 45 : 1e4;
  kesT = 0; kY.children.slice().forEach((m) => { kY.remove(m); m.geometry.dispose(); }); kesV = null; const K = kes || K3?.y; if (!K) return; if (!oge) { ogeYukle().then(() => { if (kes || K3?.y) kesitYap(); }).catch(() => {}); return; } const pl = !!K.plan;
  const n = kP.normal, w = kP.constant, dik = K.k !== 'yatay', v = dik ? new THREE.Vector3(0, 1, 0) : new THREE.Vector3(0, 0, 1), u = dik ? new THREE.Vector3().crossVectors(v, n).normalize() : new THREE.Vector3(1, 0, 0), E = new Map();
  const ekle = (no, m, s, f) => { let e = E.get(no); if (!e) E.set(no, e = { s, f, m: new Map() }); let l = e.m.get(m); if (!l) e.m.set(m, l = []); return (a, b, c, d, y) => l.push(a, b, c, d, y); };
  const U0 = [u.x, u.y, u.z, 0], V0 = [v.x, v.y, v.z, 0], X0 = [u.x, u.y, u.z, v.x, v.y, v.z];
  const al = [], yakin = new Set();                 // eleman birden çok pakete bölünmüş olabilir: yakındaysa bütün parçaları alınır
  for (const o of sabit) {
    if (S.str && o.userData.mim) continue; const g = o.geometry, b = g.boundingSphere; if (Math.abs(n.dot(b.center) + w) > b.radius) continue; const { pk, no, m } = o.userData; if (mats[m].alphaTest) continue; const r = oge[pk][no], k = kesKutu(g, r), s = pk === 'celik' ? 2 : o.userData.mim ? 1 : 0;
    for (let e = 0, a = 0; e < r.E.length; a = r.son[e++] * 3) { const j = e * 6, cx = (k[j] + k[j + 3]) / 2, cy = (k[j + 1] + k[j + 4]) / 2, cz = (k[j + 2] + k[j + 5]) / 2; if (Math.abs(n.x * cx + n.y * cy + n.z * cz + w) > Math.abs(n.x) * (k[j + 3] - cx) + Math.abs(n.y) * (k[j + 4] - cy) + Math.abs(n.z) * (k[j + 5] - cz)) continue; al.push([g, a, r.son[e] * 3, r.E[e], m, s]); if (k[j] < K.p.x + R && k[j + 3] > K.p.x - R && k[j + 1] < K.p.y + R && k[j + 4] > K.p.y - R && k[j + 2] < K.p.z + R && k[j + 5] > K.p.z - R) yakin.add(r.E[e]); }
  }
  for (const [g, a, b, e, m, s] of al) if (yakin.has(e)) kesDilim(g, a, b, n, w, U0, V0, X0, ekle(e, m, s));
  const nn = new THREE.Vector3(), M3 = new THREE.Matrix3(), uu = new THREE.Vector3(), vv = new THREE.Vector3();
  for (const f of fams) {
    if (S.str && !f.tas) continue; const c = f.c, A = oge.aile[f.no[0]]?.[f.no[1]]; if (!A) continue;
    for (let i = 0; i < f.n; i++) {
      const ds = n.x * c[i * 4] + n.y * c[i * 4 + 1] + n.z * c[i * 4 + 2] + w; if (Math.abs(ds) > c[i * 4 + 3] || Math.hypot(c[i * 4] - K.p.x, c[i * 4 + 1] - K.p.y, c[i * 4 + 2] - K.p.z) > R + c[i * 4 + 3]) continue; const e = f.m.subarray ? f.m.subarray(i * 16, i * 16 + 16) : f.m.slice(i * 16, i * 16 + 16), yer = (q) => [q.x * e[0] + q.y * e[1] + q.z * e[2], q.x * e[4] + q.y * e[5] + q.z * e[6], q.x * e[8] + q.y * e[9] + q.z * e[10], q.x * e[12] + q.y * e[13] + q.z * e[14]];
      const N = yer(n); nn.set(N[0], N[1], N[2]); M3.setFromMatrix4(iM.fromArray(e)).invert(); uu.copy(u).applyMatrix3(M3); vv.copy(v).applyMatrix3(M3); const U = yer(u), V = yer(v), X = [uu.x, uu.y, uu.z, vv.x, vv.y, vv.z];
      for (const o of f.L[0].ms) if (!mats[o.userData.m].alphaTest) kesDilim(o.geometry, 0, o.geometry.index.count, nn, N[3] + w, U, V, X, ekle(A[i], o.userData.m, f.steel ? 2 : f.tas ? 0 : 1, true));
    }
  }
  const B = [0, 1, 2].map(() => [{ p: [], c: [], k: [], i: [], y: [] }, { p: [], c: [], k: [], i: [] }]), o = n.clone().multiplyScalar(-w + 0.0003), nk = (b, x, y) => { b.p.push(o.x + u.x * x + v.x * y, o.y + u.y * x + v.y * y, o.z + u.z * x + v.z * y); b.k.push(x, y); }; const V9 = { u, v, T: [], no: new Map(), seg: 0, acik: 0 };
  for (const [no, e] of E) {
    const [bl, bf] = B[e.s], bas = bf.p.length / 3; let kal = [], enc = 0, km = 0;
    const bas4 = (T, m) => { const c = pl && e.s < 2 && !(e.f && e.s) && !mats[m].userData.glass ? uDolgu[e.s] : kesRengi(m, e.s); for (let i = 0; i < T.length; i += 6) { const q = bf.p.length / 3; nk(bf, T[i], T[i + 4] - 0.0002); nk(bf, T[i + 1], T[i + 4] - 0.0002); nk(bf, T[i + 2], T[i + 5] + 0.0002); nk(bf, T[i + 3], T[i + 5] + 0.0002); bf.i.push(q, q + 1, q + 2, q + 1, q + 3, q + 2); for (let k = 0; k < 4; k++) bf.c.push(...c); V9.T.push([no, m, T, i]); } };
    for (const [m, L] of e.m) {
      const r = kesTara(L); if (pl && e.f && mats[m].userData.ds) continue; if (r.kotu <= r.top * 0.04) bas4(r.T, m); else { kal = kal.concat(L); if (L.length > enc) { enc = L.length; km = m; } }
      const cz = e.s === 0 ? [0.03, 0.03, 0.03] : e.s === 1 ? [0.05, 0.05, 0.05] : [0.008, 0.008, 0.01]; V9.seg += L.length / 5; if (pl) continue;
      for (let i = 0; i < L.length; i += 5) { let dx = L[i + 2] - L[i], dy = L[i + 3] - L[i + 1]; const l = Math.hypot(dx, dy); if (l < 1e-5) continue; dx /= l; dy /= l; const q = bl.p.length / 3; for (const [t, a, b] of [[0, -1, 1], [0, -1, -1], [2, 1, 1], [2, 1, -1]]) { nk(bl, L[i + t], L[i + t + 1]); const x = dx * a * 0.5 - dy * b, y = dy * a * 0.5 + dx * b; bl.y.push(u.x * x + v.x * y, u.y * x + v.y * y, u.z * x + v.z * y); bl.c.push(...cz); } bl.i.push(q, q + 1, q + 2, q + 1, q + 3, q + 2); }
    }
    if (kal.length) { const r = kesTara(kal); if (r.kotu < r.top * 0.5) bas4(r.T, km); else V9.acik++; } V9.no.set(no, [e.s, bas, bf.p.length / 3]);
  }
  if (pl) bosluk(V9.T, (T) => { for (const t of T) { const q = B[1][1].p.length / 3, b = B[1][1]; for (const [x, y] of [[t[0], t[2]], [t[1], t[2]], [t[0], t[3]], [t[1], t[3]]]) { nk(b, x, y); b.p[b.p.length - 2] -= 0.004; b.c.push(...uBos); } b.i.push(q, q + 1, q + 2, q + 1, q + 3, q + 2); } });
  V9.dolgu = B.map((b, s) => b.map((q, t) => { if (!q.i.length) return null; const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(q.p, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(q.c, 3)); g.setAttribute('kuv', new THREE.Float32BufferAttribute(q.k, 2)); if (q.y) g.setAttribute('yan', new THREE.Float32BufferAttribute(q.y, 3)); g.setIndex(q.i); const m = new THREE.Mesh(g, pl ? uKesM : kesM[s][t]); m.frustumCulled = false; m.renderOrder = 3 + s * 0.2 + (t ? 0 : 0.1); kY.add(m); return m; }));
  kesV = V9; if (pl) { K3.kare = 6; dirty = true; return; } kesHayalet(n, w); kesSec();
}
let kesOnce = null;
function kesSec() {                                 // seçili parçanın kesiti turuncu
  if (!kesV) return; const boya = (no, c) => { const r = kesV.no.get(no), g = r && kesV.dolgu[r[0]][1]?.geometry.attributes.color; if (!g) return null; const eski = g.array.slice(r[1] * 3, r[2] * 3); if (c.length === 3 && !(c instanceof Float32Array)) for (let i = r[1]; i < r[2]; i++) g.array.set(c, i * 3); else g.array.set(c, r[1] * 3); g.needsUpdate = true; return eski; };
  if (kesOnce && kesOnce.v === kesV && kesOnce.e) boya(kesOnce.no, kesOnce.e); kesOnce = secili ? { v: kesV, no: secili.no, e: boya(secili.no, [0.85, 0.26, 0.07]) } : null;
}
function kesKare() { const a = kP.distanceToPoint(camera.position); kY.visible = !!kes && a < 0; kesR.value = Math.tan(camera.fov * Math.PI / 360) * 2 / innerHeight; kesA.value = 0.05 * 2 ** Math.max(-2, Math.round(Math.log2(Math.max(0.1, -a) / 2.2))); }
function kesVur(o, d, en) {                          // ışın kesit yüzeyine değiyor mu
  if (!kesV) return null; const p0 = kP.distanceToPoint(o), pd = kP.normal.dot(d); if (p0 >= 0 || pd <= 0) return null; const t = -p0 / pd; if (t > en + 0.002) return null; const p = o.clone().addScaledVector(d, t), x = p.dot(kesV.u), y = p.dot(kesV.v); let r = null, on = -1;
  for (const q of kesV.T) { const [no, , T, i] = q; if (y < T[i + 4] || y > T[i + 5]) continue; const f = (y - T[i + 4]) / (T[i + 5] - T[i + 4]); if (x < T[i] + (T[i + 2] - T[i]) * f || x > T[i + 1] + (T[i + 3] - T[i + 1]) * f) continue; const s = kesV.no.get(no)[0]; if (s >= on) { on = s; r = q; } }
  if (!r) return null; const yer = (a, b) => p.clone().addScaledVector(kesV.u, a - x).addScaledVector(kesV.v, b - y), kose = []; for (const [no, m, T, i] of kesV.T) if (no === r[0] && m === r[1]) kose.push(yer(T[i], T[i + 4]), yer(T[i + 1], T[i + 4]), yer(T[i + 2], T[i + 5]), yer(T[i + 3], T[i + 5]));
  return { no: r[0], mal: r[1], p, t, nor: kP.normal.clone().negate(), kose };
}
// ---- kesit: düzlemin önü gizlenir, kesilen yerde kesitYap yüzeyi durur
function kesUygula() { vol.kP.value.set(kP.normal.x, kP.normal.y, kP.normal.z, kP.constant); renderer.clippingPlanes = kes ? [kP] : []; ao.configuration.intensity = kes ? 0.8 : 1.7; if (ao.configuration.stencil !== !!kes) ao.configuration.stencil = !!kes; dirty = true; for (const b of document.querySelectorAll('[data-kes]')) b.setAttribute('aria-pressed', !!kes && kes.k === b.dataset.kes); $('kesAyar').hidden = !kes; if (kes) $('kesTersY').textContent = kes.k !== 'yatay' ? 'Diğer taraftan bak' : kes.n.y > 0 ? 'Aşağı bak' : 'Yukarı bak'; $('kesNot').hidden = !kes; if (!kesT) kesT = requestAnimationFrame(() => kesitYap(kesHiz)); }
function kesAc(tur) {
  if (kes && kes.k === tur) return kesKapat(); const h = secili?.h, p = h ? h.p.clone() : camera.position.clone().addScaledVector(camera.getWorldDirection(v3), 2.5), n = new THREE.Vector3();
  if (tur === 'yatay') n.set(0, -1, 0); else { const y = h && Math.abs(h.nor.y) < 0.7 ? n.set(-h.nor.z, 0, h.nor.x).normalize() : n.set(Math.cos(S.yaw), 0, -Math.sin(S.yaw)); if (!h || Math.abs(h.nor.y) >= 0.7) { camera.getWorldDirection(y).setY(0).normalize(); if (Math.abs(y.x) > Math.abs(y.z)) y.set(Math.sign(y.x), 0, 0); else y.set(0, 0, Math.sign(y.z)); } v3.copy(p).sub(camera.position); if (y.dot(v3) < 0) y.negate(); }
  const geri = kes?.geri || { p: S.pos.clone(), y: S.yaw, e: S.pitch, f: S.fly }; kes = { k: tur, p, n: n.clone(), d: 0, geri, nor: h ? h.nor.clone() : null }; $('kesKay').value = 0; kesDuz(); kesBak(); incAcik(false);
}
function kesDuz() { kP.setFromNormalAndCoplanarPoint(kes.n, v1.copy(kes.p).addScaledVector(kes.n, kes.d)); kesUygula(); const c = Math.round(kes.d * 100); $('kesT').textContent = c ? `${c > 0 ? '+' : '−'}${Math.abs(c)} cm` : '0'; }
function kesBak(uzak = kes.k === 'yatay' ? 4.5 : 2.2) {                       // kamerayı kesite dik karşıya götür
  if (!S.fly) setFly(true); const t = v1.copy(kes.p).addScaledVector(kes.n, kes.d).addScaledVector(kes.n, -uzak).clone(); if (kes.k === 'yatay') { S.bak = { p: t, y: S.yaw, e: kes.n.y > 0 ? 1.4 : -1.4 }; } else S.bak = { p: t, y: Math.atan2(-kes.n.x, -kes.n.z), e: 0 };
}
function kesKapat(geri = true) { if (!kes) return; const g = kes.geri; kes = null; kesUygula(); if (geri) { S.bak = null; if (!g.f) setFly(false); S.land = S.son = null; S.pos.copy(g.p); S.yaw = g.y; S.pitch = g.e; S.vel.set(0, 0, 0); eyeY = S.pos.y; } }
let kesHiz = false; $('kesKay').oninput = () => { kesHiz = true; const d = +$('kesKay').value / 100, f = d - kes.d; kes.d = d; kesDuz(); setTimeout(() => { kesHiz = false; }, 50); (S.bak ? S.bak.p : S.pos).addScaledVector(kes.n, f); };
$('kesTers').onclick = () => { kes.n.negate(); kes.d = -kes.d; $('kesKay').value = kes.d * 100; kesDuz(); kesBak(); };
for (const b of document.querySelectorAll('[data-kes]')) b.onclick = () => kesAc(b.dataset.kes);
for (const b of document.querySelectorAll('[data-olc]')) b.onclick = () => olcSec(b.dataset.olc);
$('olcSil').onclick = () => { olcuSil(); olcYardim(); };
// ---- aç / kapat
function setArac(k) {
  if (k && K3) uc3Kapat(true);
  if (!S.on || (k === 'not' && !N.yetki)) return; if (k === S.arac) k = null; const eski = S.arac; if (eski === 'incele' && k !== 'olc') { secimSil(); kesKapat(); } if (eski === 'incele') secimSil(); if (eski === 'olc') olcuSil(); if (eski === 'olc' && !k) kesKapat();
  S.arac = k; stopGo(); closeCards(); closePlan(); show('incele', 'incBtn', k === 'incele'); show('olc', 'olcBtn', k === 'olc'); show('not', 'notBtn', k === 'not'); if (eski === 'not') { N.taslak = N.acik = null; notYerles(false); notIgne(); } document.body.classList.toggle('arac', !!k); hoverRing.visible = false;
  if (k === 'incele') { incAcik(false); $('incYazi').textContent = 'Bilgisini görmek istediğiniz parçaya tıklayın'; ogeYukle().catch(() => {}); } if (k === 'olc') { olcSec(S.olc || 'mesafe'); } if (k === 'not') { notEkran('notListe'); notYerles(false); notTazele(); ogeYukle().catch(() => {}); }
}
const incAcik = (a) => { $('incele').classList.toggle('acik', a); $('incAc').setAttribute('aria-expanded', a); }; $('incAc').onclick = () => incAcik(!$('incele').classList.contains('acik'));   // telefonda bilgiler ada basınca açılır
$('incBtn').onclick = () => setArac('incele'); $('olcBtn').onclick = () => setArac('olc');

// ---------- notlar: yere iğnelenir, durumu ve yanıtı olur; "Sorun yok" mekânı onaylar ----------
// notlar bu cihazda durur; "Notları gönder" hepsini bağlantının # kısmına koyar, açan kişinin notlarıyla birleşir
const N = { liste: [], onay: {}, igne: [], yerles: false, taslak: null, acik: null, sira: 0, t: 0, sur: 0 }, DURUM = { acik: 'Açık', bakiliyor: 'Bakılıyor', duzeltildi: 'Düzeltildi' };
const durakNo = (d) => `${d.k}/${d.no}/${d.ad}`, notlar = () => N.liste.filter((n) => !n.sil).sort((a, b) => a.no - b.no), bitti = (n) => n.durum === 'duzeltildi', simdi = () => new Date().toISOString();
const yerleri = (n) => n.yer?.map ? n.yer : [{ r: n.r, c: n.c, durak: n.durak }, ...(n.ek || [])];   // bir not birden çok yeri gösterebilir; taslakta yer listesi hazırdır
const notuVar = (k) => notlar().filter((n) => yerleri(n).some((q) => q.durak === k)), acikVar = (k) => notuVar(k).some((n) => !bitti(n)), onayli = (k) => { const o = N.onay[k]; return !!o && !o.yok && !acikVar(k) && notuVar(k).every((n) => n.t <= o.t); };
const notSinif = (d) => { if (!N.yetki) return ''; const k = durakNo(d); return onayli(k) ? 'onayli' : acikVar(k) ? 'notlu' : notuVar(k).length ? 'bitmis' : ''; };
let yerL = null; const tumYer = () => (yerL ||= [...stops(), ...S.site.oda.filter((o, i) => !stops().some((q) => q.r === i))]);   // duraklar ve durağı olmayan mahaller
const odaYeri = (o) => { const i = S.site.oda.indexOf(o); return stops().find((q) => q.r === i) || o; };
const burasi = () => (S.room ? odaYeri(S.room) : stops()[S.yer] || { k: S.plk || 'dis', no: '', ad: 'Dış mekân' });
function yerBul(p) {                                // iğnenin durduğu mahal: nokta duvarın üstündeyse bakılan tarafa biraz çekilir
  const v = new THREE.Vector3().subVectors(camera.position, p), q = v.setLength(Math.min(0.3, v.length())).add(p), x = q.x, y = -q.z, k = planKati(x, y, q.y + 0.25), L = k ? S.site.oda.filter((o) => o.k === k && o.o.length && inPoly(x, y, o.o)) : [];
  return L.length ? odaYeri(L.reduce((a, b) => (b.m < a.m ? b : a))) : burasi();
}
const igneKat = (q) => planKati(q.r[0], q.r[1], q.r[2] + 0.3) || planKati(q.c[0], -q.c[2], q.c[1]) || '030';
const metin = (x, n) => (typeof x === 'string' ? x.slice(0, n) : ''), sayi = (a, n) => (Array.isArray(a) && a.length === n && a.every(Number.isFinite) ? a : null);
function notTemiz(n) {                             // bağlantıdan ya da kayıttan gelen her şey süzülür
  if (!n || !/^[a-z0-9]{6,20}$/.test(n.id)) return null; if (n.sil) return { id: n.id, sil: 1, d: metin(n.d, 30) };
  const r = sayi(n.r, 3), c = sayi(n.c, 6); if (!r || !c || !(n.no > 0)) return null; const ek = (Array.isArray(n.ek) ? n.ek.slice(0, 19) : []).filter((q) => sayi(q?.r, 3) && sayi(q.c, 6)).map((q) => ({ r: q.r, c: q.c, durak: metin(q.durak, 120) }));
  return { id: n.id, no: Math.floor(n.no), r, c, durak: metin(n.durak, 120), yer: katYeni(metin(n.yer, 120)), oge: Array.isArray(n.oge) ? n.oge.slice(0, 3).map((x) => metin(String(x), 120)) : null, metin: metin(n.metin, 2000), cevap: metin(n.cevap, 2000), kim: metin(n.kim, 60), durum: DURUM[n.durum] ? n.durum : 'acik', t: metin(n.t, 30), d: metin(n.d, 30), ...(ek.length ? { ek } : {}) };
}
function notBirlestir(v) {
  let yeni = 0; for (const x of Array.isArray(v?.liste) ? v.liste.slice(0, 2000) : []) { const n = notTemiz(x); if (!n) continue; const i = N.liste.findIndex((q) => q.id === n.id); if (i < 0) { if (!n.sil && N.liste.some((q) => q.no === n.no && !q.sil)) n.no = notSay(); N.liste.push(n); if (!n.sil) yeni++; } else if (n.d > N.liste[i].d) { n.no = N.liste[i].no || n.no; N.liste[i] = n; yeni++; } }
  for (const [k, o] of Object.entries(v?.onay || {})) if (typeof o?.t === 'string' && !(N.onay[k]?.t >= o.t)) N.onay[metin(k, 120)] = { t: metin(o.t, 30), ...(o.yok ? { yok: 1 } : {}) };
  return yeni;
}
const notSay = () => N.liste.reduce((a, n) => Math.max(a, n.no || 0), 0) + 1, depo = 'tur-notlar';
function notKaydet() { try { localStorage.setItem(depo, JSON.stringify({ liste: N.liste, onay: N.onay })); return true; } catch { note('Not bu cihazda saklanamadı'); return false; } finally { notTazele(); } }
const b64 = (u) => { let s = ''; for (let i = 0; i < u.length; i += 8192) s += String.fromCharCode(...u.subarray(i, i + 8192)); return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, ''); };
const akit = async (u, a) => new Uint8Array(await new Response(new Blob([u]).stream().pipeThrough(a)).arrayBuffer());
// not yetkisi: turu açabilen herkes not alır. Not anahtarı sayfada veri anahtarıyla sarılı durur, giriş yapılınca çözülür
const b64ac = (t) => Uint8Array.from(atob(t.replace(/-/g, '+').replace(/_/g, '/')), (c) => c.charCodeAt(0));
async function notYetki() {
  if (!CFG.enc) { N.yetki = true; return; } if (/[#&]y=/.test(location.hash)) hashSil('y'); try { localStorage.removeItem('tur-yetki'); } catch { /* kayıt kapalı */ }
  if (!CFG.ny || !S.veri) return; const p = await prf(S.veri, 'not|anahtar'); N.y = b64(b64ac(CFG.ny).map((x, i) => x ^ p[i])); N.yetki = true;
}
const hashSil = (ad) => history.replaceState(null, '', location.pathname + location.search + location.hash.replace(new RegExp(`([#&])${ad}=[\\w-]+&?`), '$1').replace(/[#&]$/, ''));
const notAnahtar = () => crypto.subtle.importKey('raw', b64ac(N.y), 'AES-GCM', false, ['encrypt', 'decrypt']);
async function notBaglanti() {
  let u = await akit(new TextEncoder().encode(JSON.stringify({ liste: N.liste, onay: N.onay })), new CompressionStream('deflate-raw'));
  if (N.y) { const iv = crypto.getRandomValues(new Uint8Array(12)), c = new Uint8Array(await crypto.subtle.encrypt({ name: 'AES-GCM', iv }, await notAnahtar(), u)); u = new Uint8Array(12 + c.length); u.set(iv); u.set(c, 12); }
  return `${location.origin}${location.pathname}#${CFG.enc ? anahtarEk(keyFromText(location.hash)) + '&' : ''}n=${b64(u)}`;
}
async function notAc() {                           // açılışta: yetki, kayıttaki notlar, varsa bağlantıyla gelenler
  await notYetki(); const m = /[#&]n=([\w-]+)/.exec(location.hash); if (m) hashSil('n');
  if (!N.yetki) return;
  document.body.classList.add('notlu'); try { notBirlestir(JSON.parse(localStorage.getItem(depo) || '{}')); } catch { /* bozuk kayıt yok sayılır */ }
  if (m) try {
    let u = b64ac(m[1]); if (N.y) u = new Uint8Array(await crypto.subtle.decrypt({ name: 'AES-GCM', iv: u.slice(0, 12) }, await notAnahtar(), u.slice(12)));
    const y = notBirlestir(JSON.parse(new TextDecoder().decode(await akit(u, new DecompressionStream('deflate-raw'))))); notKaydet(); note(y ? `${y} not geldi` : 'Gelen notlar zaten sizde var');
  } catch { note('Bağlantıdaki notlar okunamadı'); }
  notTazele();
}
function notEkran(k) { for (const q of ['notListe', 'notYaz', 'notOku']) $(q).hidden = q !== k; $('not').scrollTop = 0; if (k !== 'notOku') $('not').classList.remove('alt'); }
function notYerles(on) {                           // yer seçerken panel kapanır, görüntü açık kalır; altta yalnız ince bir çubuk durur
  N.yerles = on; document.body.classList.toggle('yerles', on); $('notBar').hidden = !on; $('not').hidden = on || S.arac !== 'not'; $('notYardim').textContent = notlar().length ? 'Nota dokununca o yere gidilir.' : 'Henüz not yok.';
  if (on) { const c = N.taslak.yer.length; $('notBarY').textContent = c ? `${c} yer seçildi, ekleyebilirsiniz` : 'Hatalı yere dokunun'; $('notBarYaz').hidden = !c; }
}
function notTazele() {
  const L = notlar(), a = L.filter((n) => !bitti(n)).length; $('notSayi').textContent = a || ''; $('notSayi').hidden = !a; if (!S.site) return; notIgne();
  if (K3 && !K3.cik) uc3Igne(); else if (!$('plan').hidden) pins(); if (!$('places').hidden) listPlaces(); if (S.arac !== 'not') return;
  notYerles(N.yerles); { const var_ = !!N.liste.length || !!Object.keys(N.onay).length, pay = document.body.classList.contains('dokun') && !!navigator.share; $('notGit').hidden = !var_; $('notKopya').hidden = !pay; $('notGonder').textContent = a ? `Revize iste (${a} açık not)` : 'Notları gönder'; $('notGitY').textContent = pay ? 'Tek bağlantıyla gider: WhatsApp ya da e-posta.' : 'Bağlantı kopyalanır; WhatsApp ya da e-postaya yapıştırıp gönderin.'; } onayDuz();
  $('notUl').replaceChildren(...L.map((n) => { const li = el('li'), b = el('button'), s = el('span'); s.append(el('strong', '', n.metin), el('small', '', [DURUM[n.durum], n.yer].filter(Boolean).join(' · '))); if (n.ek) s.lastChild.append(' · ', `${n.ek.length + 1} yer`); b.append(el('i', 'no ' + n.durum, n.no), s); b.onclick = () => notOku(n.id, true); li.append(b); return li; }));
}
function notIgne() {                               // iğneler gezerken de yerinde durur; dokununca not açılır, taslak iğneye dokununca o yer listeden çıkar
  N.igne.forEach((x) => x.b.remove()); N.igne = []; N.t = 0; N.sur++; if (!S.site || !N.yetki) return;
  const koy = (n, q, sinif, yazi, ad, bas) => { const b = el('button', 'igne ' + sinif, yazi); b.setAttribute('aria-label', ad); b.onclick = bas; b.hidden = true; $('etkler').append(b); N.igne.push({ b, id: n.id, taslak: n === N.taslak, bit: bitti(n), k: igneKat(q), p: new THREE.Vector3(q.r[0], q.r[2], -q.r[1]) }); };
  for (const n of notlar()) if (n.id !== N.taslak?.id) yerleri(n).forEach((q, i) => koy(n, q, n.durum + (n.id === N.acik ? ' secili' : ''), n.no, `Not ${n.no}: ${n.metin.slice(0, 80)}`, () => { if (S.arac !== 'not') setArac('not'); N.sira = i; notOku(n.id); }));
  N.taslak?.yer.forEach((q, i, a) => koy(N.taslak, q, 'taslak', a.length > 1 ? i + 1 : '+', 'Seçilen yer, kaldır', () => { if (!N.yerles) return; N.taslak.yer.splice(i, 1); notYerles(true); notIgne(); }));
}
const nIsin = new THREE.Ray();
function igneGorunur(p, u) {                       // arada duvar varsa iğne çizilmez (cam sayılmaz)
  nIsin.origin.copy(camera.position); nIsin.direction.copy(p).sub(camera.position).normalize(); let y = u - 0.35;
  for (let i = 0; i < 6; i++) { const h = S.bvh.raycastFirst(nIsin, THREE.DoubleSide); if (!h || h.distance >= y) return true; if (h.face.a < S.cam) return false; y -= h.distance + 0.02; nIsin.origin.copy(h.point).addScaledVector(nIsin.direction, 0.02); }
  return true;
}
function notCiz() {
  const t = performance.now(), bak = t - N.t > 250, plan = K3 && !K3.cik; if (bak) N.t = t;
  for (const x of N.igne) {
    const q = plan ? null : ekran(x.p), u = x.p.distanceTo(camera.position), g = q && q[0] > -20 && q[0] < innerWidth + 20 && q[1] > -5 && q[1] < innerHeight + 45 && u < 60; if (!g) { x.b.hidden = true; x.g = null; continue; }
    if (bak || x.g == null) x.g = x.taslak || igneGorunur(x.p, u); x.b.hidden = !x.g; if (x.g) x.b.style.transform = `translate(${q[0].toFixed(1)}px,${q[1].toFixed(1)}px)`;
  }
}
function onayDuz() { const d = burasi(), b = $('onayBtn'), k = durakNo(d), a = acikVar(k), o = onayli(k); b.disabled = a; b.textContent = a ? 'Açık not var' : o ? '✓ Sorun yok' : 'Sorun yok'; b.classList.toggle('onayli', o); b.setAttribute('aria-pressed', o); $('onayYer').textContent = d.ad; $('onaySay').textContent = `${tumYer().filter((q) => onayli(durakNo(q))).length} / ${tumYer().length} mekân onaylı`; }
$('onayBtn').onclick = () => { const k = durakNo(burasi()); N.onay[k] = onayli(k) ? { t: simdi(), yok: 1 } : { t: simdi() }; notKaydet(); };
async function notKoy(e) {
  const h = vur(e), T = N.taslak; if (!h || !T) return; if (T.yer.length >= 20) { note('Bir nota en çok 20 yer eklenir'); return; } const d = yerBul(h.p), r3 = (v) => Math.round(v * 1000) / 1000;
  T.yer.push({ r: [h.p.x, -h.p.z, h.p.y].map(r3), c: [S.pos.x, S.pos.y, S.pos.z, S.yaw, S.pitch, S.fly ? 1 : 0].map(r3), durak: durakNo(d), ad: [katAd(d.pk || d.k), d.no, d.ad].filter(Boolean).join(' · '), oge: null }); notYerles(true); notIgne(); const q = T.yer.at(-1);
  try { await ogeYukle(); const no = parcaNo(h); if (no < 0) return; const [id, dosya, , tip] = oge.el.map((c) => c[no]); q.oge = [oge.tip[tip][1], oge.dosya[dosya].replace('_WIP', ''), String(id)]; if (N.taslak === T && T.yer[0] === q) $('notParca').textContent = [q.ad, q.oge[0]].filter(Boolean).join(' · '); } catch { /* parça bilgisi olmadan da not yazılır */ }
}
function notYaz() { const T = N.taslak, q = T.yer[0]; delete T.geri; $('notBas').textContent = T.no ? `Not ${T.no}` : 'Yeni not'; $('notHata').hidden = true; $('notParca').textContent = [q.ad, q.oge?.[0], T.yer.length > 1 ? `${T.yer.length} yer` : ''].filter(Boolean).join(' · '); notYerles(false); notEkran('notYaz'); notIgne(); $('notMetin').focus(); }
function notVazgec() { N.taslak = null; if (N.acik) notOku(N.acik); else setArac(null); }
$('notEkle').onclick = () => { closePlan(); N.acik = null; N.taslak = { yer: [] }; $('notMetin').value = ''; notYerles(true); notIgne(); }; $('notVaz').onclick = notVazgec;
$('notBarYaz').onclick = notYaz; $('notBarVaz').onclick = () => { const T = N.taslak; if (T?.geri) { T.yer = T.geri; notYaz(); } else { N.taslak = null; setArac(null); } };
$('notYerEkle').onclick = () => { N.taslak.geri = N.taslak.yer.slice(); notYerles(true); notIgne(); };
$('notTamam').onclick = () => {
  const m = $('notMetin').value.trim(), T = N.taslak; if (!m) { $('notHata').hidden = false; $('notMetin').focus(); return; } if (!T?.yer.length) return; const t = simdi(), kim = $('notKim').value.trim().slice(0, 60); try { localStorage.setItem('tur-kim', kim); } catch { /* ad saklanmasa da olur */ }
  const [q, ...ek] = T.yer, v = { r: q.r, c: q.c, durak: q.durak, yer: q.ad, oge: q.oge, ek: ek.map(({ r, c, durak }) => ({ r, c, durak })), metin: m.slice(0, 2000), kim, durum: 'acik', t, d: t }; if (!ek.length) delete v.ek; const n = N.liste.find((x) => x.id === T.id);
  if (n) { delete n.ek; Object.assign(n, v); } else N.liste.push({ id: [...crypto.getRandomValues(new Uint8Array(12))].map((x) => (x % 36).toString(36)).join(''), no: notSay(), cevap: '', ...v });
  N.taslak = N.acik = null; if (notKaydet()) note('Not kaydedildi'); setArac(null);
};
function yereGit(c) { if (K3) uc3Kapat(true); stopGo(); if (S.bak) S.bak = null; setFly(!!c[5]); S.hop = S.land = S.son = null; S.pos.set(c[0], c[1], c[2]); eyeY = S.pos.y; S.vel.set(0, 0, 0); S.yaw = c[3]; S.pitch = c[4]; if (jiro.on) jiro.off = null; step(0.001); camera.updateMatrixWorld(); where(true); N.t = 0; }
function notOku(id, git) {
  const n = N.liste.find((q) => q.id === id && !q.sil); if (!n) return; if (N.acik !== id && git) N.sira = 0; N.acik = id; N.taslak = null; notYerles(false); $('okuBas').textContent = `Not ${n.no} · ${DURUM[n.durum]}`; $('okuYer').textContent = [n.yer, n.kim].filter(Boolean).join(' · '); $('okuMetin').textContent = n.metin; $('okuCevap').textContent = n.cevap; $('okuCevapK').hidden = !n.cevap; $('notSil').textContent = 'Sil'; $('notSil').dataset.emin = '';
  const Y = yerleri(n); $('okuSonra').hidden = Y.length < 2; $('okuBitti').setAttribute('aria-pressed', bitti(n)); notEkran('notOku'); if (git) yereGit((Y[N.sira] || Y[0]).c); notIgne();
  const r = (Y[N.sira] || Y[0]).r, p = ekran(new THREE.Vector3(r[0], r[2], -r[1])); $('not').classList.toggle('alt', !!p && p[1] < innerHeight * 0.5);   // dar ekranda kart iğnenin üstüne gelmesin
}
const notDeg = (o) => { const n = N.liste.find((q) => q.id === N.acik); if (n) { Object.assign(n, o, { d: simdi() }); notKaydet(); } };
$('okuBitti').onclick = () => { const n = N.liste.find((q) => q.id === N.acik); if (n) { notDeg({ durum: bitti(n) ? 'acik' : 'duzeltildi' }); notOku(n.id); } };
$('okuSonra').onclick = () => { const n = N.liste.find((q) => q.id === N.acik); if (n) { N.sira = (N.sira + 1) % yerleri(n).length; notOku(n.id, true); } };
$('okuGeri').onclick = () => { N.acik = null; notEkran('notListe'); notTazele(); };
$('notDuz').onclick = () => { const n = N.liste.find((q) => q.id === N.acik); if (!n) return; N.taslak = { id: n.id, no: n.no, yer: yerleri(n).map((q, i) => ({ ...q, ad: i ? '' : n.yer, oge: i ? null : n.oge })) }; $('notMetin').value = n.metin; notYaz(); };
$('notSil').onclick = () => { const b = $('notSil'); if (!b.dataset.emin) { b.dataset.emin = 1; b.textContent = 'Silinsin mi?'; return; } const i = N.liste.findIndex((q) => q.id === N.acik); if (i >= 0) N.liste[i] = { id: N.acik, sil: 1, d: simdi() }; N.acik = null; notKaydet(); setArac(null); };
$('notGonder').onclick = async () => {
  try {
    if (!(document.body.classList.contains('dokun') && navigator.share)) { await notKopyala(); return; }
    await navigator.share({ text: await notIleti() });
  } catch (e) { if (e.name !== 'AbortError') note('Gönderilemedi, "Kopyala" ile deneyin'); }
};
function notIleti() { const L = notlar(), a = L.filter((n) => !bitti(n)).length; return notBaglanti().then((u) => `Revize isteği: ${a} açık not, ${L.length} toplam. Bağlantı açılınca notlar turda yerinde görünür (üye girişi ister).\n\n${u}`); }
async function notKopyala() {                      // iPhone kopyalamaya yalnız dokunma anında izin verir: metin sonradan dolacak şekilde verilir
  const m = notIleti(); try { await navigator.clipboard.write([new ClipboardItem({ 'text/plain': m.then((t) => new Blob([t], { type: 'text/plain' })) })]); } catch { await navigator.clipboard.writeText(await m); } note('Kopyalandı, mesaja yapıştırıp gönderin');
}
$('notKopya').onclick = () => notKopyala().catch(() => note('Kopyalanamadı, tekrar deneyin'));
try { $('notKim').value = localStorage.getItem('tur-kim') || ''; } catch { /* yok */ }
$('notBtn').onclick = () => setArac('not');

// ---------- plana dokununca oraya git; sahada telefonu çevirdikçe aynı yöne bak ----------
function plandan(X, Y, k) {
  const av = stops().find((d) => d.kutu && d.pk === k && X > d.kutu[0] && X < d.kutu[2] && Y > d.kutu[1] && Y < d.kutu[3]), z = av ? av.p[2] : S.site.kat.find((q) => q[0] === k)[2], ic = S.site.oda.some((r) => r.k === k && r.o.length && inPoly(X, Y, r.o));
  for (const [y, u] of [[0.45, 1.1], [2.4, ic ? 3 : 30]]) { nIsin.origin.set(X, z + y, -Y); nIsin.direction.set(0, -1, 0); const h = S.bvh.raycastFirst(nIsin, THREE.DoubleSide); if (h && h.distance < u) { if (S.fly) setFly(false); place({ p: [X, Y, h.point.y], a: S.yaw + Math.PI / 2 }); where(true); return true; } }
  note('Burada basılacak zemin yok'); return false;
}
$('planBox').addEventListener('click', (e) => {
  if (!PV || !S.on || e.target.closest('button') || performance.now() < PZ.son) return; if (PZ.t) planNet(); const b = $('planCv').getBoundingClientRect(), X = (e.clientX - b.left - PV.x(0)) / PV.s, Y = (PV.y(0) - (e.clientY - b.top)) / PV.s;
  if (!plandan(X, Y, S.pk)) return; ma = 9; if (S.yerSec) { S.yerSec = false; closePlan(); jiroBasla(); } else if (innerWidth <= 900 || $('plan').classList.contains('big')) closePlan();
});
const jiro = { on: false, off: null, yaw: 0, pitch: 0, var: false, izin: false }, jE = new THREE.Euler(), jQ = new THREE.Quaternion(), jX = new THREE.Quaternion(-Math.SQRT1_2, 0, 0, Math.SQRT1_2), jZ = new THREE.Quaternion(), jV = new THREE.Vector3(), jz = new THREE.Vector3(0, 0, 1), RAD = Math.PI / 180, sar = (a) => Math.atan2(Math.sin(a), Math.cos(a));
function jiroOku(e) {
  if (e.alpha == null || e.beta == null) return; jE.set(e.beta * RAD, e.alpha * RAD, -e.gamma * RAD, 'YXZ'); jQ.setFromEuler(jE).multiply(jX).multiply(jZ.setFromAxisAngle(jz, -(screen.orientation?.angle ?? window.orientation ?? 0) * RAD));
  jiroYon();
}
function jiroYon() {
  jV.set(0, 0, -1).applyQuaternion(jQ); jiro.pitch = Math.max(-1.4, Math.min(1.4, Math.asin(Math.max(-1, Math.min(1, jV.y))))); const s = jV.y; if (Math.abs(s) > 0.95) jV.set(0, s < 0 ? 1 : -1, 0).applyQuaternion(jQ); jiro.yaw = Math.atan2(-jV.x, -jV.z); jiro.var = true;
}
const jQh = new THREE.Quaternion(), jQy = new THREE.Quaternion(), jy = new THREE.Vector3(0, 1, 0);
function jiroDon(dt) { if (!jiro.var) return; if (jiro.off === null) jiro.off = S.yaw - jiro.yaw; const k = jiro.xr ? 1 : 1 - Math.exp(-dt * (jiro.kam ? 24 : 14)); S.elle = performance.now() + 1000; S.bak = null; S.yaw += sar(jiro.yaw + jiro.off - S.yaw) * k; S.pitch += (jiro.pitch - S.pitch) * k; if (jiro.kam) { jQh.copy(jQ).premultiply(jQy.setFromAxisAngle(jy, jiro.off)); jiro.q ? jiro.q.slerp(jQh, k) : (jiro.q = jQh.clone()); } }
// gerçek yürüyüş: kamerayla konum izleme (Android) ya da adım sayma; şantiyede olmayan mobilya ve duvar durdurmaz, yalnız zemin izlenir
function sahaYuru(dx, dz) {
  const x = S.pos.x + dx, z = S.pos.z + dz, a = S.pos.y - EYE; nIsin.origin.set(x, a + 0.9, z); nIsin.direction.set(0, -1, 0); const h = S.bvh.raycastFirst(nIsin, THREE.DoubleSide);
  S.pos.x = x; S.pos.z = z; if (h && h.distance < 1.9) S.pos.y = h.point.y + EYE + 0.02;
}
const bosta = () => !S.fly && !S.kol && !S.path && !S.target && !S.hop && S.land == null && !['KeyW', 'KeyA', 'KeyS', 'KeyD', 'ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight'].some((k) => S.keys.has(k));
function sahaKare(dt) {                            // true: kamerayı bu kip taşıdı
  jiroDon(dt); if (!jiro.var || !bosta()) { jiro.dx = jiro.dz = jiro.kalan = 0; return false; }
  if (jiro.xr) { const c = Math.cos(jiro.off), s = Math.sin(jiro.off); if (jiro.dx || jiro.dz) sahaYuru(jiro.dx * c + jiro.dz * s, -jiro.dx * s + jiro.dz * c); jiro.dx = jiro.dz = 0; }
  else if (jiro.kalan > 0) { const u = Math.min(jiro.kalan, 1.6 * dt); jiro.kalan -= u; sahaYuru(-Math.sin(S.yaw) * u, -Math.cos(S.yaw) * u); }
  S.vel.set(0, 0, 0); (S.son ||= new THREE.Vector3()).copy(S.pos); eyeY += (S.pos.y - eyeY) * Math.min(1, dt * 10); camera.position.set(S.pos.x, eyeY + (jiro.kam && jiro.xr ? jiro.boy : 0), S.pos.z); if (jiro.kam && jiro.q) camera.quaternion.copy(jiro.q); else camera.rotation.set(S.pitch, S.yaw, 0); return true;
}
const ADIM = 0.68;                                 // metre
function adimOku(e) {                              // yürürken gövde iner çıkar: ivmenin tepeleri adımdır
  const g = e.accelerationIncludingGravity; if (!g || g.x == null) return; const t = e.timeStamp || performance.now(), m = Math.hypot(g.x, g.y, g.z); jiro.ort = jiro.ort == null ? m : jiro.ort + (m - jiro.ort) * 0.04; jiro.f = (jiro.f || 0) + (m - jiro.ort - (jiro.f || 0)) * 0.35;
  if (jiro.f > 1 && !jiro.tepe) { jiro.tepe = true; const ara = t - (jiro.son || 0); if (ara > 300) { if (ara < 1200) jiro.kalan = Math.min(1.4, (jiro.kalan || 0) + ADIM * (jiro.ilk ? 2 : 1)); jiro.ilk = ara >= 1200; jiro.son = t; } } else if (jiro.f < 0.2) jiro.tepe = false;
}
function xrBasla() {                               // sayfa kameranın üstünde görünmeye devam eder; kamera görüntüsü okunmaz, yalnız konum alınır
  navigator.xr.requestSession('immersive-ar', { requiredFeatures: ['local', 'dom-overlay'], domOverlay: { root: document.body } }).then(async (o) => { try {
    if (!jiro.on) { o.end(); return; } const c = document.createElement('canvas'), g = c.getContext('webgl', { xrCompatible: true, antialias: false, alpha: true });
    o.updateRenderState({ baseLayer: new XRWebGLLayer(o, g, { framebufferScaleFactor: 0.1 }) }); const yer = await o.requestReferenceSpace('local'); let once = null; removeEventListener('deviceorientation', jiroOku); removeEventListener('devicemotion', adimOku);
    o.addEventListener('end', () => { jiro.xr = null; requestAnimationFrame(frame); if (jiro.on) sahaKapat(); }); jiro.xr = o; jiro.off = null; jiro.var = false; jiro.dx = jiro.dz = jiro.boy = 0; if (jiro.kam) videoKapat();
    const kare = (t, f) => {
      if (jiro.xr !== o) return; o.requestAnimationFrame(kare); g.bindFramebuffer(g.FRAMEBUFFER, o.renderState.baseLayer.framebuffer); g.clearColor(0, 0, 0, 0); g.clear(g.COLOR_BUFFER_BIT);
      const p = f.getViewerPose(yer); if (p && !p.emulatedPosition) { const { position: q, orientation: w } = p.transform; if (once) { const dx = q.x - once.x, dz = q.z - once.z; if (Math.hypot(dx, dz) < 1.5) { jiro.dx += dx; jiro.dz += dz; jiro.boy = Math.max(-1.3, Math.min(0.8, jiro.boy + q.y - once.y)); } } once = { x: q.x, y: q.y, z: q.z }; const m = p.views?.[0]?.projectionMatrix; if (m && jiro.kam) { const u = 2 * Math.atan(1 / m[5]) * 180 / Math.PI; if (Math.abs(u - camera.fov) > 0.05) { camera.fov = u; camera.updateProjectionMatrix(); } } jQ.set(w.x, w.y, w.z, w.w); jiroYon(); } else once = null;
      frame();
    }; o.requestAnimationFrame(kare);
  } catch (e) { o.end().catch(() => {}); throw e; } }).catch((e) => { console.warn('Kamerayla izleme açılmadı', e); });            // açılmazsa adım sayma sürer
}
// kamera: arkada sahanın görüntüsü, üstünde yarı saydam proje. Görüntü cihazda kalır; kaydedilmez, gönderilmez
function videoKapat() { const v = $('kamera'); v.srcObject?.getTracks().forEach((t) => t.stop()); v.srcObject = null; v.hidden = true; }
async function videoAc() {
  if (jiro.xr) return true; if (!navigator.mediaDevices?.getUserMedia) { note('Bu tarayıcı kamerayı açamıyor'); return false; }
  try {
    const a = await navigator.mediaDevices.getUserMedia({ audio: false, video: { facingMode: { ideal: 'environment' }, width: { ideal: 1920 }, height: { ideal: 1080 } } }), v = $('kamera'); if (!jiro.on || jiro.xr) { a.getTracks().forEach((t) => t.stop()); return !!jiro.xr; }
    v.srcObject = a; v.hidden = false; await v.play(); kameraAci(); return true;
  } catch (e) { videoKapat(); note(e.name === 'NotAllowedError' ? 'Kamera izni verilmedi' : 'Kamera açılamadı'); return false; }
}
function kameraAci() {                             // telefon kamerasının uzun kenarı yaklaşık 66 derece görür; ekrana sığarken kırpılanı düş
  const v = $('kamera'), a = v.videoWidth, b = v.videoHeight; if (v.hidden || !a) return; const f = Math.max(a, b) / 2 / Math.tan(33 * RAD), o = Math.max(innerWidth / a, innerHeight / b); camera.fov = Math.max(28, Math.min(78, 2 * Math.atan(innerHeight / o / 2 / f) / RAD)); camera.updateProjectionMatrix();
}
const saydam = () => { canvas.style.opacity = jiro.kam ? $('sahaOran').value / 100 : ''; };
async function kameraKur(on) {
  if (on && !(await videoAc())) return; jiro.kam = on; jiro.q = null; if (!on) { videoKapat(); camera.fov = FV.v; camera.updateProjectionMatrix(); fovYaz(); }
  document.body.classList.toggle('kamerali', on); $('sahaKam').setAttribute('aria-pressed', on); saydam(); if (on) sahaYazi(jiro.xr ? 'Sürükleyip projeyi sahayla üst üste getirin' : 'Sürükleyip üst üste getirin; boyu tutmuyorsa iki parmakla açın');
}
$('sahaKam').onclick = () => kameraKur(!jiro.kam); $('sahaOran').oninput = saydam; $('kamera').addEventListener('resize', kameraAci);
function sahaYazi(t) { $('sahaYazi').textContent = t; }
async function sahaAc() {
  if (S.arac) setArac(null); closeCards(); if (typeof DeviceOrientationEvent === 'undefined') { note('Bu cihazda hareket algılayıcı yok'); return; }
  if (DeviceOrientationEvent.requestPermission && !jiro.izin) { let c = 'denied'; try { c = await DeviceOrientationEvent.requestPermission(); } catch { /* izin verilmedi */ } if (c !== 'granted') { note('Hareket izni verilmedi, tarayıcı ayarından açıp yeniden deneyin'); return; } try { await DeviceMotionEvent.requestPermission?.(); } catch { /* adım sayılmaz, yön çalışır */ } jiro.izin = true; }
  if (jiro.xrVar == null) jiro.xrVar = await (navigator.xr?.isSessionSupported('immersive-ar') || Promise.resolve(false)).catch(() => false);
  S.yerSec = true; document.body.classList.add('saha'); sahaYazi('Planı iki parmakla yakınlaştırıp bulunduğunuz yere dokunun'); S.pk = S.plk || '030'; openPlan();
}
function jiroBasla() {
  jiro.on = true; jiro.off = null; jiro.kalan = 0; if (!jiro.xr) { jiro.var = false; addEventListener('deviceorientation', jiroOku); addEventListener('devicemotion', adimOku); if (jiro.xrVar) xrBasla(); } $('sahaBtn').setAttribute('aria-pressed', true); sahaYazi('Bir kolona ya da kapıya doğrultun, parmakla sürükleyip görüntüyü üstüne getirin');
  setTimeout(() => { if (jiro.on && !jiro.var && !jiro.xr) { sahaKapat(); note('Bu cihazda hareket algılayıcı yok'); } }, 2500); navigator.wakeLock?.request('screen').then((w) => { jiro.kilit?.release(); jiro.kilit = w; }).catch(() => {});
}
function sahaKapat() { if (jiro.kam) kameraKur(false); jiro.on = false; S.yerSec = false; removeEventListener('deviceorientation', jiroOku); removeEventListener('devicemotion', adimOku); jiro.xr?.end().catch(() => {}); $('sahaBtn').setAttribute('aria-pressed', false); document.body.classList.remove('saha'); jiro.kilit?.release(); jiro.kilit = null; }
$('sahaBtn').onclick = () => (jiro.on ? sahaKapat() : sahaAc()); $('sahaYer').onclick = sahaAc; $('sahaBit').onclick = () => { sahaKapat(); closePlan(); };

// ---------- 3B kat planı: seçilen kat tavan altından kesilir, üstü ve altı gizlenir; kuş bakışı döndürülür, dokunulan yere inilir ----------
let K3 = null; const uKes = [new THREE.Plane(new THREE.Vector3(0, -1, 0), 0)], uC = new THREE.PerspectiveCamera(40, 1, 1, 2400), uR = new THREE.Raycaster(), uZ = new THREE.Plane(new THREE.Vector3(0, 1, 0), 0), uQ = new THREE.Quaternion(), uV = new THREE.Vector3(), uFon = new THREE.Color(0xdfd8cc), uSon = new THREE.Matrix4(); uC.rotation.order = 'YXZ';
const uYer = new THREE.Group(); uYer.visible = false; scene.add(uYer);
{
  const n = 20, p = [0, 0, 0], c = [0.72, 0.3, 0.06, 1], ix = []; for (let i = 0; i <= n; i++) { const a = -0.55 + 1.1 * i / n; p.push(Math.sin(a) * 2.1, 0, -Math.cos(a) * 2.1); c.push(0.72, 0.3, 0.06, 0.12); if (i) ix.push(0, i, i + 1); }
  const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(p, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(c, 4)); g.setIndex(ix); const M = (o) => new THREE.MeshBasicMaterial({ depthTest: false, transparent: true, toneMapped: false, side: THREE.DoubleSide, ...o });
  for (const [q, m, s] of [[g, M({ vertexColors: true }), 1], [new THREE.CircleGeometry(0.34, 32).rotateX(-Math.PI / 2), M({ color: 0xffffff }), 2], [new THREE.CircleGeometry(0.25, 32).rotateX(-Math.PI / 2), M({ color: 0xb2561f }), 3]]) { const o = new THREE.Mesh(q, m); o.renderOrder = 20 + s; o.frustumCulled = false; uYer.add(o); }
}
const uYumus = (t) => t * t * (3 - 2 * t);
function uc3Yer(c, s) { const e = Math.cos(s.eg); c.position.set(s.x + Math.sin(s.az) * e * s.uz, s.y + Math.sin(s.eg) * s.uz, s.z + Math.cos(s.az) * e * s.uz); c.rotation.set(-s.eg, s.az, 0, 'YXZ'); }
function uc3Kaydir() {                              // panelin kapattığı kısım dışında kalan alanın ortası
  const b = $('plan').getBoundingClientRect(), dar = innerWidth <= 900 && b.width > innerWidth * 0.7; K3.sag = dar ? 0 : Math.max(0, innerWidth - b.left); K3.alt2 = dar ? Math.max(0, innerHeight - b.top) : innerWidth > 900 ? 100 : 0; K3.dx = K3.sag / 2; K3.dy = (K3.alt2 - 70) / 2; K3.kare = 6;
}
let arsaK = null, ilkYardim = false;
function arsa() {                                   // modeldeki arsanın dış ölçüsü: [x0, y0, x1, y1]
  if (!arsaK && S.site.arsa) arsaK = S.site.arsa; if (!arsaK) { arsaK = [1e9, 1e9, -1e9, -1e9]; for (const o of sabit) if (o.userData.pk === 'yapi') { const g = o.geometry; if (!g.boundingBox) g.computeBoundingBox(); const b = g.boundingBox; arsaK = [Math.min(arsaK[0], b.min.x), Math.min(arsaK[1], -b.max.z), Math.max(arsaK[2], b.max.x), Math.max(arsaK[3], -b.min.z)]; } } return arsaK;
}
function uc3Acilis() {                              // tur zemin kat planıyla, bütün arsa üstten görünecek şekilde açılır; ilk inişte gezme yardımı çıkar
  uc3Ac(true); if (!K3) return false; ilkYardim = true; K3.t = 1; return true;
}
function uc3Sigdir() {
  const k = K3.k, B = bounds(k, k === '010' || k === '020'); for (const d of stops()) if (d.kutu && d.pk === k && k !== '030') { const [a, b, c, e] = d.kutu; B[0] = Math.min(B[0], a); B[1] = Math.min(B[1], b); B[2] = Math.max(B[2], c); B[3] = Math.max(B[3], e); }
  if (k === '030') { const A = arsa(); for (const i of [0, 1]) { B[i] = Math.min(B[i], A[i]); B[i + 2] = Math.max(B[i + 2], A[i + 2]); } }
  K3.B = B; const w = innerWidth - K3.sag, h = innerHeight - K3.alt2 - 70, az = ((B[2] - B[0] >= B[3] - B[1]) === (w >= h) ? 0 : -Math.PI / 2) + (K3.acilis ? 0 : 0.2), s = { x: (B[0] + B[2]) / 2, y: K3.z, z: -(B[1] + B[3]) / 2, az, eg: K3.acilis ? 1.5 : 0.95, uz: 0 };
  let a = 8, b = 900; uC.clearViewOffset(); uC.fov = 40; uC.near = 1; uC.aspect = innerWidth / innerHeight; uC.updateProjectionMatrix();
  for (let i = 0; i < 18; i++) { s.uz = (a + b) / 2; uc3Yer(uC, s); uC.updateMatrixWorld(); let ok = true; for (const x of [B[0], B[2]]) for (const y of [B[1], B[3]]) for (const z of [K3.z, K3.ust]) { uV.set(x, z, -y).project(uC); if (Math.abs(uV.x) * innerWidth > w * 0.94 || Math.abs(uV.y) * innerHeight > h * 0.94 || uV.z > 1) ok = false; } ok ? (b = s.uz) : (a = s.uz); }
  s.uz = b; K3.enUz = b * 1.35; return s;
}
function uc3Gizle(on) { for (const o of sabit) { const g = o.geometry; if (!g.boundingBox) g.computeBoundingBox(); o.visible = !(S.str && o.userData.mim) && (!on || g.boundingBox.min.y < Math.max(K3.u, K3.ust) && (o.userData.ort ??= ortuluKutu(g.boundingBox)) >= Math.min(K3.u, K3.ust) - 0.5); } if (K3) K3.n = sabit.length; dirty = true; }
const KESIT3 = { '050': 1.2 };                      // çatı katında tavan eğimli: 2,3 m kesit çatının içinden geçer, oda planı okunmaz
function uc3Kat(k) {                              // kat değişince kesit düzlemi eski kottan yenisine kayar; bakış yeri elle ayarlandıysa korunur
  uc3Kaydir(); if (K3.k === k) return; const ilk = !K3.k, e = K3.h, s0 = K3.s && { ...K3.s }; K3.k = k; K3.z = S.site.kat.find((q) => q[0] === k)[2]; K3.ust = K3.z + (KESIT3[k] ?? 2.3); K3.alt = K3.z - (/^0[123]0$/.test(k) ? 1.9 : 0.6);
  uZ.constant = -K3.z; K3.y = null; K3.im = ''; kesitYap(); K3.h = uc3Sigdir(); const h = K3.h, B = K3.B;
  if (K3.elle && !ilk) { h.az = e.az; h.eg = e.eg; h.uz = Math.min(K3.enUz, e.uz); h.x = Math.max(B[0], Math.min(B[2], e.x)); h.z = Math.max(-B[3], Math.min(-B[1], e.z)); } else { K3.ust2 = K3.acilis; $('ucUst').textContent = K3.ust2 ? 'Eğik bak' : 'Üstten bak'; } K3.acilis = false;
  K3.s ||= { ...h }; if (ilk || matchMedia('(prefers-reduced-motion:reduce)').matches) { K3.gec = null; uc3Duzlem(K3.ust); } else K3.gec = { t: 0, a: K3.u, s0, sn: Math.min(2.2, 0.8 + Math.abs(K3.ust - K3.u) * 0.07) };
  uc3Gizle(true); uc3Igne();
}
function uc3Duzlem(y) { K3.u = y; uKes[0].constant = y; vol.kP.value.set(0, -1, 0, y); K3.kare = Math.max(K3.kare, 3); }
function uc3Igne() {                                // açık notlar
  for (const x of K3.igne) x.b.remove(); K3.igne = []; if (!N.yetki) return; K3.kare = 6;
  for (const n of notlar()) if (!bitti(n)) yerleri(n).forEach((y, i) => { if (y.r[2] <= K3.alt - 0.2 || y.r[2] >= K3.ust + 1.6) return; const b = el('button', 'igne ' + n.durum, n.no); b.setAttribute('aria-label', `Not ${n.no}: ${n.metin.slice(0, 80)}`); b.onclick = () => { uc3Kapat(true); closePlan(); if (S.arac !== 'not') setArac('not'); N.acik = n.id; N.sira = i; notOku(n.id, true); }; $('etkler').append(b); K3.igne.push({ b, p: new THREE.Vector3(y.r[0], Math.min(y.r[2], K3.ust), -y.r[1]) }); });
}
// mahal adı ve m²: mahal ekranda yazıyı alacak kadar büyükse çıkar, büyük mahal önce yerleşir, yazılar üst üste binmez
// uzaktan bakınca hiçbiri çıkmaz: 1 m ekranda en az AD_YAKIN piksel tutmalı (kullanıcı: "uzaktan karışıyor, yaklaşınca görünsün")
const uAd = { k: '', l: [], g: false }, AD_YAKIN = 15, icinde = (o, x, y) => { let ic = false; for (let i = 0, j = o.length - 1; i < o.length; j = i++) { const [ax, ay] = o[j], [bx, by] = o[i]; if ((ay > y) !== (by > y) && x < (bx - ax) * (y - ay) / (by - ay) + ax) ic = !ic; } return ic; };
function icNokta(o) {                               // mahal sınırının içinde, kenarlardan en uzak nokta
  let x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9; for (const [x, y] of o) { x0 = Math.min(x0, x); y0 = Math.min(y0, y); x1 = Math.max(x1, x); y1 = Math.max(y1, y); }
  const mx = (x0 + x1) / 2, my = (y0 + y1) / 2, puan = (x, y) => {
    let ic = false, m = 1e9; for (let i = 0, j = o.length - 1; i < o.length; j = i++) { const [ax, ay] = o[j], [bx, by] = o[i], dx = bx - ax, dy = by - ay; if ((ay > y) !== (by > y) && x < (bx - ax) * (y - ay) / (by - ay) + ax) ic = !ic; const t = Math.max(0, Math.min(1, ((x - ax) * dx + (y - ay) * dy) / (dx * dx + dy * dy || 1))); m = Math.min(m, Math.hypot(ax + dx * t - x, ay + dy * t - y)); }
    return ic ? m - Math.hypot(x - mx, y - my) * 0.02 : -1;
  };
  let e = [-1, mx, my]; for (let i = 0; i < 24; i++) for (let j = 0; j < 24; j++) { const x = x0 + (x1 - x0) * (i + 0.5) / 24, y = y0 + (y1 - y0) * (j + 0.5) / 24, q = puan(x, y); if (q > e[0]) e = [q, x, y]; } return [e[1], e[2]];
}
const uOrta = new THREE.Vector3(), AD_BOY = ['mAd', 'mAd ad2', 'mAd ad1'], AD_OLCEK = [1.12, 1, 0.9, 0.8];
function uc3Adlar() {
  const ac = K3 && !K3.cik && !K3.gec && K3.t >= 1; if (!ac) { if (uAd.g) { uAd.g = false; $('uc3Ad').hidden = true; } return; }
  if (uAd.k !== K3.k) {
    uAd.k = K3.k; $('uc3Ad').hidden = false; uAd.l = S.site.oda.filter((o) => o.k === K3.k && o.o?.length > 2).sort((a, b) => b.m - a.m).map((o) => { const [x, y] = icNokta(o.o), b = el('div', 'mAd'); b.append(el('i', '', o.no || ''), el('b', '', ceviri(o.ad)), el('span', '', alanYaz(o.m))); return { b, p: new THREE.Vector3(x, K3.z + 1.4, -y), o: o.o, v: true }; });
    $('uc3Ad').replaceChildren(...uAd.l.map((x) => x.b)); for (const x of uAd.l) x.bo = [];
    for (let m = 0; m < 3; m++) { for (const x of uAd.l) x.b.className = AD_BOY[m]; for (const x of uAd.l) x.bo.push([x.b.offsetWidth, x.b.offsetHeight]); }
  }
  if (!uAd.g) { uAd.g = true; $('uc3Ad').hidden = false; }
  const dolu = [], uzak = innerHeight / 2 / Math.tan(camera.fov * RAD / 2) / AD_YAKIN, gor = (p) => p && p[0] > 0 && p[0] < innerWidth && p[1] > 0 && p[1] < innerHeight, orta = uAd.l.findLast((x) => icinde(x.o, K3.s.x, -K3.s.z));
  for (const x of uAd.l) {
    let g = false, n = x.p, p = ekran(n); if (x === orta && !gor(p)) p = ekran(n = uOrta.set(K3.s.x, K3.z + 1.4, K3.s.z));   // büyük mahalin ortası ekran dışındaysa adı bakılan yerde dursun
    if (p && n.distanceTo(camera.position) < uzak && p[0] > 0 && p[0] < innerWidth && p[1] > 0 && p[1] < innerHeight) {
      const cev = n === x.p ? x.o.map(([u, v]) => ekran(uV.set(u, K3.z + 1.4, -v))) : [null], tam = cev.some((q) => !q);   // sınırın bir kısmı kameranın arkasındaysa ya da ad kaydırıldıysa mahal zaten büyük
      sec: for (let m = 0; m < 3; m++) for (const o of AD_OLCEK) {                       // önce tam yazı, sığmazsa küçüğü, sonra no + ad, en son yalnız no
        const [w, h] = x.bo[m], u = w * o * 0.46, v = h * o * 0.42; if (!w) continue;
        if (!tam && ![[-u, -v], [0, -v], [u, -v], [-u, 0], [u, 0], [-u, v], [0, v], [u, v]].every(([e, f]) => icinde(cev, p[0] + e, p[1] + f))) continue;
        const r = [p[0] - w * o / 2, p[1] - h * o / 2, p[0] + w * o / 2, p[1] + h * o / 2]; if (dolu.some((q) => r[0] < q[2] + 2 && r[2] > q[0] - 2 && r[1] < q[3] + 1 && r[3] > q[1] - 1)) continue;
        g = true; dolu.push(r); if (x.m !== m) { x.m = m; x.b.className = AD_BOY[m]; } x.b.style.transform = `translate(${r[0].toFixed(1)}px,${r[1].toFixed(1)}px) scale(${o})`; break sec;
      }
    }
    if (g !== x.v) { x.v = g; x.b.style.visibility = g ? '' : 'hidden'; }
  }
}
function uc3Ac(acilis) {
  if (K3?.cik) uc3Bitir(); if (K3 || !S.on || jiro.on || S.yerSec) return; if (S.arac) setArac(null); if (kes) kesKapat(); closeCards(); stopGo(); S.keys.clear(); S.kol = null; hoverRing.visible = false;
  if ($('plan').hidden) { S.pk = acilis === true ? '030' : S.plk || '030'; openPlan(); } $('plan').classList.remove('big'); $('plan').classList.add('uc'); document.body.classList.add('uc3'); $('uc3').hidden = false; uc3Dugme(true);
  K3 = { k: '', t: 0, p0: camera.position.clone(), q0: camera.quaternion.clone(), f0: camera.fov, igne: [], kare: 6, s: null, acilis: acilis === true }; uc3Kat(S.pk);
  vol.kR.value.set(0.085, 0.075, 0.066); vol.kS.value = 0.2; renderer.clippingPlanes = uKes; dome.visible = false; scene.background = uFon; ao.configuration.intensity = 1.2; uYer.visible = true;
}
function uc3Dugme(on) { for (const b of document.querySelectorAll('[data-pb]')) b.setAttribute('aria-pressed', (b.dataset.pb === '3') === on); }
function uc3Kapat(hemen) {                          // hemen değilse kamera yukarıdan göz hizasına iner, kesit inene dek açık kalır
  if (!K3) return; if (K3.cik) { if (hemen) uc3Bitir(); return; } if (ilkYardim) { ilkYardim = false; show('help', 'helpBtn', true); setTimeout(hideHelp, 14000); } for (const x of K3.igne) x.b.remove(); K3.igne = []; $('plan').classList.remove('uc'); document.body.classList.remove('uc3'); $('uc3').hidden = true; uAd.g = false; $('uc3Ad').hidden = true; uc3Dugme(false); uYer.visible = false;
  Object.assign(K3, { cik: true, t: 0, p0: camera.position.clone(), q0: camera.quaternion.clone(), f0: camera.fov, n0: camera.near }); PZ.k = ''; if (hemen || matchMedia('(prefers-reduced-motion:reduce)').matches) uc3Bitir(); if (!$('plan').hidden) { ma = 9; drawPlan(); }
}
function uc3Bitir() {
  uAd.g = false; $('uc3Ad').hidden = true;
  uc3Gizle(false); K3 = null; if (!kes) kesitYap(); renderer.clippingPlanes = []; vol.kP.value.set(0, 0, 0, 0); vol.kR.value.set(0.52, 0.51, 0.49); vol.kS.value = 0.56; dome.visible = true; scene.background = null; ao.configuration.intensity = 1.7; camera.clearViewOffset(); camera.near = 0.07; camera.fov = FV.v; camera.updateProjectionMatrix(); fovYaz(); dirty = true;
}
function uc3Mercek(c, f, near, k) { c.fov = f; c.near = near; c.aspect = innerWidth / innerHeight; c.setViewOffset(innerWidth, innerHeight, K3.dx * k, K3.dy * k, innerWidth, innerHeight); }
function uc3Dolgu() {                               // kesilen duvarların içi dolu görünsün; kat, taşıyıcı görünümü ya da yüklenen parça değişince yenilenir
  const im = [K3.k, S.str, sabit.length, fams.length].join(); if (K3.im !== im) { K3.im = im; K3.ys = performance.now() + 200; } if (!K3.ys || K3.gec || K3.t < 1 || performance.now() < K3.ys) return;
  K3.ys = 0; kP.normal.set(0, -1, 0); kP.constant = K3.ust; K3.y = { k: 'yatay', plan: true, p: new THREE.Vector3(K3.h.x, K3.ust, K3.h.z) }; kesitYap();
}
function uc3Kare(dt) {
  kY.visible = !K3.gec && camera.position.y > K3.ust; if (!K3.cik) uc3Dolgu();
  if (K3.cik) {                                     // step() kamerayı yeni yere koydu; oraya doğru in
    K3.t = Math.min(1, K3.t + dt / 0.9); const e = uYumus(K3.t); if (K3.t >= 1) { uc3Bitir(); return; } camera.position.lerpVectors(K3.p0, uV.copy(camera.position), e); uQ.copy(camera.quaternion); camera.quaternion.slerpQuaternions(K3.q0, uQ, e); uc3Mercek(camera, K3.f0 + (FV.v - K3.f0) * e, Math.max(0.07, K3.n0 * (1 - e) ** 3), 1 - e); return;
  }
  if ($('plan').hidden) { uc3Kapat(true); return; } if (K3.n !== sabit.length) uc3Gizle(true);
  const s = K3.s, h = K3.h, q = 1 - Math.exp(-dt * 9), G = K3.gec; if (G) { G.t = Math.min(1, G.t + dt / G.sn); const e = uYumus(G.t); uc3Duzlem(G.a + (K3.ust - G.a) * e); if (G.s0) for (const i in s) s[i] = G.s0[i] + (h[i] - G.s0[i]) * e; if (G.t >= 1) { K3.gec = null; uc3Gizle(true); } }
  if (!G?.s0) for (const i in s) s[i] = Math.abs(h[i] - s[i]) < 1e-4 ? h[i] : s[i] + (h[i] - s[i]) * q; K3.t = Math.min(1, K3.t + dt / 0.9); const e = uYumus(K3.t);
  uc3Yer(camera, s); if (e < 1) { camera.position.lerpVectors(K3.p0, uV.copy(camera.position), e); uQ.copy(camera.quaternion); camera.quaternion.slerpQuaternions(K3.q0, uQ, e); }
  uc3Mercek(camera, K3.f0 + (40 - K3.f0) * e, Math.max(0.07, s.uz * 0.06 * e ** 3), e); camera.updateMatrixWorld();
  uYer.visible = S.plk === K3.k; if (uYer.visible) { uYer.position.set(S.pos.x, Math.max(K3.alt + 0.05, Math.min(K3.ust - 0.05, S.pos.y - EYE + 0.1)), S.pos.z); uYer.rotation.y = S.yaw; uYer.scale.setScalar(uYer.position.distanceTo(camera.position) * 0.03); }
  for (const x of K3.igne) { const p = ekran(x.p), g = p && p[0] > -20 && p[0] < innerWidth + 20 && p[1] > -20 && p[1] < innerHeight + 20; x.b.hidden = !g; if (g) x.b.style.transform = `translate(${p[0].toFixed(1)}px,${p[1].toFixed(1)}px)`; }
}
function uc3Ciz(kirli) { pv.multiplyMatrices(camera.projectionMatrix, camera.matrixWorldInverse); const d = kirli || !pv.equals(uSon) || K3.t < 1 || K3.kare > 0; if (K3.kare > 0) K3.kare--; uSon.copy(pv); if (d || !uAd.g) uc3Adlar(); return d; }   // görüntü duruyorken yeniden çizme: telefon ısınmasın
function uc3Zemin(x, y, o) { uc3Mercek(uC, 40, 1, 1); uc3Yer(uC, K3.h); uC.updateMatrixWorld(); ndc.set(x / innerWidth * 2 - 1, 1 - y / innerHeight * 2); uR.setFromCamera(ndc, uC); const p = uR.ray.intersectPlane(uZ, o); return p && p.distanceTo(uC.position) < K3.h.uz * 4 ? p : null; }
const uA = new THREE.Vector3(), uB = new THREE.Vector3();
function uc3El() { K3.elle = true; if (K3.gec) K3.gec.s0 = null; }
function uc3Tut(x0, y0, x1, y1, is) {               // x0,y0 altındaki zemin noktası x1,y1 altında kalsın
  uc3El();
  const h = K3.h, a = uc3Zemin(x0, y0, uA) && uA.clone(); is?.(); h.eg = Math.max(0.4, Math.min(1.5, h.eg)); h.uz = Math.max(5, Math.min(K3.enUz, h.uz)); const b = a && uc3Zemin(x1, y1, uB); if (b) { h.x += a.x - b.x; h.z += a.z - b.z; }
  const [p, q, r, s] = K3.B; h.x = Math.max(p - 8, Math.min(r + 8, h.x)); h.z = Math.max(-s - 8, Math.min(-q + 8, h.z));
}
function uc3In(x, y) {
  if (K3.gec) return;                               // kesit kayarken dokunulan yer değişir
  uc3Zemin(x, y, uA); const r = uR.ray; r.at((K3.ust - r.origin.y) / r.direction.y, uB); r.origin.copy(uB);
  for (let i = 0; i < 24; i++) { const h = S.bvh.raycastFirst(r, THREE.DoubleSide); if (!h) break; if (Math.abs(h.face.normal.y) > 0.7) { const az = K3.h.az, dar = innerWidth <= 900; if (h.point.y < K3.alt) { if (S.fly) setFly(false); place({ p: [h.point.x, -h.point.z, h.point.y], a: 0 }); where(true); } else if (!plandan(h.point.x, -h.point.z, K3.k)) return; S.yaw = az; S.pitch = -0.04; if (dar) closePlan(); return; } r.origin.copy(h.point).addScaledVector(r.direction, 0.01); }
  note('Burada basılacak zemin yok');
}
{
  const f = new Map(); let yol = 0, don = false, cok = false;
  canvas.addEventListener('pointerdown', (e) => { if (!K3 || K3.cik) return; try { canvas.setPointerCapture(e.pointerId); } catch { /* parmak kalkmış olabilir */ } if (!f.size) { yol = 0; cok = false; don = e.button === 2 || e.button === 1 || e.shiftKey || e.ctrlKey; } f.set(e.pointerId, [e.clientX, e.clientY]); if (f.size > 1) cok = true; });
  canvas.addEventListener('pointermove', (e) => {
    const a = f.get(e.pointerId); if (!a) return; if (!K3 || K3.cik) { f.clear(); return; } const n = [e.clientX, e.clientY]; yol += Math.hypot(n[0] - a[0], n[1] - a[1]);
    if (f.size === 1) { if (yol >= (e.pointerType === 'mouse' ? 4 : 10)) { if (don) { uc3El(); K3.h.az -= (n[0] - a[0]) * 0.006; K3.h.eg = Math.max(0.4, Math.min(1.5, K3.h.eg + (n[1] - a[1]) * 0.005)); } else uc3Tut(a[0], a[1], n[0], n[1]); Object.assign(K3.s, K3.h); } }
    else if (f.size === 2) {
      const o = [...f].find(([i]) => i !== e.pointerId)[1], d0 = Math.hypot(a[0] - o[0], a[1] - o[1]), d1 = Math.hypot(n[0] - o[0], n[1] - o[1]), t = Math.atan2(n[1] - o[1], n[0] - o[0]) - Math.atan2(a[1] - o[1], a[0] - o[0]);
      uc3Tut((a[0] + o[0]) / 2, (a[1] + o[1]) / 2, (n[0] + o[0]) / 2, (n[1] + o[1]) / 2, () => { K3.h.uz *= Math.max(8, d0) / Math.max(8, d1); if (Math.min(d0, d1) > 30) K3.h.az += sar(t); }); Object.assign(K3.s, K3.h);
    }
    f.set(e.pointerId, n);
  });
  const b = (git) => (e) => { if (!f.delete(e.pointerId) || f.size || !K3 || K3.cik) return; if (git && !cok && !don && yol < (e.pointerType === 'mouse' ? 4 : 10)) uc3In(e.clientX, e.clientY); }; canvas.addEventListener('pointerup', b(true)); canvas.addEventListener('pointercancel', b(false));
  canvas.addEventListener('wheel', (e) => { if (!K3 || K3.cik) return; e.preventDefault(); uc3Tut(e.clientX, e.clientY, e.clientX, e.clientY, () => { K3.h.uz *= Math.exp(e.deltaY * (e.ctrlKey ? 0.01 : 0.0012)); }); }, { passive: false });
  canvas.addEventListener('contextmenu', (e) => { if (K3) e.preventDefault(); });
}
const ucOrta = (is) => () => { if (!K3 || K3.cik) return; const x = innerWidth / 2 - K3.dx, y = innerHeight / 2 - K3.dy; uc3Tut(x, y, x, y, is); };
$('ucSol').onclick = ucOrta(() => { K3.h.az -= Math.PI / 4; }); $('ucSag').onclick = ucOrta(() => { K3.h.az += Math.PI / 4; }); $('ucArt').onclick = ucOrta(() => { K3.h.uz /= 1.5; }); $('ucEks').onclick = ucOrta(() => { K3.h.uz *= 1.5; });
$('ucUst').onclick = ucOrta(() => { K3.ust2 = !K3.ust2; K3.h.eg = K3.ust2 ? 1.5 : 0.95; $('ucUst').textContent = K3.ust2 ? 'Eğik bak' : 'Üstten bak'; });
for (const b of document.querySelectorAll('[data-pb]')) b.onclick = () => (b.dataset.pb === '3' ? uc3Ac() : uc3Kapat());

// ---------- gezerken mekânın kodu, adı ve m²'si: kalınlığı olan harfler, mekânın ortasında havada durur, bakana döner, hafif soluktur. Duvarın arkasında kalan yakın mekânınki daha soluk seçilir ----------
const HP = 112, harfler = {}, adMat = new THREE.MeshBasicMaterial({ vertexColors: true, toneMapped: false, transparent: true, opacity: 0.74 }), adArka = new THREE.MeshBasicMaterial({ vertexColors: true, toneMapped: false, transparent: true, opacity: 0.3, depthWrite: false, depthFunc: THREE.GreaterDepth }), renkAd = Object.fromEntries(Object.entries({ kod: 0x9a4a1c, ust: 0x2b2420, yan: 0x8d6a50, taban: 0xfbf6ea }).map(([a, b]) => [a, new THREE.Color(b).toArray()])); let harfTuval = null;
function konturlar(d, w, h, eps) {                  // piksel saydamlığından kapalı çizgiler; dolu taraf hep aynı yanda kalır
  const v = (x, y) => (x < 0 || y < 0 || x >= w || y >= h ? 0 : d[(y * w + x) * 4 + 3] / 255) - 0.5, son = new Map(), nok = new Map(), ek = (x, y, yon) => { const k = (y * (w + 2) + x) * 2 + yon + 4 * (w + 2); if (!nok.has(k)) { const a = v(x, y), b = yon ? v(x, y + 1) : v(x + 1, y), t = a / (a - b); nok.set(k, yon ? [x, y + t] : [x + t, y]); } return k; };
  for (let y = -1; y < h; y++) for (let x = -1; x < w; x++) {
    const a = v(x, y) > 0, b = v(x + 1, y) > 0, c = v(x + 1, y + 1) > 0, e = v(x, y + 1) > 0, n = a + b + c + e; if (n === 0 || n === 4) continue; const U = () => ek(x, y, 0), A = () => ek(x, y + 1, 0), L = () => ek(x, y, 1), R = () => ek(x + 1, y, 1), g = (p, q) => son.set(p, q);
    if (a && !b) { if (c && !e) { g(U(), L()); g(A(), R()); continue; } g(U(), c ? R() : e ? A() : L()); } else if (b && !a) { if (e && !c) { g(R(), U()); g(L(), A()); continue; } g(c ? (e ? L() : A()) : R(), U()); } else if (a) { if (c && !e) g(A(), L()); else if (e && !c) g(R(), A()); else g(R(), L()); } else if (c && e) g(L(), R()); else if (c) g(A(), R()); else g(L(), A());
  }
  const out = []; while (son.size) { const [b0] = son.keys(), l = []; let p = b0; while (son.has(p)) { l.push(nok.get(p)); const q = son.get(p); son.delete(p); p = q; } if (l.length > 5) { const r = sadeler(l, eps); if (r.length > 2) out.push(r); } } return out;
}
function sadeler(l, eps) {
  const n = l.length, tut = new Uint8Array(n); let u = 0, m = -1; for (let i = 0; i < n; i++) { const q = Math.hypot(l[i][0] - l[0][0], l[i][1] - l[0][1]); if (q > m) { m = q; u = i; } } tut[0] = tut[u] = 1; const y = [[0, u], [u, n]];
  while (y.length) { const [a, b] = y.pop(), p = l[a], q = l[b % n], dx = q[0] - p[0], dy = q[1] - p[1], L = Math.hypot(dx, dy) || 1; let e = eps, k = -1; for (let i = a + 1; i < b; i++) { const t = Math.abs((l[i][0] - p[0]) * dy - (l[i][1] - p[1]) * dx) / L; if (t > e) { e = t; k = i; } } if (k > 0) { tut[k] = 1; y.push([a, k], [k, b]); } }
  return l.filter((_, i) => tut[i]);
}
const alanIsaret = (l) => { let a = 0; for (let i = 0, j = l.length - 1; i < l.length; j = i++) a += l[j][0] * l[i][1] - l[i][0] * l[j][1]; return a / 2; };
function harf(ch) {                                 // {a: ilerleme, p: konum, r: renk}; 1 birim = yazı boyu. Açık renk harf, koyu yan yüz, altında koyu taban
  if (harfler[ch]) return harfler[ch]; const W = HP * 1.9 | 0, H = HP * 1.8 | 0, k = harfTuval ||= Object.assign(document.createElement('canvas'), { width: W, height: H }).getContext('2d', { willReadFrequently: true }), X = HP * 0.35, Y = HP * 1.25, p = [], r = [];
  k.font = `700 ${HP}px "Segoe UI",system-ui,Roboto,Arial,sans-serif`; k.lineJoin = 'round'; const koy = (P, R) => { p.push(...P); r.push(...R); }, yx = (q) => [(q[0] - X) / HP, (q[1] - Y) / HP];
  let ta = 0; const govde = (eps, y0, y1, ust, yan) => {
    const l = konturlar(k.getImageData(0, 0, W, H).data, W, H, eps).map((q) => [q, alanIsaret(q)]), en = l.reduce((a, b) => (Math.abs(b[1]) > Math.abs(a[1]) ? b : a), [null, 0])[1], dis = l.filter((q) => q[1] * en > 0), ic = l.filter((q) => q[1] * en < 0);
    for (const [q] of dis) {
      const D = ic.filter(([z]) => icinde(q, z[0][0], z[0][1])).map(([z]) => z), T = THREE.ShapeUtils.triangulateShape(q.map((z) => new THREE.Vector2(...z)), D.map((z) => z.map((a) => new THREE.Vector2(...a)))), hep = [...q, ...D.flat()].map(yx);
      for (const t of T) { const [a, b, c] = t.map((z) => hep[z]), ters = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]) > 0; for (const z of ters ? [a, c, b] : [a, b, c]) koy([z[0], y1, z[1]], ust); }
      for (const z of [q, ...D]) { const n = z.length, t = alanIsaret(z) * (z === q ? 1 : -1) > 0; for (let i = 0; i < n; i++) { let a = yx(z[i]), b = yx(z[(i + 1) % n]); if (t) [a, b] = [b, a]; const L = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, g = 0.72 + 0.28 * ((b[1] - a[1]) * -0.5 + (b[0] - a[0]) * 0.86) / L, R = yan.map((e) => e * g); for (const e of [[a, y0], [b, y1], [b, y0], [a, y0], [a, y1], [b, y1]]) koy([e[0][0], e[1], e[0][1]], R); } }
    }
  };
  if (ch.trim()) { k.clearRect(0, 0, W, H); k.fillText(ch, X, Y); govde(0.3, 0.03, 0.2, renkAd.ust, renkAd.yan); ta = p.length; k.clearRect(0, 0, W, H); k.lineWidth = HP * 0.15; k.strokeText(ch, X, Y); k.fillText(ch, X, Y); govde(0.9, 0, 0.03, renkAd.taban, renkAd.taban); }
  return harfler[ch] = { a: k.measureText(ch).width / HP, p, r, ta };
}
const enAd = (t, b = 1) => [...t].reduce((a, c) => a + harf(c).a, 0) * b;
function duzenler(kod, ad, alan) {                  // üstte oda kodu, ortada adın tek ya da iki satırlı düzeni, altta m²
  const k = ad.split(' '), D = [[ad]]; if (k.length > 1) { let e = null; for (let i = 1; i < k.length; i++) { const a = [k.slice(0, i).join(' '), k.slice(i).join(' ')], w = Math.max(...a.map((t) => enAd(t))); if (!e || w < e.w) e = { a, w }; } D.push(e.a); }
  return D.map((s) => { const l = [...(kod ? [[kod, 0.86, 1]] : []), ...s.map((t) => [t, 1]), ...(alan ? [[alan, 0.8]] : [])]; return { l, w: Math.max(...l.map(([t, b]) => enAd(t, b))) + 0.16, h: l.reduce((a, [, b]) => a + (b < 1 ? b + 0.12 : 1.12), 0) }; });
}
function yaziGeo(d, arka) {                         // arka: yalnız ön yüzler, önce açık taban (duvar arkasındaki soluk hâli kendi üstüne binmesin)
  const P = [], R = [], es = (e, u) => Math.abs(e[0] - u[0]) + Math.abs(e[1] - u[1]) < 1e-6; let y = -d.h / 2; for (const [t, b, kod] of d.l) { const s = b < 1 ? b + 0.12 : 1.12; let x = -enAd(t, b) / 2; y += s; const yy = y - 0.3 * b;
    for (const c of t) { const g = harf(c), koy = (i) => { P.push(x + g.p[i] * b, g.p[i + 1] * b, yy + g.p[i + 2] * b); const e = [g.r[i], g.r[i + 1], g.r[i + 2]]; R.push(...(kod && es(e, renkAd.ust) ? renkAd.kod : e)); };
      if (!arka) for (let i = 0; i < g.p.length; i += 3) koy(i); else { for (let i = g.ta; i < g.p.length; i += 9) if (g.p[i + 1] > 0.02 && g.p[i + 4] > 0.02 && g.p[i + 7] > 0.02) { koy(i); koy(i + 3); koy(i + 6); } for (let i = 0; i < g.ta; i += 9) if (es([g.r[i], g.r[i + 1]], renkAd.ust)) { koy(i); koy(i + 3); koy(i + 6); } } x += g.a * b; } }
  const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(P, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(R, 3)); g.computeBoundingSphere(); return g;
}
const gAd = { m: new Map(), grup: new THREE.Group(), kz: null }, gR = new THREE.Raycaster().ray, gX = new THREE.Vector3(), gY = new THREE.Vector3(), gZ = new THREE.Vector3(0, -1, 0), gM = new THREE.Matrix4(); scene.add(gAd.grup);
function gIsin(x, y, z, dx, dy, dz = 0) { gR.origin.set(x, z, -y); gR.direction.set(dx, dz, -dy); const h = S.bvhTam.raycastFirst(gR, THREE.DoubleSide); return h ? h.distance : 99; }
function esyalar(xs, ys, z) {                       // mahalin içindeki yerleşik parçalar (amfi basamağı, dolap); çarpışma ağında yoklar
  const l = [], x0 = Math.min(...xs), x1 = Math.max(...xs), y0 = Math.min(...ys), y1 = Math.max(...ys); for (const f of fams) if (!f.tas && !f.ufak) for (let i = 0; i < f.n; i++) { const c = f.c, R = c[i * 4 + 3], x = c[i * 4], h = c[i * 4 + 1], y = -c[i * 4 + 2]; if (x + R > x0 && x - R < x1 && y + R > y0 && y - R < y1 && h + R > z + 1.7 && h - R < z + 6) l.push({ f, c: new THREE.Vector3(x, h, -y), R, M: new THREE.Matrix4().fromArray(f.m, i * 16).invert() }); }
  const a = new THREE.Vector3(), b = new THREE.Vector3(), O2 = new THREE.Vector3(), Y2 = new THREE.Vector3(), hep = () => true, n3 = new THREE.Matrix3();
  return (x, y, h, dx, dy, dz, en, uz) => { let yk = 0; a.set(x, h, -y); b.set(dx, dz, -dy); for (const e of l) { O2.copy(e.c).sub(a); const t = O2.dot(b); if (t < -e.R || t - e.R > en || O2.lengthSq() - t * t > e.R * e.R) continue; const k = Y2.copy(b).applyMatrix3(n3.setFromMatrix4(e.M)).length(); Y2.divideScalar(k); O2.copy(a).applyMatrix4(e.M); for (const w of e.f.L[0].ms) { const r = ucgen(w.geometry.attributes.position.array, w.geometry.index.array, O2, Y2, (yk || en) * k, hep); if (r) { if (!uz) return true; yk = r.t / k; } } } return yk; };   // uz: en yakın parçaya uzaklık, yoksa 0
}
function bosYer(o, D, enb) {                        // ortaya en yakın, çevresi yazı kadar boş nokta (amfi basamağı, dolap, kolon içine girmesin). Sığmazsa yazı küçülür
  const [ox, oy] = icNokta(o.o), z = gAd.kz[o.k], xs = o.o.map((q) => q[0]), ys = o.o.map((q) => q[1]), A = [[ox, oy]], ad = Math.max(0.4, Math.sqrt(o.m) / 9); for (let x = Math.min(...xs) + 0.4; x < Math.max(...xs); x += ad) for (let y = Math.min(...ys) + 0.4; y < Math.max(...ys); y += ad) if (icinde(o.o, x, y)) A.push([x, y]);
  A.sort((a, b) => Math.hypot(a[0] - ox, a[1] - oy) - Math.hypot(b[0] - ox, b[1] - oy)); const kenar = (x, y) => { let m = 1e9; for (let i = 0, j = o.o.length - 1; i < o.o.length; j = i++) { const [ax, ay] = o.o[j], [bx, by] = o.o[i], u = bx - ax, v = by - ay, t = Math.max(0, Math.min(1, ((x - ax) * u + (y - ay) * v) / (u * u + v * v || 1))); m = Math.min(m, Math.hypot(ax + u * t - x, ay + v * t - y)); } return m; }, K = A.slice(0, 30).map(([x, y]) => ({ x, y, e: kenar(x, y), h: {} })), YON = [0, 1, 2, 3, 4, 5].map((i) => [Math.cos(i * Math.PI / 3), Math.sin(i * Math.PI / 3)]); let es = null;
  const boy = (q, k0) => q.h[k0] ??= gIsin(q.x, q.y, z + k0 + 1.6, 0, 0, -1) < 1.2 ? 0 : k0 + 1.6 + gIsin(q.x, q.y, z + k0 + 1.6, 0, 0, 1) - 0.12;   // bu noktada yazının çıkabileceği üst kot
  const dolu = (q, t, k, s, R) => YON.some(([a, b]) => gIsin(q.x, q.y, z + t - k.h * s / 2, a, b) < R) || es(q.x, q.y, z + t, 0, 0, -1, k.h * s + 0.1) || YON.some(([a, b]) => es(q.x, q.y, z + t - k.h * s, a, b, 0, R));
  const ustu = (q, k0, t) => { let c = boy(q, k0); for (let i = 0; i < 8 && c - t > 1.95; i++) { const u = es(q.x, q.y, z + c, 0, 0, -1, c - t, true); if (!u) return 0; if (u >= 1.95) return c - u; c -= u + 0.02; } return 0; };   // yazının üstünde, basılacak yeri olan yüzey (amfi basamağı): yazı onun altında kalmasın
  for (const kat of [1, 0.7, 0.45]) for (const k of D) { const s = Math.max(0.07, enb * kat), R = k.w * s / 2 + 0.06;
    for (const k0 of [0, 1.6]) for (const q of K) { if (q.e < R) continue; const ty = Math.max(2.15, 1.35 + k.h * s); let t = Math.min(ty + k0, boy(q, k0)); es ??= esyalar(xs, ys, z); if (t < k0 + 1.95 || dolu(q, t, k, s, R)) continue; const u = ustu(q, k0, t); if (u) { t = Math.min(u + 1.3 + k.h * s, boy(q, k0)); if (dolu(q, t, k, s, R)) continue; } return { k, s, x: q.x, y: q.y, t, u }; } }
  const k = D[D.length - 1], s = Math.max(0.07, Math.min(enb, (2 * K[0].e - 0.1) / k.w)); return { k, s, x: ox, y: oy, t: Math.min(Math.max(2.1, 1.3 + k.h * s), boy(K[0], 0) || 9), dar: true };
}
function adYeri(o) {
  const D = duzenler(o.no, ceviri(o.ad), alanYaz(o.m)), q = bosYer(o, D, Math.min(0.8, 0.17 + 0.011 * Math.sqrt(o.m))); return { o, a: 0, r: q, dar: !!q.dar, p: new THREE.Vector3(q.x, gAd.kz[o.k] + q.t - q.k.h * q.s / 2, -q.y) };
}
function gezAd(dt) {
  const ac = S.on && !K3 && !S.str && !jiro.on, G = gAd.grup; G.visible = ac; if (!ac) return; gAd.kz ||= Object.fromEntries(S.site.kat.map(([k, , z]) => [k, z])); const X = camera.position.x, Y = -camera.position.z, H = S.pos.y - EYE, f = innerHeight / 2 / Math.tan(camera.fov * RAD / 2), aday = []; let kur = true;
  for (const o of S.site.oda) {
    const dz = H - gAd.kz[o.k]; let x = gAd.m.get(o), yak = dz > -0.9 && dz < 2.2 + (x?.r.u || 0) && o.o?.length > 2; if (yak) { const b = o.kt ||= o.o.reduce((a, [x, y]) => [Math.min(a[0], x), Math.min(a[1], y), Math.max(a[2], x), Math.max(a[3], y)], [1e9, 1e9, -1e9, -1e9]); yak = X > b[0] - 16 && X < b[2] + 16 && Y > b[1] - 16 && Y < b[3] + 16; }
    if (!x) { if (!yak || !kur) continue; kur = false; gAd.m.set(o, x = adYeri(o)); }   // karede en çok bir mahal hazırlanır
    x.h = 0; if (!yak) continue; gX.copy(x.p).sub(camera.position); const u = gX.length(), en = x.r.k.w * x.r.s; if (u > x.r.s * f / 8 || u < Math.max(0.9, en * 0.6)) continue; gY.copy(x.p).applyMatrix4(camera.matrixWorldInverse); if (gY.z > -0.3) continue;
    x.u = u; x.e = [gY.x * f / -gY.z, gY.y * f / -gY.z, en * f / u / 2, x.r.k.h * x.r.s * f / u / 2]; if (x.e[2] * 2 < innerWidth * 1.15) aday.push(x);
  }
  aday.sort((a, b) => a.u - b.u); const yer = []; let arka = 0;           // yakındaki önce; ekranda üst üste binen ve duvar arkasında uzak kalan yazılmaz
  for (const x of aday.slice(0, 24)) {
    if (yer.some((q) => Math.abs(q[0] - x.e[0]) < q[2] + x.e[2] + 6 && Math.abs(q[1] - x.e[1]) < q[3] + x.e[3] + 4)) continue; gX.copy(x.p).sub(camera.position).divideScalar(x.u); gR.origin.copy(camera.position); gR.direction.copy(gX); const h = S.bvhTam.raycastFirst(gR, THREE.DoubleSide);
    if (h && h.distance < x.u - 0.1) { if (!S.room || x.u > x.r.s * f / 14 || arka >= 3) continue; arka++; } x.h = 1; yer.push(x.e);
  }
  for (const x of gAd.m.values()) {
    if (!x.h && !x.a) continue; x.a = x.h ? Math.min(1, x.a + dt * 5) : Math.max(0, x.a - dt * 7);
    if (!x.m) { x.m = new THREE.Group(); x.m.matrixAutoUpdate = false; x.m.userData.ad = x.o; const a = new THREE.Mesh(yaziGeo(x.r.k), adMat), b = new THREE.Mesh(yaziGeo(x.r.k, true), adArka); a.renderOrder = 6; b.renderOrder = 5; x.m.add(a, b); G.add(x.m); } x.m.visible = x.a > 0; if (!x.a) continue;
    gY.set(X - x.p.x, 0, camera.position.z - x.p.z).normalize(); gX.crossVectors(gY, gZ).normalize(); const s = x.r.s * uYumus(x.a); x.m.matrix.copy(gM.makeBasis(gX, gY, gZ)).scale(gX.setScalar(s)).setPosition(x.p); x.m.matrixWorldNeedsUpdate = true;
  }
}

// ---------- döngü ----------
const clock = new THREE.Clock(); let wt = 0, slow = 0, fast = 0, hold = false;
function frame() {
  if (!jiro.xr) requestAnimationFrame(frame); const dt = clock.getDelta(); if (hold) return;
  if (S.on) {
    if (K3 && !K3.cik) uc3Kare(Math.min(dt, 0.05)); else { if (!jiro.on || !sahaKare(Math.min(dt, 0.05))) step(Math.min(dt, 0.05)); if (K3) uc3Kare(Math.min(dt, 0.05)); } if (jiro.kam && jiro.q) camera.quaternion.copy(jiro.q); kanatKare(Math.min(dt, 0.1)); if ((wt += dt) > 0.25) { wt = 0; where(false); } gezAd(Math.min(dt, 0.1)); me(); miniCiz(); camera.updateMatrixWorld(); if (etiket.length || imlec.visible) etiketler(); if (N.igne.length) notCiz(); expose(1 - Math.exp(-dt * 2.5)); const kirli = dirty; pick(false); if (kes) kesKare(); ciz(K3 ? uc3Ciz(kirli) : kirli);
    if (dt > 0.03 && dt < 0.4 && clock.elapsedTime - (NET.acik ??= clock.elapsedTime) > 12) slow++; else slow = Math.max(0, slow - 0.5);   // ilk saniyelerdeki yükleme yavaşlığı sayılmaz
    if (ratio < ORAN && NET.dene < 2 && ao.enabled) { if (dt < 0.02 && !NET.bos) NET.iyi++; else if (dt > 0.03) NET.iyi = 0; if (NET.iyi > 900) { NET.iyi = 0; NET.dene++; ratio = ORAN; resize(); } }   // rahatlayınca bir daha dene
    if (slow > 70) { slow = 0; if (ratio > 0.8) { ratio = Math.max(0.75, ratio * 0.82); resize(); } else if (ao.enabled) { ao.enabled = false; duz.enabled = true; for (const t of [composer.renderTarget1, composer.renderTarget2]) { t.samples = 4; t.dispose(); } } }
  }
}

// ---------- dil: metinler Türkçe yazılır; İngilizce seçilince sayfadaki her yazı sözlükten çevrilir, Türkçeye dönünce aslı geri konur ----------
// sayılar anahtarda # olur. Mekân, malzeme ve ürün açıklamaları şifreli dil.json'dadır (tools/dil_yap.py), burada yalnız düğme ve iletiler durur
const EN = {
  '3B Tur': '3D Tour', '3B görünüm': '3D view', 'Planlar': 'Plans', 'Uçuş modu': 'Fly mode', 'Uç': 'Fly', 'Taşıyıcı görünümü': 'Structure view', 'Yalnız betonarme ve çelik': 'Concrete and steel only', 'Taşıyıcı': 'Structure', 'İncele': 'Inspect', 'Ürün bilgisi ve kesit': 'Product info and section', 'Ölç': 'Measure', 'Mesafe ve kot': 'Distance and level', 'Notlar': 'Notes', 'Not ekle, onayla': 'Add notes, approve', 'Nasıl gezilir': 'How to move around', 'Tam ekran': 'Full screen',
  'Mekânlar': 'Places', 'Önceki mekân': 'Previous place', 'Sonraki mekân': 'Next place', 'bakılan yöne': 'towards view', 'yüksel': 'up', 'alçal': 'down', 'hızlı': 'fast', 'Boşluk': 'Space', 'yürüyüşe dön': 'back to walking', 'Yürüme kolu': 'Walking joystick', 'Küçük harita, kat planını aç': 'Mini map, open floor plan', 'Kat planını aç': 'Open floor plan', 'Yüksel': 'Up', 'Alçal': 'Down',
  'Sahada': 'On site', 'Saha': 'Site', 'Proje': 'Project', 'Projenin görünürlüğü': 'Project visibility', 'Kamera': 'Camera', 'Yerimi değiştir': 'Change my position', 'Bitir': 'Finish',
  'Merdiven': 'Stairs', 'Yangın Merdiveni': 'Fire stairs', 'Kapı': 'Door', 'Pencere': 'Window', 'Akıllı tahta': 'Smart board', 'Servis penceresi': 'Serving hatch', 'Kendiliğinden': 'Automatic', 'Açık': 'Open', 'Kapalı': 'Closed', 'Açıklık': 'Opening', 'Kapıya tıkla, aç ya da kapat': 'Click a door to open or close it', 'Kapıya dokun, aç ya da kapat': 'Tap a door to open or close it', 'Bu kapıyı kapalı tuttunuz. Geçmek için kapıya tıklayıp açın': 'You are keeping this door closed. Click the door to open it', 'Görüş açısı': 'Field of view', 'Sıfırla': 'Reset', 'Yürü': 'Walk', 'Hızlı yürü': 'Walk fast', 'Uç / yürü': 'Fly / walk', 'Köşedeki kolla yürü': 'Walk with the joystick', 'Sürükle, etrafa bak': 'Drag to look around', 'Kaydır, yakınlaş': 'Scroll to zoom', 'İki parmakla yakınlaş': 'Pinch to zoom', 'Zemine tıkla, oraya git': 'Click the floor to go there', 'Zemine dokun, oraya git': 'Tap the floor to go there',
  'Kapat': 'Close', 'Kesit al': 'Section', 'Dikey': 'Vertical', 'Yatay': 'Horizontal', 'Kesiti kaydır': 'Move section', 'Diğer taraftan bak': 'View from other side', 'Aşağı bak': 'Look down', 'Yukarı bak': 'Look up', 'Mesafe': 'Distance', 'Kot': 'Level', 'Kesit açık kaldı, kesilen yüzeyde de ölçebilirsiniz.': 'The section is still on; you can measure on the cut face too.', 'Ölçüleri temizle': 'Clear measurements',
  'İkinci noktaya tıklayın': 'Click the second point', 'Kotunu görmek istediğiniz noktaya tıklayın': 'Click a point to see its level', 'İki noktaya tıklayın; köşelere kendiliğinden yapışır': 'Click two points; it snaps to corners', 'yatay # · düşey #': 'horizontal # · vertical #',
  'Bilgisini görmek istediğiniz parçaya tıklayın': 'Click an element to see its details', 'Ürün bilgileri yükleniyor': 'Loading product info', 'Ürün bilgileri yüklenemedi, tekrar tıklayın': 'Product info could not be loaded, click again',
  'Aile': 'Family', 'Kat': 'Level', 'Malzeme': 'Material', 'Kapı/pencere ölçüsü': 'Door/window size', 'Kalınlık': 'Thickness', 'Uzunluk': 'Length', 'Yükseklik': 'Height', 'Alan': 'Area', 'Hacim': 'Volume', 'Dış ölçü': 'Overall size', 'Alt / üst kot': 'Bottom / top level', 'Yangın dayanımı': 'Fire rating', 'Üretici': 'Manufacturer', 'Açıklama': 'Description', 'Poz': 'Mark', 'Revit dosyası': 'Revit file', 'Revit no': 'Revit ID', 'Katmanlar (dıştan içe)': 'Layers (exterior to interior)', 'Katman': 'Layer', 'Malzeme girilmemiş': 'No material assigned',
  'ana katman': 'core', 'alt katman': 'substrate', 'yalıtım': 'insulation', 'dış kaplama': 'exterior finish', 'iç kaplama': 'interior finish', 'membran': 'membrane', 'trapez': 'metal deck',
  'Not ekle': 'Add note', 'Vazgeç': 'Cancel', 'Hatalı yere dokunun': 'Tap the spot to be fixed', '# yer seçildi, ekleyebilirsiniz': '# selected, you can add more', '# yer': '# places', 'Notu yaz': 'Write note', 'Yer ekle': 'Add place', 'Sonraki yer': 'Next place', 'Tüm notlar': 'All notes', 'Seçilen yer, kaldır': 'Selected place, remove', 'Bir nota en çok 20 yer eklenir': 'A note can have at most 20 places', 'Nota dokununca o yere gidilir.': 'Tap a note to go to its place.', 'Henüz not yok.': 'No notes yet.', 'Revize iste': 'Request revision', 'Revize iste (# açık not)': 'Request revision (# open)', 'Notları gönder': 'Send notes', 'Kopyala': 'Copy', 'Tek bağlantıyla gider: WhatsApp ya da e-posta.': 'Sent as a single link: WhatsApp or e-mail.', 'Bağlantı kopyalanır; WhatsApp ya da e-postaya yapıştırıp gönderin.': 'The link is copied; paste it into WhatsApp or an e-mail.',
  'Yeni not': 'New note', 'Not #': 'Note #', 'Notunuz': 'Your note', 'Burada ne düzeltilsin?': 'What should be fixed here?', 'Önce notu yazın.': 'Write the note first.', 'Adınız': 'Your name', 'Adınız (isteğe bağlı)': 'Your name (optional)', 'Kaydet': 'Save', 'Açık': 'Open', 'Bakılıyor': 'In progress', 'Düzeltildi': 'Fixed', 'Yanıt': 'Reply', 'Geri': 'Back', 'Düzenle': 'Edit', 'Sil': 'Delete', 'Silinsin mi?': 'Delete it?', 'Açık not var': 'Has open notes', '✓ Sorun yok': '✓ No issues', 'Sorun yok': 'No issues', '# / # mekân onaylı': '# / # places approved',
  'Not kaydedildi': 'Note saved', 'Not bu cihazda saklanamadı': 'The note could not be stored on this device', '# not geldi': '# notes received', 'Gelen notlar zaten sizde var': 'You already have these notes', 'Bağlantıdaki notlar okunamadı': 'The notes in the link could not be read', 'Gönderilemedi, "Kopyala" ile deneyin': 'Could not be sent, try "Copy"', 'Kopyalandı, mesaja yapıştırıp gönderin': 'Copied, paste it into a message', 'Kopyalanamadı, tekrar deneyin': 'Could not be copied, try again',
  'Mekân seç': 'Choose a place', 'Mekân seçin': 'Choose a place', 'Tümü': 'All', 'Dış mekân': 'Outdoors', 'Kat planları': 'Floor plans', 'Plan görünümü': 'Plan view', '2B': '2D', '3B': '3D', 'Planı büyüt': 'Enlarge plan', 'Sola döndür': 'Rotate left', 'Sağa döndür': 'Rotate right', 'Yakınlaştır': 'Zoom in', 'Uzaklaştır': 'Zoom out', 'Üstten bak': 'Top view', 'Eğik bak': 'Tilted view',
  'Sürükle: kaydır. Sağ tuşla sürükle: döndür. Bir yere tıkla: oraya in.': 'Drag to pan. Right-drag to rotate. Click a spot to go down there.', 'Tek parmak kaydırır, iki parmak döndürür ve yakınlaştırır. Bir yere dokunun, oraya inilir.': 'One finger pans, two fingers rotate and zoom. Tap a spot to go down there.',
  'Üye adı': 'Member name', 'Şifre': 'Password', 'Giriş yap': 'Sign in', 'Denetleniyor': 'Checking', 'Üye adı ya da şifre yanlış.': 'Wrong member name or password.', 'Giriş denetlenemedi, tekrar deneyin.': 'Sign-in could not be checked, try again.',
  'Açılıyor': 'Loading', 'Bu tur yalnızca size gönderilen özel bağlantıyla açılır.': 'This tour opens only with the private link sent to you.', 'Erişim anahtarı': 'Access key', 'Bağlantıyı yapıştırın': 'Paste the link', 'Aç': 'Open', 'Anahtar tanınmadı. Size gönderilen bağlantının tamamını yapıştırın.': 'Key not recognised. Paste the complete link sent to you.', 'Bu anahtar bu turu açmıyor.': 'This key does not open this tour.', 'Bağlantıdaki anahtar eksik ya da bozuk.': 'The key in the link is incomplete or damaged.', 'Bu sayfa güvenli (https) bağlantı ister.': 'This page needs a secure (https) connection.', 'Dosya biçimi tanınmadı.': 'File format not recognised.', 'Dosya okunamadı (#)': 'File could not be read (#)',
  'Mobilya yükleniyor': 'Loading furniture', 'Çelik çatı yükleniyor': 'Loading steel roof', 'Bir bölüm yüklenemedi. Sayfayı yenileyin.': 'A part could not be loaded. Refresh the page.', 'Çeviri yüklenemedi, tekrar deneyin': 'Translation could not be loaded, try again', 'Buraya yürünemiyor': 'You cannot walk there', 'Burada basılacak zemin yok': 'There is no floor to stand on here', 'Ekran kartı belleği yetmiyor. Açık oyun ve programları kapatıp sayfayı yenileyin.': 'Not enough graphics memory. Close games and other programs, then refresh the page.', 'Görüntü kesildi. Sayfayı yenileyin.': 'The display was interrupted. Refresh the page.', 'Görüntü kesildi, kaldığınız yerden açılıyor': 'The display was interrupted, reopening where you left off',
  'Bu tarayıcı kamerayı açamıyor': 'This browser cannot open the camera', 'Kamera izni verilmedi': 'Camera permission was not given', 'Kamera açılamadı': 'The camera could not be opened', 'Sürükleyip projeyi sahayla üst üste getirin': 'Drag to line the project up with the site', 'Sürükleyip üst üste getirin; boyu tutmuyorsa iki parmakla açın': 'Drag to line them up; pinch if the size does not match', 'Bu cihazda hareket algılayıcı yok': 'This device has no motion sensor', 'Hareket izni verilmedi, tarayıcı ayarından açıp yeniden deneyin': 'Motion permission was not given; allow it in the browser settings and try again', 'Planı iki parmakla yakınlaştırıp bulunduğunuz yere dokunun': 'Pinch to zoom the plan, then tap where you are standing', 'Bir kolona ya da kapıya doğrultun, parmakla sürükleyip görüntüyü üstüne getirin': 'Point at a column or door, then drag the image onto it',
};
const DIL = { k: 'tr', v: null, m: new WeakMap() }, ATLA = '#okuMetin,#okuCevap,#notUl strong,#wNo', SAYI = /\d+(?:[.,]\d+)*/g;   // ATLA: kişinin kendi yazdığı, çevrilmez
const yerel = () => (DIL.k === 'en' ? 'en-US' : 'tr-TR'), ondalik = (t) => (DIL.k === 'en' ? t : t?.replace('.', ','));
function sozluk(t) {
  const v = EN[t] ?? DIL.v?.[t]; if (v != null) return v; const n = [], u = t.replace(SAYI, (x) => { n.push(x); return '#'; }), w = n.length ? EN[u] ?? DIL.v?.[u] : null; let i = 0;
  return w == null ? null : w.replace(/#/g, () => n[i++].replace(/^(\d+),(\d{1,2})$/, '$1.$2'));
}
function ceviri(s) {                                // Türkçe metnin seçili dildeki karşılığı; sözlükte yoksa olduğu gibi kalır
  if (DIL.k === 'tr' || !s) return s; const q = s.trim(); if (!q) return s; let t = sozluk(q); if (t == null) { t = q.replace(/^Not (?=\d+: )/, 'Note ').replace(/^Yüklenemedi: (.*)$/, (_, x) => 'Could not be loaded: ' + (sozluk(x) ?? x)); if (t === q && / · |\n/.test(q)) t = q.split(/( · |\n)/).map((x) => sozluk(x) ?? x).join(''); }
  return t === q ? s : s.replace(q, () => t);
}
const cevEl = ['aria-label', 'title', 'placeholder'], cevOku = (n, a) => (a ? n.getAttribute(a) : n.data), cevYaz = (n, a, t) => { if (a) n.setAttribute(a, t); else n.data = t; };
function cev(n, a) {                                // a: öznitelik adı, yoksa n bir metin düğümü
  const x = cevOku(n, a), k = a || 'metin'; if (!x || (!a && n.parentElement?.closest(ATLA))) return; const o = DIL.m.get(n) || {}; if (o[k]?.en === x) return;
  const t = ceviri(x); if (t === x) delete o[k]; else { o[k] = { tr: x, en: t }; cevYaz(n, a, t); } DIL.m.set(n, o);
}
function cevAsil(n, a) { const o = DIL.m.get(n)?.[a || 'metin']; if (o && o.en === cevOku(n, a)) cevYaz(n, a, o.tr); }
function cevAgac(k, is) {
  if (k.nodeType === 3) { is(k); return; } if (k.nodeType !== 1) return; const w = document.createTreeWalker(k, 5), l = []; for (let n = k; n; n = w.nextNode()) l.push(n);
  for (const n of l) if (n.nodeType === 3) is(n); else for (const a of cevEl) if (n.hasAttribute(a)) is(n, a);
}
const cevIzle = new MutationObserver((l) => { for (const m of l) if (m.type === 'childList') m.addedNodes.forEach((n) => cevAgac(n, cev)); else cev(m.target, m.attributeName || undefined); });
const terscevir = (t) => t.replace(/\d[\d.,]*/g, (x) => x.replace(/[.,]/g, (c) => (c === '.' ? ',' : '.')));
async function dilSec(k) {
  if (k === 'en' && !DIL.v && S.site) try { DIL.v = await load('dil.json', 'json'); } catch (e) { console.error(e); note('Çeviri yüklenemedi, tekrar deneyin'); return; }
  cevIzle.disconnect(); cevAgac(document.body, cevAsil); if (k !== DIL.k) for (const b of document.querySelectorAll('.etk *')) for (const n of b.childNodes) if (n.nodeType === 3) n.data = terscevir(n.data);
  DIL.k = k; document.documentElement.lang = k; DIL.b ||= document.title; document.title = ceviri(DIL.b);
  $('uyeDil').textContent = k === 'en' ? 'Türkçe' : 'English'; $('uyeDil').lang = k === 'en' ? 'tr' : 'en'; $('dilBtn').textContent = k === 'en' ? 'TR' : 'EN'; $('dilBtn').lang = k === 'en' ? 'tr' : 'en'; $('dilBtn').title = k === 'en' ? 'Türkçe' : 'English'; $('dilBtn').setAttribute('aria-label', $('dilBtn').title);
  if (k === 'en') { cevAgac(document.body, cev); cevIzle.observe(document.body, { subtree: true, childList: true, characterData: true, attributes: true, attributeFilter: cevEl }); }
  if (!S.on) return; uAd.k = null; for (const m of gAd.grup.children) for (const q of m.children) q.geometry.dispose(); gAd.grup.clear(); gAd.m.clear(); where(true); if (!$('places').hidden) listPlaces(); if (!$('plan').hidden) { openPlan(); pins(); } if (secili) incYaz(); notTazele();
}
$('uyeDil').onclick = () => $('dilBtn').click(); $('dilBtn').onclick = () => { const k = DIL.k === 'en' ? 'tr' : 'en'; dilSec(k).then(() => { if (DIL.k === k) try { localStorage.setItem('tur-dil', k); } catch { /* yalnız bu açılışta */ } }); };

function durumYaz(t) { $('status').textContent = t; $('status').hidden = !t; }
function status(t) { S.durumY = t; if (!noteAcik) durumYaz(t); }
async function init() {
  let dil = null; try { dil = localStorage.getItem('tur-dil'); } catch { /* kayıt kapalı */ }
  resize(); if (dil === 'en') dilSec('en');
  try {
    await unlock();
    S.site = await load('site.json', 'json'); if (S.site.baslik) { DIL.b = S.site.baslik; document.title = ceviri(DIL.b); $('tBrand').textContent = S.site.marka; }
    if (DIL.k === 'en') await dilSec('en');
    S.plan = await load('plan.bin', 'raw'); introP = 0.05; drawIntro();
    S.parts = [...Array(9).keys()].slice(1, CFG.parts || 4); const need = { 'malzeme.json': 0.02, 'doku.bin': 16, 'isik.bin': 0.16, 'isik2.bin': 1.1, 'zemin.json': 0.01, 'zemin.bin': 0.12, 'yapi.bin': 8.4, 'carpisma.bin': 3.5, 'aile0.bin': 15.8 }, got = {}, total = Object.values(need).reduce((a, b) => a + b);
    const tell = (n) => (b) => { got[n] = Math.min(need[n], b / 1e6); if (S.fail) return; const p = Object.values(got).reduce((a, b) => a + b) / total; $('loadPct').textContent = Math.round(p * 100) + ' %'; if (p - introP > 0.02) { introP = p; drawIntro(); } };
    const L = (n, k) => load(n, k, tell(n)); const [rows, tex, light, light2, shell, col, f0, zj, zb] = await Promise.all([L('malzeme.json', 'json'), L('doku.bin', 'pack'), L('isik.bin', 'light'), L('isik2.bin', 'light'), L('yapi.bin', 'static'), L('carpisma.bin', 'collider'), L('aile0.bin', 'family'), L('zemin.json', 'json'), L('zemin.bin', 'pack')]);
    introP = 1; drawIntro(); $('loadPct').textContent = '100 %';
    rows.push({ c: [238, 239, 240], r: 0.55, m: 0, op: 1 }); celikM = rows.length - 1; await loadTextures(tex, rows); makeMaterials(rows); setLight(light, light2); await setFloor(zj, zb); addStatic(shell); addFamilies(f0, 0);
    const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.BufferAttribute(col.pos, 3)); g.setIndex(new THREE.BufferAttribute(col.idx, 1)); S.strIdx = col.idx.slice(0, col.ts); S.colPos = col.pos; S.bvh = S.bvhTam = new MeshBVH(g); S.cam = col.cam;
    goStop(Math.max(0, stops().findIndex((d) => d.bas)), false); if (KES.p && Date.now() - KES.t < 12e4) { [S.pos.x, S.pos.y, S.pos.z, S.yaw, S.pitch] = KES.p; eyeY = S.pos.y; if (KES.p[5]) { S.on = true; setFly(true); } }
    step(0.016); camera.updateMatrixWorld(); bakeShadow(); expose(1); pick(false); composer.render(); if (KES.p) sessionStorage.setItem('kesinti', JSON.stringify({ n: KES.n }));
    S.on = true; frame(); notAc(); $('intro').classList.add('gone'); document.body.classList.add('open'); if (KES.p || !uc3Acilis()) { show('help', 'helpBtn', true); setTimeout(hideHelp, 14000); }
    ask(workers[0], { url: assetUrl('rota.bin'), kind: 'rota' }).then(() => { S.rota = true; }).catch((e) => console.error(e));
    status('Mobilya yükleniyor'); load('kucuk.bin', 'pack').then(({ h, o, u }) => { S.thumbs = {}; for (const [k, [a, n]] of Object.entries(h)) S.thumbs[+k] = URL.createObjectURL(new Blob([u.subarray(o + a, o + a + n)], { type: 'image/jpeg' })); if (!$('places').hidden) listPlaces(); }).catch(() => {});
    await Promise.all(S.parts.map((i) => load(`aile${i}.bin`, 'family').then((f) => addFamilies(f, i))));
    addStatic(await load('celik.bin', 'static'), true); bakeShadow(); status(''); S.ready = true;
  } catch (e) {
    if (e instanceof LockedError) { $('loadLine').hidden = true; $('lock').hidden = false; $('lockMsg').textContent = e.message; return; }
    console.error(e); if (S.on) status('Bir bölüm yüklenemedi. Sayfayı yenileyin.'); else { S.fail = true; $('loadText').textContent = 'Yüklenemedi: ' + e.message; $('loadPct').textContent = ''; }
  }
}
$('lock').addEventListener('submit', (e) => { e.preventDefault(); const k = keyFromText($('lockKey').value.trim()); if (!k) { $('lockMsg').textContent = 'Anahtar tanınmadı. Size gönderilen bağlantının tamamını yapıştırın.'; return; } location.hash = anahtarEk(k); location.reload(); });
if (CFG.enc) addEventListener('hashchange', () => location.reload());

// otomatik kontrol ve küçük resim çekimi için
async function kareAl(w, h) {                       // yerel sınama: bulunulan yerden kare
  if (K3) { for (let i = 0; i < 80 && K3; i++) uc3Kare(0.05); camera.updateMatrixWorld(); expose(1); pick(false); composer.render(); composer.render(); return new Promise((r) => canvas.toBlob(r, 'image/jpeg', 0.88)); }
  hold = true; camera.aspect = w / h; camera.updateProjectionMatrix(); camera.position.copy(S.pos); camera.rotation.set(S.pitch, S.yaw, 0); camera.updateMatrixWorld(); renderer.setPixelRatio(1); renderer.setSize(w, h, false); composer.setPixelRatio(1); composer.setSize(w, h); hoverRing.visible = false; expose(1); pick(false); if (kes) kesKare(); composer.render(); composer.render();
  const b = await new Promise((r) => canvas.toBlob(r, 'image/jpeg', 0.88)); resize(); hold = false; return b;
}
async function shot(d, w, h, fov = FOV) {
  hold = true; place(d); camera.fov = fov; camera.aspect = w / h; camera.updateProjectionMatrix(); camera.position.copy(S.pos); camera.rotation.set(S.pitch, S.yaw, 0); camera.updateMatrixWorld();
  renderer.setPixelRatio(1); renderer.setSize(w, h, false); composer.setPixelRatio(1); composer.setSize(w, h); hoverRing.visible = false; expose(1); pick(false); composer.render(); composer.render();
  const b = await new Promise((r) => canvas.toBlob(r, 'image/jpeg', 0.84)); resize(); hold = false; return b;
}
window.__tour = { KAN, kanatKare, kanatVur, kanatTikla, kanatKur, kanatKart, kanatEngel, DIL, EN, ceviri, dilSec, PZ, N, notKoy, notBaglanti, jiro, jiroOku, jiroDon, sahaKare, kameraKur, adimOku, sahaAc, plandan, vur, incele, olcTikla, olcSec, setArac, kesAc, kesKapat, kesitYap, kesYuz: () => kesV, kY, ogeYukle, etiketler, kesBilgi: () => kes, uc3: () => K3, uc3Ac, uc3Kapat, uc3Kare, uc3Test: { kat: uc3Kat, ad: uc3Adlar }, gezAd, gAd, adYeri, secim: () => secili, sabit, duz, setStr, makeEnv, SUN, setFly, where, goTo, floorHit, step, THREE, S, scene, camera, renderer, composer, NET, ciz, ao, fams, mats, vol, goStop, place, shot, kareAl, toThree, sun, bakeShadow };
init();
