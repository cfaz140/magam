/* Magazzino digitale – versione mk1.5
 * Web app senza server. I dati stanno in file JSON + foto:
 *   - modalità "cartella": in una cartella del PC (Chrome/Edge)
 *   - modalità "browser": nella memoria del browser (anche iPhone)
 * La versione definitiva userà gli stessi file su SharePoint.
 */
'use strict';

const VERSIONE_APP = 'mk1.5';
const FORMATO_DATI = 5; // v5: più foto per articolo (fotoAltre) · v4: legenda posizioni, data produzione, archivio · v2: flag "registrato" sugli scarichi · v3: lista Clienti, stato app (manutenzione), valori grezzi nelle modifiche

// ---------------------------------------------------------------- utilità
const $ = (s, el = document) => el.querySelector(s);
const $$ = (s, el = document) => Array.from(el.querySelectorAll(s));
const esc = v => String(v ?? '').replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const norm = s => String(s ?? '').toLowerCase().replace(/\s+/g, '');
// Numeri all'italiana con il punto delle migliaia sempre presente (anche 1.000–9.999) e la virgola decimale
function numeroIt(n, opz) {
  return Number(n).toLocaleString('en-US', Object.assign({ useGrouping: true }, opz)).replace(/[,.]/g, c => (c === ',' ? '.' : ','));
}
const fmtNum = n => (n === null || n === undefined || n === '') ? '' : numeroIt(n, { maximumFractionDigits: 3 });
const fmtEuro = n => (n === null || n === undefined || n === '' || Number.isNaN(Number(n))) ? '–' : (Number(n) < 0 ? '-' : '') + '€ ' + numeroIt(Math.abs(Number(n)), { minimumFractionDigits: 2, maximumFractionDigits: 2 });
const fmtData = iso => { if (!iso) return ''; const d = new Date(iso); return isNaN(d) ? iso : d.toLocaleString('it-IT', { day: '2-digit', month: '2-digit', year: 'numeric', hour: '2-digit', minute: '2-digit' }); };
const oggiISO = () => new Date().toISOString().slice(0, 10);
const adessoISO = () => { const d = new Date(); return new Date(d.getTime() - d.getTimezoneOffset() * 60000).toISOString().slice(0, 19); };
const numOrNull = v => { if (v === null || v === undefined) return null; const s = String(v).trim().replace(',', '.'); if (s === '') return null; const n = Number(s); return isNaN(n) ? NaN : n; };

function avviso(msg, errore = false) {
  const el = $('#avviso');
  el.textContent = msg; el.className = errore ? 'errore' : '';
  clearTimeout(avviso.t); avviso.t = setTimeout(() => el.className = 'nascosto', errore ? 6000 : 2500);
}

function modale(html) {
  return new Promise(risolvi => {
    const m = $('#modale'), c = $('#modale-corpo');
    c.innerHTML = html; m.classList.remove('nascosto');
    c.onclick = e => {
      const b = e.target.closest('[data-esito]');
      if (!b) return;
      m.classList.add('nascosto'); c.onclick = null;
      risolvi(b.dataset.esito);
    };
  });
}
const conferma = (html, si = 'Conferma', no = 'Annulla') =>
  modale(`${html}<div class="azioni"><button class="primario" data-esito="si">${esc(si)}</button><button data-esito="no">${esc(no)}</button></div>`).then(r => r === 'si');

// ---------------------------------------------------------------- SHA-256 (per l'impronta della password admin)
function sha256(ascii) {
  const r = (v, a) => (v >>> a) | (v << (32 - a));
  const k = [], h = [];
  let p = 2;
  for (let n = 0; n < 64; p++) {
    let primo = true;
    for (let d = 2; d * d <= p; d++) if (p % d === 0) { primo = false; break; }
    if (!primo) continue;
    if (n < 8) h[n] = (Math.pow(p, 1 / 2) * 0x100000000) | 0;
    k[n++] = (Math.pow(p, 1 / 3) * 0x100000000) | 0;
  }
  const bytes = new TextEncoder().encode(ascii);
  const l = bytes.length, w = [];
  const tot = ((l + 9 + 63) >> 6) << 6;
  const buf = new Uint8Array(tot); buf.set(bytes); buf[l] = 0x80;
  const bits = l * 8; const dv = new DataView(buf.buffer);
  dv.setUint32(tot - 4, bits >>> 0); dv.setUint32(tot - 8, Math.floor(bits / 0x100000000));
  let H = h.slice();
  for (let i = 0; i < tot; i += 64) {
    for (let j = 0; j < 16; j++) w[j] = dv.getUint32(i + j * 4);
    for (let j = 16; j < 64; j++) {
      const s0 = r(w[j - 15], 7) ^ r(w[j - 15], 18) ^ (w[j - 15] >>> 3);
      const s1 = r(w[j - 2], 17) ^ r(w[j - 2], 19) ^ (w[j - 2] >>> 10);
      w[j] = (w[j - 16] + s0 + w[j - 7] + s1) | 0;
    }
    let [a, b, c, d, e, f, g, hh] = H;
    for (let j = 0; j < 64; j++) {
      const t1 = (hh + (r(e, 6) ^ r(e, 11) ^ r(e, 25)) + ((e & f) ^ (~e & g)) + k[j] + w[j]) | 0;
      const t2 = ((r(a, 2) ^ r(a, 13) ^ r(a, 22)) + ((a & b) ^ (a & c) ^ (b & c))) | 0;
      hh = g; g = f; f = e; e = (d + t1) | 0; d = c; c = b; b = a; a = (t1 + t2) | 0;
    }
    H = [a, b, c, d, e, f, g, hh].map((v, x) => (v + H[x]) | 0);
  }
  return H.map(v => (v >>> 0).toString(16).padStart(8, '0')).join('');
}
function impronta(password, sale, iterazioni = 3000) {
  let x = sale + ':' + password;
  for (let i = 0; i < iterazioni; i++) x = sha256(sale + x);
  return x;
}

// ---------------------------------------------------------------- archivi
const IDB = {
  db: null,
  async apri() {
    if (this.db) return this.db;
    this.db = await new Promise((ok, ko) => {
      const rq = indexedDB.open('magazzino-prova', 1);
      rq.onupgradeneeded = () => { rq.result.createObjectStore('file'); rq.result.createObjectStore('sistema'); };
      rq.onsuccess = () => ok(rq.result); rq.onerror = () => ko(rq.error);
    });
    return this.db;
  },
  async op(store, modo, fn) {
    const db = await this.apri();
    return new Promise((ok, ko) => {
      const tx = db.transaction(store, modo); const rq = fn(tx.objectStore(store));
      tx.oncomplete = () => ok(rq && rq.result); tx.onerror = () => ko(tx.error);
    });
  },
  get(store, k) { return this.op(store, 'readonly', s => s.get(k)); },
  put(store, k, v) { return this.op(store, 'readwrite', s => s.put(v, k)); },
  clear(store) { return this.op(store, 'readwrite', s => s.clear()); },
};


const ArchivioCartella = {
  nome: 'Cartella',
  dir: null,
  async cartella(percorso, crea) {
    let d = this.dir;
    for (const parte of percorso) d = await d.getDirectoryHandle(parte, { create: crea });
    return d;
  },
  async file(percorso, crea = false) {
    const parti = percorso.split('/'); const nome = parti.pop();
    const d = await this.cartella(parti, crea);
    return d.getFileHandle(nome, { create: crea });
  },
  async leggiFile(percorso) {
    try { return await (await this.file(percorso)).getFile(); } catch (e) { return null; }
  },
  async scriviFile(percorso, dati) {
    const fh = await this.file(percorso, true);
    const w = await fh.createWritable(); await w.write(dati); await w.close();
  },
  async leggiJSON(nome) { const f = await this.leggiFile(nome); return f ? JSON.parse(await f.text()) : null; },
  scriviJSON(nome, obj) { return this.scriviFile(nome, new Blob([JSON.stringify(obj, null, 2)], { type: 'application/json' })); },
  // Impronta del file: data di modifica + dimensione (con SharePoint sarà l'eTag)
  async impronta(nome) { const f = await this.leggiFile(nome); return f ? f.lastModified + '-' + f.size : ''; },
  async impronte(nomi) { const r = {}; for (const n of nomi) r[n] = await this.impronta(n); return r; },
  // Lettura dei file dati con la loro impronta (presa dallo stesso file letto)
  async leggiDati(nomi) {
    const r = {};
    for (const n of nomi) { const f = await this.leggiFile(n); r[n] = f ? { obj: JSON.parse(await f.text()), impronta: f.lastModified + '-' + f.size } : { obj: null, impronta: '' }; }
    return r;
  },
  // Scrittura solo se il file non è cambiato (come If-Match di SharePoint); restituisce la nuova impronta
  async scriviJSONSe(nome, obj, seImpronta) {
    if (seImpronta && (await this.impronta(nome)) !== seImpronta) throw new ErroreConflitto();
    await this.scriviJSON(nome, obj);
    return this.impronta(nome);
  },
  // Sposta un file in un'altra cartella (crea la cartella se manca)
  async sposta(percorso, cartellaDest, nuovoNome) {
    const f = await this.leggiFile(percorso); if (!f) return false;
    await this.scriviFile(cartellaDest + '/' + nuovoNome, f);
    const parti = percorso.split('/'); const nome = parti.pop();
    await (await this.cartella(parti, false)).removeEntry(nome);
    return true;
  },
};

let archivio = null;

// ---------------------------------------------------------------- stato
const S = { articoli: [], movimenti: [], imp: null, operatore: null };

// R-86 · i tre file si leggono insieme; l'impronta di ognuno viene dalla stessa lettura.
// seAncoraPossibile (aggiornamento in sottofondo): se nel frattempo è cambiato qualcosa, i dati letti si scartano.
async function caricaTutto(seAncoraPossibile) {
  const d = await archivio.leggiDati(FILE_DATI);
  const inv = d['inventario.json'].obj, mov = d['movimenti.json'].obj, imp = d['impostazioni.json'].obj;
  if (!inv || !imp) throw new Error('Nella cartella scelta mancano inventario.json o impostazioni.json');
  if (seAncoraPossibile && !seAncoraPossibile()) return false;
  S.articoli = inv.articoli || [];
  S.movimenti = (mov && mov.movimenti) || [];
  S.imp = imp;
  for (const n of FILE_DATI) impronte[n] = d[n].impronta;
  await aggiornaFormatoDati(mov ? (mov.versione || 1) : FORMATO_DATI);
  listeDaRiordinare = ordinaListe(); // R-91: in memoria sempre in ordine; il file si riordina una volta all'avvio (dopoAvvio)
  return true;
}
let listeDaRiordinare = false;

// Aggiorna i file scritti da versioni precedenti dell'app al formato attuale.
async function aggiornaFormatoDati(versioneMovimenti) {
  if (versioneMovimenti >= FORMATO_DATI && S.imp.liste.clienti && S.imp.appAttiva !== undefined && S.imp.legendaPosizioni) return;
  if (versioneMovimenti < 2) {
    for (const m of S.movimenti) {
      if (m.causale === 'Scarico commessa' && m.registrato === undefined) { m.registrato = false; m.registratoIl = null; }
    }
  }
  // v3: i clienti scritti a mano negli scarichi diventano la lista Clienti (senza doppioni per maiuscole/spazi)
  if (!S.imp.liste.clienti) {
    const visti = new Map();
    for (const m of S.movimenti) if (m.cliente && !visti.has(norm(m.cliente))) visti.set(norm(m.cliente), m.cliente.trim());
    S.imp.liste.clienti = ordinaVoci([...visti.values()]);
    // allinea gli scarichi alla grafia della lista
    for (const m of S.movimenti) if (m.cliente) m.cliente = visti.get(norm(m.cliente));
  }
  if (S.imp.appAttiva === undefined) S.imp.appAttiva = true;
  // v4: legenda delle posizioni (modificabile in Impostazioni)
  if (!S.imp.legendaPosizioni) S.imp.legendaPosizioni = Object.assign({}, LEGENDA_ESEMPIO);
  S.imp.versione = FORMATO_DATI;
  await scrivi('impostazioni.json', S.imp);
  await scrivi('movimenti.json', { versione: FORMATO_DATI, movimenti: S.movimenti });
  console.info(`Formato dati aggiornato da v${versioneMovimenti} a v${FORMATO_DATI}`);
}

// ---------------------------------------------------------------- Accesso Microsoft e SharePoint (mk1.0)
const CONFIG = window.MAGAM || {};
const SVILUPPO = new URLSearchParams(location.search).has('sviluppo'); // cartella locale, solo per prove e test
const AMBITI = ['User.Read', 'Files.ReadWrite.All'];
const GRAPH = 'https://graph.microsoft.com/v1.0';
const pausa = ms => new Promise(ok => setTimeout(ok, ms));

const Accesso = {
  pca: null, account: null,
  async inizia() {
    // accesso di prova, solo per i test automatici (config.js simulato)
    if (CONFIG.finto) { this.account = localStorage.getItem('finto.accesso') ? { name: 'Utente di prova', username: 'prova@esempio.it' } : null; return this.account; }
    if (!window.msal) throw new Error('Libreria di accesso Microsoft non caricata');
    if (!CONFIG.clientId || CONFIG.clientId === 'DA-INSERIRE') throw new Error("Manca l'ID applicazione in config.js");
    this.pca = new msal.PublicClientApplication({
      auth: { clientId: CONFIG.clientId, authority: CONFIG.authority, redirectUri: new URL('accedi.html', location.href).href },
      cache: { cacheLocation: 'localStorage' },
    });
    await this.pca.initialize();
    const r = await this.pca.handleRedirectPromise();
    this.account = (r && r.account) || this.pca.getActiveAccount() || this.pca.getAllAccounts()[0] || null;
    if (this.account) this.pca.setActiveAccount(this.account);
    return this.account;
  },
  accedi() {
    if (CONFIG.finto) { localStorage.setItem('finto.accesso', '1'); location.reload(); return Promise.resolve(); }
    return this.pca.loginRedirect({ scopes: AMBITI, prompt: 'select_account' });
  },
  async token() {
    if (CONFIG.finto) return 'token-di-prova';
    try { return (await this.pca.acquireTokenSilent({ scopes: AMBITI, account: this.account })).accessToken; }
    catch (e) {
      if (navigator.onLine === false) throw new Error('Nessuna connessione');
      // accesso scaduto: si rifà l'accesso (di solito senza password) e si torna qui
      await this.pca.acquireTokenRedirect({ scopes: AMBITI, account: this.account });
      return new Promise(() => {});
    }
  },
  esci() {
    localStorage.removeItem('magam.cartella');
    if (CONFIG.finto) { localStorage.removeItem('finto.accesso'); location.hash = ''; location.reload(); return; }
    return this.pca.logoutRedirect({ account: this.account });
  },
};

// Chiamata a Microsoft Graph con nuovi tentativi per limiti di traffico e server occupato
async function graph(metodo, percorso, { corpo, tipo, risposta = 'json', intestazioni = {} } = {}) {
  for (let t = 0; ; t++) {
    const r = await fetch(percorso.startsWith('http') ? percorso : GRAPH + percorso, {
      method: metodo, body: corpo,
      headers: Object.assign({ Authorization: 'Bearer ' + await Accesso.token() }, tipo ? { 'Content-Type': tipo } : {}, intestazioni),
    });
    if ([429, 503, 504].includes(r.status) && t < 4) { await pausa((Number(r.headers.get('Retry-After')) || 2 ** t) * 1000); continue; }
    if (r.status === 404) return null;
    if (r.status === 412) throw new ErroreConflitto(); // R-86 · il file è cambiato nel frattempo (If-Match)
    if (r.status === 409) throw Object.assign(new Error('Conflitto su SharePoint (409)'), { stato: 409 });
    if (r.status === 401 || r.status === 403) throw new Error('Permessi insufficienti sulla cartella SharePoint (' + r.status + ')');
    if (!r.ok) throw new Error('SharePoint ha risposto con errore ' + r.status);
    return risposta === 'json' ? r.json() : r;
  }
}

const ArchivioSharePoint = {
  nome: 'SharePoint',
  cartella: null, // { driveId, itemId, nome }
  url(percorso) { return `/drives/${this.cartella.driveId}/items/${this.cartella.itemId}:/${percorso.split('/').map(encodeURIComponent).join('/')}:`; },
  // senza $select: così SharePoint restituisce anche l'indirizzo temporaneo di download
  info(percorso) { return graph('GET', this.url(percorso)); },
  async leggiFile(percorso) {
    const i = await this.info(percorso);
    if (!i) return null;
    const u = i['@microsoft.graph.downloadUrl'];
    const r = u ? await fetch(u) // indirizzo temporaneo già autorizzato
                : await graph('GET', this.url(percorso) + '/content', { risposta: 'grezza' });
    if (!r || !r.ok) throw new Error('Download non riuscito (' + (r ? r.status : 404) + ')');
    return r.blob();
  },
  async leggiJSON(nome) { const b = await this.leggiFile(nome); return b ? JSON.parse(await b.text()) : null; },
  async impronta(nome) { const i = await graph('GET', this.url(nome) + '?$select=eTag'); return i ? i.eTag : ''; },
  // R-86 · elenco dei file della cartella in una sola richiesta
  async elenco(conDownload) {
    const r = await graph('GET', `/drives/${this.cartella.driveId}/items/${this.cartella.itemId}/children?$top=999` + (conDownload ? '' : '&$select=name,eTag'));
    return new Map(((r && r.value) || []).map(i => [i.name, i]));
  },
  async impronte(nomi) { const e = await this.elenco(false); return Object.fromEntries(nomi.map(n => [n, e.has(n) ? e.get(n).eTag : ''])); },
  // Prima l'elenco (eTag), poi i contenuti in parallelo: se un file cambia nel frattempo, l'eTag
  // ricordato è quello vecchio e il cambiamento viene comunque notato (mai il contrario).
  async leggiDati(nomi) {
    const e = await this.elenco(true);
    const voci = await Promise.all(nomi.map(async n => {
      const i = e.get(n); if (!i) return [n, { obj: null, impronta: '' }];
      const u = i['@microsoft.graph.downloadUrl'];
      const r = u ? await fetch(u) : await graph('GET', this.url(n) + '/content', { risposta: 'grezza' });
      if (!r || !r.ok) throw new Error('Download non riuscito (' + (r ? r.status : 404) + ')');
      return [n, { obj: JSON.parse(await r.text()), impronta: i.eTag }];
    }));
    return Object.fromEntries(voci);
  },
  // Scrittura con If-Match: SharePoint la rifiuta se il file è cambiato. Restituisce il nuovo eTag.
  async scriviJSONSe(nome, obj, seImpronta) {
    const blob = new Blob([JSON.stringify(obj, null, 2)], { type: 'application/json' });
    const i = await graph('PUT', this.url(nome) + '/content', { corpo: blob, tipo: 'application/json', intestazioni: seImpronta ? { 'If-Match': seImpronta } : {} });
    return i && i.eTag ? i.eTag : this.impronta(nome);
  },
  // Cartella (anche annidata) dentro quella collegata: la crea se manca e ne restituisce l'id
  async assicuraCartella(percorso) {
    let padre = this.cartella.itemId, fatto = [];
    for (const parte of percorso.split('/')) {
      fatto.push(parte);
      let i = await this.info(fatto.join('/'));
      if (!i) {
        try { i = await graph('POST', `/drives/${this.cartella.driveId}/items/${padre}/children`, { corpo: JSON.stringify({ name: parte, folder: {}, '@microsoft.graph.conflictBehavior': 'fail' }), tipo: 'application/json' }); }
        catch (e) { if (e.stato !== 409) throw e; i = await this.info(fatto.join('/')); } // creata nel frattempo
      }
      padre = i.id;
    }
    return padre;
  },
  // Sposta un file (senza cancellarlo) in un'altra cartella
  async sposta(percorso, cartellaDest, nuovoNome) {
    const i = await this.info(percorso); if (!i) return false;
    const dest = await this.assicuraCartella(cartellaDest);
    await graph('PATCH', `/drives/${this.cartella.driveId}/items/${i.id}`, { corpo: JSON.stringify({ parentReference: { id: dest }, name: nuovoNome }), tipo: 'application/json' });
    return true;
  },
  scriviJSON(nome, obj) { return this.scriviFile(nome, new Blob([JSON.stringify(obj, null, 2)], { type: 'application/json' })); },
  async scriviFile(percorso, blob) {
    if (blob.size <= 4 * 1024 * 1024) return graph('PUT', this.url(percorso) + '/content', { corpo: blob, tipo: blob.type || 'application/octet-stream' });
    // file grandi: caricamento a pezzi (sessione di upload)
    const s = await graph('POST', this.url(percorso) + '/createUploadSession', { corpo: JSON.stringify({ item: { '@microsoft.graph.conflictBehavior': 'replace' } }), tipo: 'application/json' });
    const PEZZO = 320 * 1024 * 10;
    for (let da = 0; da < blob.size; da += PEZZO) {
      const a = Math.min(da + PEZZO, blob.size);
      for (let t = 0; ; t++) {
        const r = await fetch(s.uploadUrl, { method: 'PUT', body: blob.slice(da, a), headers: { 'Content-Range': `bytes ${da}-${a - 1}/${blob.size}` } });
        if (r.ok) break;
        if (t >= 3) throw new Error('Caricamento della foto non riuscito (' + r.status + ')');
        await pausa(1000 * 2 ** t);
      }
    }
  },
  // Dal link della cartella (barra degli indirizzi o "Copia collegamento") ai suoi identificativi
  async collega(link) {
    let u = String(link || '').trim();
    try {
      const x = new URL(u);
      if (x.searchParams.get('id') && /sharepoint\.com$/i.test(x.hostname)) u = x.origin + x.searchParams.get('id');
    } catch (e) { throw new Error('Il testo incollato non è un indirizzo valido'); }
    const cod = 'u!' + btoa(unescape(encodeURIComponent(u))).replace(/=+$/, '').replace(/\//g, '_').replace(/\+/g, '-');
    const it = await graph('GET', `/shares/${cod}/driveItem?$select=id,name,folder,parentReference`);
    if (!it) throw new Error('Cartella non trovata, oppure il tuo account non ha accesso');
    if (!it.folder) throw new Error('Il link non è di una cartella');
    this.cartella = { driveId: it.parentReference.driveId, itemId: it.id, nome: it.name };
    if (!await this.info('inventario.json')) { this.cartella = null; throw new Error(`Nella cartella "${it.name}" non c'è inventario.json`); }
    return this.cartella;
  },
};

// Logo dell'azienda: sta nella cartella dei dati, non nell'app pubblicata
async function caricaMarchio() {
  try {
    const b = await archivio.leggiFile('risorse/logo.svg');
    if (!b) return;
    const img = $('#logo-azienda');
    img.src = URL.createObjectURL(new Blob([await b.text()], { type: 'image/svg+xml' }));
    img.classList.remove('nascosto'); img.closest('.marchio').classList.remove('senza-logo');
  } catch (e) { console.error(e); }
}

// Salvataggi. Con l'app sospesa, chi non è admin non può scrivere nulla.
class ErroreManutenzione extends Error { constructor() { super('App in manutenzione'); this.manutenzione = true; } }
// Operazione interrotta: la finestra con la spiegazione è già stata mostrata
class ErroreGestito extends Error { constructor(m) { super(m); this.gestito = true; } }
// R-86 · scrittura rifiutata perché il file è stato cambiato da un altro dispositivo
class ErroreConflitto extends Error { constructor() { super('File modificato da un altro dispositivo'); this.conflitto = true; } }

// R-82 · Modifiche fatte da un altro dispositivo (o da un'altra finestra).
// Si ricorda l'impronta dei file letti; prima di ogni salvataggio si controlla che non siano cambiati.
const FILE_DATI = ['inventario.json', 'movimenti.json', 'impostazioni.json'];
const impronte = {};
// R-86 · un'unica richiesta per le impronte dei tre file
async function fileCambiati() {
  try { const ora = await archivio.impronte(FILE_DATI); return FILE_DATI.filter(n => ora[n] !== impronte[n]); }
  catch (e) { return []; } // rete: al salvataggio protegge comunque il controllo di SharePoint (If-Match)
}
async function verificaConflitti() {
  const c = await fileCambiati();
  if (c.length) await conflitto(c);
}
// Dati cambiati altrove: se l'app è stata sospesa mostra la manutenzione, altrimenti ricarica e avvisa.
async function conflitto(cambiati = FILE_DATI) {
  if (!isAdmin() && cambiati.includes('impostazioni.json')) {
    let imp = null; try { imp = await archivio.leggiJSON('impostazioni.json'); } catch (e) { /* si prosegue */ }
    if (imp && imp.appAttiva === false) { S.imp = imp; mostraManutenzione(); throw new ErroreManutenzione(); }
  }
  await caricaTutto();
  await modale(`<h1>Dati modificati da un altro dispositivo</h1>
    <p>Nel frattempo i dati sono stati modificati da un altro dispositivo o da un'altra finestra dell'app.</p>
    <p>Ho caricato i dati aggiornati. <b>La tua ultima operazione non è stata salvata</b>: controlla e ripetila.</p>
    <div class="azioni"><button class="primario" data-esito="ok">Ho capito</button></div>`);
  mostra();
  throw new ErroreGestito('Conflitto con un altro dispositivo');
}
// R-86 · Controllo in sottofondo (al cambio di schermata e quando si torna sull'app): la schermata
// compare subito; se i dati sono cambiati altrove si ricaricano, ma solo nelle schermate di consultazione,
// senza finestre aperte, campi in modifica o salvataggi in corso. Nelle altre si lascia il controllo al salvataggio.
const ROTTE_LETTURA = ['', 'home', 'ricerca', 'tabella', 'registro', 'riordino', 'scarichi', 'articolo', 'statistiche', 'carrello'];
const rottaCorrente = () => location.hash.slice(2).split('/')[0];
let salvataggiInCorso = 0, controlloInCorso = false;
function puoAggiornare() {
  const f = document.activeElement;
  return salvataggiInCorso === 0 && !inManutenzione && ROTTE_LETTURA.includes(rottaCorrente()) && !ciSonoSospese() &&
    $('#modale').classList.contains('nascosto') && !$('#finestra') && !$('#ritaglio') && !$('#galleria') &&
    !(f && $('#contenuto').contains(f) && /^(INPUT|SELECT|TEXTAREA)$/.test(f.tagName));
}
async function controllaInSottofondo() {
  if (controlloInCorso || !archivio || !S.imp || inManutenzione) return;
  controlloInCorso = true;
  try {
    const prima = Object.assign({}, impronte);
    const c = await fileCambiati();
    if (!c.length) return;
    if (c.includes('impostazioni.json') && !isAdmin()) {
      const imp = await archivio.leggiJSON('impostazioni.json');
      if (imp && imp.appAttiva === false) { if (!salvataggiInCorso) { S.imp.appAttiva = false; mostraManutenzione(); } return; }
    }
    if (!puoAggiornare()) return;
    if (!await caricaTutto(() => puoAggiornare() && FILE_DATI.every(n => impronte[n] === prima[n]))) return;
    avviso('Dati aggiornati: sono stati modificati da un altro dispositivo');
    await disegnaRotta(true);
  } catch (e) { console.error(e); }
  finally { controlloInCorso = false; }
}
document.addEventListener('visibilitychange', () => { if (document.visibilityState === 'visible') controllaInSottofondo(); });

// R-77 · Salvataggio con rete instabile: se non riesce si può riprovare; annullando si ricaricano i dati.
async function conRiprova(fn, cosa) {
  for (;;) {
    try { return await fn(); }
    catch (e) {
      if (e.manutenzione || e.gestito) throw e;
      if (e.conflitto) await conflitto(); // R-86 · SharePoint ha rifiutato la scrittura: il file era cambiato
      console.error(e);
      const r = await modale(`<h1>Salvataggio non riuscito</h1>
        <p>Non sono riuscito a salvare <b>${esc(cosa)}</b>. Controlla la connessione e riprova.</p>
        <p class="nota">Dettaglio: ${esc(e.message || e)}</p>
        <div class="azioni"><button class="primario" data-esito="riprova">Riprova</button><button data-esito="annulla">Annulla l'operazione</button></div>`);
      if (r === 'riprova') continue;
      try { await caricaTutto(); } catch (e2) { console.error(e2); }
      avviso("Operazione non completata: controlla il Registro movimenti", true);
      mostra();
      throw new ErroreGestito('Salvataggio annullato');
    }
  }
}
// R-86 · Salvataggio di un file dati: un controllo (una richiesta) e poi la scrittura con If-Match,
// così SharePoint rifiuta la scrittura se il file è cambiato anche nell'ultimo istante.
async function scrivi(nome, obj) {
  salvataggiInCorso++;
  try {
    if (!FILE_DATI.includes(nome)) return await conRiprova(() => archivio.scriviJSON(nome, obj), nome);
    await verificaConflitti();
    const testo = JSON.stringify(obj, null, 2);
    impronte[nome] = await conRiprova(async () => {
      try { return await archivio.scriviJSONSe(nome, obj, impronte[nome]); }
      catch (e) {
        if (!e.conflitto) throw e;
        // dopo un "Riprova": il primo tentativo poteva essere riuscito senza che arrivasse la risposta
        const f = await archivio.leggiFile(nome);
        if (f && (await f.text()) === testo) return archivio.impronta(nome);
        throw e;
      }
    }, nome);
  } finally { salvataggiInCorso--; }
}
async function scriviFileSicuro(percorso, blob) {
  salvataggiInCorso++;
  try { return await conRiprova(() => archivio.scriviFile(percorso, blob), percorso); } finally { salvataggiInCorso--; }
}
// Con l'app sospesa chi non è admin non scrive: lo stato aggiornato arriva dal controllo in scrivi()
async function controllaScrittura() {
  if (!isAdmin() && appSospesa()) { mostraManutenzione(); throw new ErroreManutenzione(); }
}
const salvaInventario = async () => { await controllaScrittura(); await scrivi('inventario.json', { versione: 1, articoli: S.articoli }); };
const salvaMovimenti = async () => { await controllaScrittura(); await scrivi('movimenti.json', { versione: FORMATO_DATI, movimenti: S.movimenti }); };
const salvaImpostazioni = () => { ordinaListe(); return scrivi('impostazioni.json', S.imp); }; // R-91: si salva sempre in ordine
async function salvaCancellato(m) {
  const f = (await archivio.leggiJSON('cancellati.json')) || { versione: 1, cancellati: [] };
  f.cancellati.push({ cancellatoIl: adessoISO(), cancellatoDa: S.operatore || '', movimento: m });
  await scrivi('cancellati.json', f);
}

function nuovoMovimento(art, dati) {
  const m = Object.assign({
    id: 'm' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6),
    data: adessoISO(), codice: art.codice, descrizione: descr(art),
    causale: '', quantita: 0, giacenzaDopo: art.quantita, cliente: '', lavoro: '', note: '',
    operatore: S.operatore || '',
  }, dati);
  S.movimenti.push(m);
  return m;
}

const descr = a => `${a.marca} ${a.modello} – ${a.descrizione}`;
const trova = codice => S.articoli.find(a => a.codice === codice);
const inAllarme = a => a.allarme && a.soglia !== null && a.soglia !== undefined && Number(a.quantita) <= Number(a.soglia);
// Articoli in inventario (esclusi gli archiviati)
const attivi = () => S.articoli.filter(a => !a.archiviato);
const daRiordinare = () => attivi().filter(inAllarme);
// Movimenti che vedono solo gli admin
const MOVIMENTI_RISERVATI = ['Modifica dati', 'Archiviazione', 'Ripristino'];
const FOTO_ASSENTE = 'data:image/svg+xml;utf8,' + encodeURIComponent('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 300 200"><rect width="300" height="200" fill="#e4e8ee"/><g fill="none" stroke="#9aa3b0" stroke-width="8" stroke-linejoin="round"><rect x="105" y="72" width="90" height="62" rx="8"/><path d="M128 72l8-13h28l8 13"/><circle cx="150" cy="103" r="17"/></g></svg>');
// Data dd/mm/aaaa da una data ISO
const fmtGiorno = iso => { if (!iso) return ''; const m = String(iso).match(/^(\d{4})-(\d{2})-(\d{2})/); return m ? `${m[3]}/${m[2]}/${m[1]}` : String(iso); };
// Colore della riga: rosso se esaurito, arancione se alla soglia o sotto (solo con allarme attivo)
const statoScorta = a => Number(a.quantita) <= 0 ? 'scorta-zero' : inAllarme(a) ? 'scorta-sotto' : '';
const scarichiDaRegistrare = () => S.movimenti.filter(m => m.causale === 'Scarico commessa' && !m.registrato);

// ---------------------------------------------------------------- admin e operatore
const ADMIN_ORE = 8;
function isAdmin() { return Number(localStorage.getItem('magazzino.adminFino') || 0) > Date.now(); }
function esciAdmin() { localStorage.removeItem('magazzino.adminFino'); }

async function entraAdmin() {
  if (!S.imp.admin) {
    const r = await modale(`<h1>Imposta la password admin</h1>
      <p class="nota">È la prima volta: scegli la password che sbloccherà prezzi e modifiche. Viene salvata solo come impronta cifrata.</p>
      <label>Nuova password</label><input type="password" id="pw1" autocomplete="new-password">
      <label>Ripeti la password</label><input type="password" id="pw2" autocomplete="new-password">
      <div class="azioni"><button class="primario" data-esito="ok">Salva</button><button data-esito="no">Annulla</button></div>`);
    const p1 = $('#pw1').value, p2 = $('#pw2').value;
    if (r !== 'ok') return false;
    if (p1.length < 4) { avviso('La password deve avere almeno 4 caratteri', true); return false; }
    if (p1 !== p2) { avviso('Le due password non coincidono', true); return false; }
    await impostaPassword(p1);
  } else {
    const r = await modale(`<h1>Modalità admin</h1><label>Password</label><input type="password" id="pw1" autocomplete="current-password">
      <div class="azioni"><button class="primario" data-esito="ok">Entra</button><button data-esito="no">Annulla</button></div>`);
    if (r !== 'ok') return false;
    const pw = $('#pw1').value;
    if (impronta(pw, S.imp.admin.sale, S.imp.admin.iterazioni) !== S.imp.admin.impronta) { avviso('Password errata', true); return false; }
  }
  localStorage.setItem('magazzino.adminFino', String(Date.now() + ADMIN_ORE * 3600 * 1000));
  avviso('Modalità admin attiva per ' + ADMIN_ORE + ' ore');
  return true;
}
async function impostaPassword(pw) {
  const sale = Array.from(crypto.getRandomValues(new Uint8Array(16)), b => b.toString(16).padStart(2, '0')).join('');
  S.imp.admin = { sale, iterazioni: 3000, impronta: impronta(pw, sale, 3000) };
  await salvaImpostazioni();
}

async function scegliOperatore(obbligatorio = true) {
  const ops = S.imp.liste.operatori || [];
  const r = await modale(`<h1>Chi sta usando l'app?</h1>
    <label>Operatore</label><select id="sel-op">${ops.map(o => `<option ${o === S.operatore ? 'selected' : ''}>${esc(o)}</option>`).join('')}</select>
    <div class="azioni"><button class="primario" data-esito="ok">Continua</button>${obbligatorio ? '' : '<button data-esito="no">Annulla</button>'}</div>`);
  if (r === 'ok') { S.operatore = $('#sel-op').value; sessionStorage.setItem('magazzino.operatore', S.operatore); }
  if (archivio && carrello.op && carrello.op !== S.operatore) { await salvaCarrelloInCorso; carrello.caricato = false; carrello.voci = new Map(); await caricaCarrello(); } // R-101: ogni operatore il suo carrello
  aggiornaBarra();
}

// ---------------------------------------------------------------- foto
const cacheFoto = new Map(); // percorso → Promise dell'URL (una sola lettura per foto)
function urlFoto(nome, mini = true) {
  if (!nome) return Promise.resolve('');
  const percorso = (mini ? 'foto/miniature/' : 'foto/') + nome;
  if (!cacheFoto.has(percorso)) {
    cacheFoto.set(percorso, conLimite(async () => {
      const blob = await archivio.leggiFile(percorso);
      return blob ? URL.createObjectURL(blob) : '';
    }).catch(() => { cacheFoto.delete(percorso); return ''; }));
  }
  return cacheFoto.get(percorso);
}
function dimenticaFoto(nome) {
  for (const p of ['foto/' + nome, 'foto/miniature/' + nome]) {
    const u = cacheFoto.get(p); if (u) u.then(x => x && URL.revokeObjectURL(x));
    cacheFoto.delete(p);
  }
}
// R-76 · al massimo 6 letture di foto insieme
const LETTURE_MAX = 6; let lettureInCorso = 0; const codaLetture = [];
function conLimite(fn) {
  return new Promise((ok, ko) => {
    const via = () => { lettureInCorso++; fn().then(ok, ko).finally(() => { lettureInCorso--; const n = codaLetture.shift(); if (n) n(); }); };
    lettureInCorso < LETTURE_MAX ? via() : codaLetture.push(via);
  });
}
async function mostraFoto(img) {
  img.dataset.caricata = '1';
  const u = img.dataset.foto ? await urlFoto(img.dataset.foto, img.dataset.grande !== '1') : '';
  img.src = u || FOTO_ASSENTE;
  img.classList.toggle('senza-foto', !u);
}
// R-76 · le foto si leggono solo quando stanno per comparire sullo schermo
const osservatoreFoto = 'IntersectionObserver' in window
  ? new IntersectionObserver(voci => { for (const v of voci) if (v.isIntersecting) { osservatoreFoto.unobserve(v.target); mostraFoto(v.target); } }, { rootMargin: '400px 0px' })
  : null;
async function caricaImmagini(radice = document) {
  if (radice === document && osservatoreFoto) osservatoreFoto.disconnect();
  const attese = [];
  for (const img of $$('img[data-foto]', radice)) {
    if (img.dataset.caricata) continue;
    if (!img.dataset.foto || !osservatoreFoto) attese.push(mostraFoto(img));
    else osservatoreFoto.observe(img);
  }
  await Promise.all(attese);
}
// ---------------------------------------------------------------- Ritaglio foto in formato 3:2
// Apre l'editor: la cornice 3:2 è fissa; la foto si sposta (trascinando), si ingrandisce
// (rotellina, due dita o cursore) e si ruota (pulsanti 90° e cursore di raddrizzamento).
// Restituisce un Blob JPEG della sola parte inquadrata, oppure null se si annulla.
function caricaImmagine(file) {
  return new Promise((ok, ko) => {
    const img = new Image(), u = URL.createObjectURL(file);
    img.onload = () => ok(img); img.onerror = () => { URL.revokeObjectURL(u); ko(new Error('Immagine non leggibile')); };
    img.src = u;
  });
}
async function ritagliaFoto(file, { titolo = '', multiplo = false } = {}) {
  let img;
  try { img = await caricaImmagine(file); } catch (e) { avviso(e.message, true); return null; }
  const iw = img.naturalWidth, ih = img.naturalHeight;
  return new Promise(risolvi => {
    const el = document.createElement('div');
    el.id = 'ritaglio';
    el.innerHTML = `<div class="ritaglio-testa"><b>Inquadra la foto${titolo ? ' · ' + esc(titolo) : ''}</b><span class="nota">Formato 3:2. Trascina per spostare, rotellina o due dita per ingrandire.</span></div>
      <div class="ritaglio-area"><canvas></canvas></div>
      <div class="ritaglio-comandi">
        <label>Zoom <input type="range" id="rt-zoom" min="1" max="4" step="0.01" value="1"></label>
        <label>Raddrizza <input type="range" id="rt-angolo" min="-20" max="20" step="0.5" value="0"></label>
        <div class="azioni"><button id="rt-sx" title="Ruota a sinistra">↺ 90°</button><button id="rt-dx" title="Ruota a destra">↻ 90°</button>
          ${multiplo ? '<button id="rt-stop">Interrompi</button><button id="rt-annulla">Salta questa foto</button>' : '<button id="rt-annulla">Annulla</button>'}<button class="primario" id="rt-ok">Usa questa foto</button></div>
      </div>`;
    document.body.appendChild(el);
    const cv = el.querySelector('canvas'), ctx = cv.getContext('2d'), area = el.querySelector('.ritaglio-area');
    let W = 0, H = 0, quarti = 0, fine = 0, zoom = 1, cx = iw / 2, cy = ih / 2;
    const angolo = () => (quarti * 90 + fine) * Math.PI / 180;
    // scala minima perché la cornice sia sempre coperta dalla foto
    const scalaMin = () => { const a = angolo(), c = Math.abs(Math.cos(a)), sn = Math.abs(Math.sin(a)); return Math.max((c * W + sn * H) / iw, (sn * W + c * H) / ih); };
    const scala = () => scalaMin() * zoom;
    const limita = () => {
      const a = angolo(), c = Math.abs(Math.cos(a)), sn = Math.abs(Math.sin(a)), k = scala();
      const ex = (c * W / 2 + sn * H / 2) / k, ey = (sn * W / 2 + c * H / 2) / k;
      cx = Math.min(Math.max(cx, ex), iw - ex); cy = Math.min(Math.max(cy, ey), ih - ey);
    };
    const disegna = (c2 = ctx, w = W, h = H, k = scala() * (w / W)) => {
      c2.setTransform(1, 0, 0, 1, 0, 0); c2.fillStyle = '#000'; c2.fillRect(0, 0, w, h);
      c2.translate(w / 2, h / 2); c2.rotate(angolo()); c2.scale(k, k); c2.translate(-cx, -cy);
      c2.imageSmoothingQuality = 'high'; c2.drawImage(img, 0, 0);
    };
    const dimensiona = () => {
      const maxW = Math.min(area.clientWidth, 900), maxH = Math.max(area.clientHeight, 200);
      W = Math.floor(Math.min(maxW, maxH * 1.5)); H = Math.round(W / 1.5);
      const dpr = window.devicePixelRatio || 1;
      cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr); cv.style.width = W + 'px'; cv.style.height = H + 'px';
      ctx.setTransform(1, 0, 0, 1, 0, 0);
      limita(); disegnaSchermo();
    };
    const disegnaSchermo = () => disegna(ctx, cv.width, cv.height, scala() * (cv.width / W));
    const sposta = (dx, dy) => { const a = angolo(), k = scala(); cx -= (dx * Math.cos(a) + dy * Math.sin(a)) / k; cy -= (-dx * Math.sin(a) + dy * Math.cos(a)) / k; limita(); disegnaSchermo(); };
    const impostaZoom = z => { zoom = Math.min(4, Math.max(1, z)); el.querySelector('#rt-zoom').value = zoom; limita(); disegnaSchermo(); };
    // trascinamento e pizzico
    const punti = new Map(); let distanza0 = 0, zoom0 = 1;
    cv.addEventListener('pointerdown', e => { cv.setPointerCapture(e.pointerId); punti.set(e.pointerId, { x: e.clientX, y: e.clientY });
      if (punti.size === 2) { const [p, q] = [...punti.values()]; distanza0 = Math.hypot(p.x - q.x, p.y - q.y); zoom0 = zoom; } });
    cv.addEventListener('pointermove', e => {
      const prec = punti.get(e.pointerId); if (!prec) return;
      const ora = { x: e.clientX, y: e.clientY };
      if (punti.size === 1) sposta(ora.x - prec.x, ora.y - prec.y);
      punti.set(e.pointerId, ora);
      if (punti.size === 2) { const [p, q] = [...punti.values()]; const d = Math.hypot(p.x - q.x, p.y - q.y); if (distanza0) impostaZoom(zoom0 * d / distanza0); }
    });
    const fineTocco = e => { punti.delete(e.pointerId); distanza0 = 0; };
    cv.addEventListener('pointerup', fineTocco); cv.addEventListener('pointercancel', fineTocco);
    cv.addEventListener('wheel', e => { e.preventDefault(); impostaZoom(zoom * (e.deltaY < 0 ? 1.08 : 1 / 1.08)); }, { passive: false });
    el.querySelector('#rt-zoom').oninput = e => impostaZoom(Number(e.target.value));
    el.querySelector('#rt-angolo').oninput = e => { fine = Number(e.target.value); limita(); disegnaSchermo(); };
    el.querySelector('#rt-sx').onclick = () => { quarti = (quarti + 3) % 4; limita(); disegnaSchermo(); };
    el.querySelector('#rt-dx').onclick = () => { quarti = (quarti + 1) % 4; limita(); disegnaSchermo(); };
    let chiuso = false;
    const chiudi = r => { if (chiuso) return; chiuso = true; window.removeEventListener('resize', dimensiona); el.remove(); URL.revokeObjectURL(img.src); risolvi(r); };
    el.querySelector('#rt-annulla').onclick = () => chiudi(null);
    if (multiplo) el.querySelector('#rt-stop').onclick = () => chiudi('stop');
    el.querySelector('#rt-ok').onclick = () => {
      if (chiuso) return;
      el.querySelectorAll('.azioni button').forEach(b => b.disabled = true); // niente doppi tocchi mentre prepara la foto
      // risoluzione: i pixel originali che cadono nella cornice (massimo 4000 di larghezza)
      const ow = Math.max(300, Math.min(4000, Math.round(W / scala()))), oh = Math.round(ow / 1.5);
      const out = document.createElement('canvas'); out.width = ow; out.height = oh;
      disegna(out.getContext('2d'), ow, oh, scala() * (ow / W));
      out.toBlob(b => chiudi(b), 'image/jpeg', 0.9);
    };
    window.addEventListener('resize', dimensiona);
    requestAnimationFrame(dimensiona);
  });
}

// Foto a tutto schermo (clic o Esc per chiudere)
async function ingrandisciFoto(nome) {
  const u = await urlFoto(nome, false);
  if (!u) return avviso('Foto non disponibile', true);
  const v = document.createElement('div');
  v.id = 'lightbox';
  v.innerHTML = `<img src="${u}" alt="Foto ${esc(nome)}"><button aria-label="Chiudi">×</button>`;
  const chiudi = () => { v.remove(); document.removeEventListener('keydown', esc_); };
  const esc_ = e => { if (e.key === 'Escape') chiudi(); };
  v.onclick = chiudi; document.addEventListener('keydown', esc_);
  document.body.appendChild(v);
}
// R-88 · Galleria a tutto schermo: copertina e altre foto. L'admin può cambiare la copertina ed eliminare foto.
function apriGalleria(codice, inizio = 0) {
  const a = trova(codice); if (!a) return;
  let i = inizio, cambiato = false;
  const g = document.createElement('div');
  g.id = 'galleria';
  document.body.appendChild(g);
  const chiudi = () => { g.remove(); document.removeEventListener('keydown', tasti); if (cambiato) disegnaRotta(true); };
  const vai_ = d => { const n = fotoDi(a).length; if (n > 1) { i = (i + d + n) % n; disegna(); } };
  const tasti = e => { if ($('#modale').classList.contains('nascosto')) { if (e.key === 'Escape') chiudi(); if (e.key === 'ArrowRight') vai_(1); if (e.key === 'ArrowLeft') vai_(-1); } };
  document.addEventListener('keydown', tasti);
  const disegna = () => {
    const foto = fotoDi(a), admin = isAdmin();
    if (!foto.length) return chiudi();
    i = Math.min(i, foto.length - 1);
    const nome = foto[i];
    g.innerHTML = `<div class="galleria-testa"><b>${esc(a.codice)} · ${esc(a.modello)}</b><button class="chiudi" id="g-chiudi" aria-label="Chiudi">×</button></div>
      <div class="galleria-area">${foto.length > 1 ? '<button class="freccia sx" id="g-prec" aria-label="Foto precedente">‹</button>' : ''}
        <img class="galleria-foto" id="g-foto" alt="Foto ${i + 1}">${foto.length > 1 ? '<button class="freccia dx" id="g-succ" aria-label="Foto successiva">›</button>' : ''}</div>
      <div class="galleria-conta">${i + 1} / ${foto.length}${i === 0 ? ' · copertina' : ''}</div>
      ${foto.length > 1 ? `<div class="galleria-striscia">${foto.map((f, j) => `<img data-foto="${esc(f)}" data-j="${j}" class="${j === i ? 'attiva' : ''}" alt="">`).join('')}</div>` : ''}
      ${admin ? `<div class="galleria-azioni"><button id="g-copertina" ${i === 0 ? 'disabled' : ''}>Rendi copertina</button><button id="g-elimina" ${i === 0 ? 'disabled title="La copertina si cambia con Modifica o con Rendi copertina"' : ''}>Elimina foto</button></div>` : ''}`;
    caricaImmagini(g);
    const img = $('#g-foto', g);
    urlFoto(nome, true).then(u => { if (img.isConnected && !img.dataset.grande) img.src = u || FOTO_ASSENTE; }); // prima la miniatura, subito
    urlFoto(nome, false).then(u => { if (img.isConnected && u) { img.dataset.grande = '1'; img.src = u; } });
    $('#g-chiudi', g).onclick = chiudi;
    if ($('#g-prec', g)) $('#g-prec', g).onclick = () => vai_(-1);
    if ($('#g-succ', g)) $('#g-succ', g).onclick = () => vai_(1);
    const striscia = $('.galleria-striscia', g);
    if (striscia) striscia.onclick = e => { const t = e.target.closest('[data-j]'); if (t) { i = Number(t.dataset.j); disegna(); } };
    // scorrimento con il dito
    const area = $('.galleria-area', g); let x0 = null;
    area.onpointerdown = e => { x0 = e.clientX; };
    area.onpointerup = e => { if (x0 !== null && Math.abs(e.clientX - x0) > 50) vai_(e.clientX < x0 ? 1 : -1); x0 = null; };
    if ($('#g-copertina', g)) $('#g-copertina', g).onclick = () => azione(async () => {
      const vecchia = a.foto;
      a.fotoAltre = a.fotoAltre.map(n => n === nome ? vecchia : n).filter(Boolean);
      a.foto = nome; a.modificato = oggiISO();
      nuovoMovimento(a, { causale: 'Modifica dati', campo: 'foto', prima: '', dopo: 'copertina cambiata', nonAnnullabile: true });
      await salvaInventario(); await salvaMovimenti();
      i = 0; avviso('Copertina cambiata');
    });
    if ($('#g-elimina', g)) $('#g-elimina', g).onclick = () => azione(async () => {
      if (!await conferma(`<h1>Eliminare questa foto?</h1><img class="foto-anteprima" src="${img.src}" alt=""><p class="nota">La foto viene tolta dall'articolo. Il file non viene cancellato: viene spostato nella cartella foto/eliminate.</p>`, 'Elimina')) return;
      a.fotoAltre = a.fotoAltre.filter(n => n !== nome); a.modificato = oggiISO();
      if (!a.fotoAltre.length) delete a.fotoAltre;
      nuovoMovimento(a, { causale: 'Modifica dati', campo: 'foto', prima: '', dopo: 'tolta 1 altra foto', nonAnnullabile: true });
      await salvaInventario(); await salvaMovimenti();
      await spostaInEliminate([nome]);
      avviso('Foto eliminata');
    });
  };
  const azione = async fn => {
    $$('.galleria-azioni button', g).forEach(b => b.disabled = true);
    try { await fn(); cambiato = true; disegna(); }
    catch (e) { g.remove(); document.removeEventListener('keydown', tasti); if (!e.gestito && !e.manutenzione) { console.error(e); avviso('Errore: ' + e.message, true); } }
  };
  disegna();
}
function creaMiniatura(file, lato = 400) {
  return new Promise((ok, ko) => {
    const img = new Image(); const u = URL.createObjectURL(file);
    img.onload = () => {
      const s = Math.min(1, lato / Math.max(img.naturalWidth, img.naturalHeight));
      const c = document.createElement('canvas');
      c.width = Math.round(img.naturalWidth * s); c.height = Math.round(img.naturalHeight * s);
      c.getContext('2d').drawImage(img, 0, 0, c.width, c.height);
      URL.revokeObjectURL(u);
      c.toBlob(b => b ? ok(b) : ko(new Error('Miniatura non creata')), 'image/jpeg', 0.82);
    };
    img.onerror = () => { URL.revokeObjectURL(u); ko(new Error('Immagine non leggibile')); };
    img.src = u;
  });
}
// Copia una foto (originale e miniatura) con un nuovo nome
async function copiaFoto(nomeSorgente, nome) {
  if (!/\.jpg$/.test(nome)) nome += '.jpg'; // dal codice: copertina 0001.jpg
  const orig = await archivio.leggiFile('foto/' + nomeSorgente), mini = await archivio.leggiFile('foto/miniature/' + nomeSorgente);
  if (orig) await scriviFileSicuro('foto/' + nome, orig);
  if (mini) await scriviFileSicuro('foto/miniature/' + nome, mini);
  dimenticaFoto(nome);
  return orig ? nome : '';
}
async function salvaFoto(nome, file) {
  if (!/\.jpg$/.test(nome)) nome += '.jpg';
  const mini = await creaMiniatura(file);
  await scriviFileSicuro('foto/' + nome, file);
  await scriviFileSicuro('foto/miniature/' + nome, mini);
  dimenticaFoto(nome);
  return nome;
}
// R-88 · Altre foto dell'articolo: 0001_1.jpg, 0001_2.jpg… I numeri non si riusano mai (fotoNumero).
const fotoDi = a => [a.foto, ...(a.fotoAltre || [])].filter(Boolean);
function nomeAltraFoto(a) {
  const usati = fotoDi(a).map(n => (n.match(/_(\d+)\.jpg$/) || [])[1]).filter(Boolean).map(Number);
  a.fotoNumero = Math.max(a.fotoNumero || 0, ...usati) + 1;
  return `${a.codice}_${a.fotoNumero}.jpg`;
}
// Le foto tolte non si cancellano: si spostano in foto/eliminate (con data e ora nel nome)
async function spostaInEliminate(nomi) {
  for (const nome of nomi) {
    if (S.articoli.some(x => fotoDi(x).includes(nome))) continue; // usata da un altro articolo
    const nuovo = nome.replace(/\.jpg$/, '') + '_' + adessoISO().replace(/[-:]/g, '').replace('T', '-') + '.jpg';
    salvataggiInCorso++;
    try {
      await archivio.sposta('foto/' + nome, 'foto/eliminate', nuovo);
      await archivio.sposta('foto/miniature/' + nome, 'foto/eliminate/miniature', nuovo);
    } catch (e) { console.error(e); avviso(`Foto tolta, ma non sono riuscito a spostare il file ${nome} in foto/eliminate`, true); }
    finally { salvataggiInCorso--; }
    dimenticaFoto(nome);
  }
}
// Carica una serie di foto una dopo l'altra, con l'avanzamento
async function caricaAltreFoto(a, blobs, copie = []) {
  const tot = blobs.length + copie.length; let k = 0; const nomi = [];
  for (const src of copie) { avviso(`Copia foto ${++k} di ${tot}…`); const n = await copiaFoto(src, nomeAltraFoto(a)); if (n) nomi.push(n); }
  for (const b of blobs) { avviso(`Caricamento foto ${++k} di ${tot}…`); nomi.push(await salvaFoto(nomeAltraFoto(a), b)); }
  return nomi;
}

// ---------------------------------------------------------------- campi
const CAMPI = [
  { k: 'quantita', l: 'Q.tà', t: 'numero', obbl: true },
  { k: 'um', l: 'UM', t: 'lista', obbl: true },
  { k: 'marca', l: 'Marca', t: 'testo', obbl: true },
  { k: 'modello', l: 'Modello', t: 'testo', obbl: true },
  { k: 'descrizione', l: 'Descrizione', t: 'testo', obbl: true },
  { k: 'dimensioni', l: 'Dimensioni', t: 'testo' },
  { k: 'stato', l: 'Stato', t: 'lista', obbl: true },
  { k: 'varie', l: 'Varie', t: 'testo' },
  { k: 'dataProduzione', l: 'Data produzione', t: 'dataprod' },
  { k: 'provenienza', l: 'Provenienza', t: 'testo' },
  { k: 'posizione', l: 'Posizione', t: 'lista', obbl: true },
  { k: 'costo', l: 'Costo acquisto (€)', t: 'euro', admin: true },
  { k: 'valore', l: 'Valore (€)', t: 'euro', admin: true },
  { k: 'categoria', l: 'Categoria', t: 'lista', obbl: true },
  { k: 'vendibile', l: 'Vend', t: 'sino', obbl: true, admin: true }, // mk1.3 (R-92): subito prima di Pubblicato
  { k: 'pubblicato', l: 'Pubblicato', t: 'lista', obbl: true, admin: true },
  { k: 'allarme', l: 'Allarme scorta', t: 'sino', admin: true },
  { k: 'soglia', l: 'Soglia minima', t: 'numero', admin: true },
];
// mk1.3 (R-91): menu a tendina sempre in ordine alfabetico, con i numeri in ordine naturale (UT 1.2 prima di UT 1.10),
// senza distinguere maiuscole e minuscole
const confrontoNaturale = (a, b) => String(a).localeCompare(String(b), 'it', { numeric: true, sensitivity: 'base' }) || String(a).localeCompare(String(b), 'it', { numeric: true });
const ordinaVoci = voci => voci.slice().sort(confrontoNaturale);
// Riordina tutte le liste in memoria; restituisce true se almeno una era in un ordine diverso
function ordinaListe() {
  let cambiato = false;
  for (const k of Object.keys((S.imp && S.imp.liste) || {})) {
    const l = S.imp.liste[k]; if (!Array.isArray(l)) continue;
    const o = ordinaVoci(l);
    if (o.some((v, i) => v !== l[i])) { S.imp.liste[k] = o; cambiato = true; }
  }
  return cambiato;
}
const NOMI_LISTE = { um: 'UM', stato: 'Stato', posizione: 'Posizione', categoria: 'Categoria', pubblicato: 'Pubblicato', clienti: 'Clienti', operatori: 'Operatori' };
// mk1.4 (R-97): ordine dei riquadri in "Modifica menu a tendina"
const ORDINE_LISTE = ['clienti', 'posizione', 'categoria', 'um', 'stato', 'operatori', 'pubblicato'];
// mk1.4 (R-98): clienti visibili solo all'admin (in impostazioni.json, clientiNascosti)
const clienteNascosto = c => !!c && (S.imp.clientiNascosti || []).some(x => norm(x) === norm(c));
// mk1.4 (R-96): operatore tecnico dell'importazione iniziale, visibile solo all'admin
const OPERATORE_TECNICO = 'importazione';
const operatoreTecnico = o => norm(o) === OPERATORE_TECNICO;
// Movimenti che un operatore (non admin) può vedere: niente movimenti riservati, dell'importazione o di clienti nascosti
// Clienti tra cui scegliere nello scarico (R-98: i nascosti solo per l'admin)
const clientiScaricabili = () => (S.imp.liste.clienti || []).filter(c => isAdmin() || !clienteNascosto(c));
const selectClienti = id => { const c = clientiScaricabili(); return c.length ? `<select id="${id}"><option value="">— scegli —</option>${c.map(x => `<option>${esc(x)}</option>`).join('')}</select>` : `<select id="${id}" disabled><option value="">Nessun cliente in elenco</option></select>`; };
const movimentoVisibile = (m, admin = isAdmin()) => admin || (!MOVIMENTI_RISERVATI.includes(m.causale) && !operatoreTecnico(m.operatore) && !clienteNascosto(m.cliente));
const campo = k => CAMPI.find(c => c.k === k);

// Data di produzione: gg/mm/aaaa, mm/aaaa oppure aaaa. Restituisce il testo normalizzato,
// '' se vuota, null se non valida (data impossibile o futura).
function normalizzaDataProduzione(testo) {
  let t = String(testo ?? '').trim().replace(/[.\-\s]/g, '/');
  if (!t) return '';
  if (/^\d{6}$|^\d{8}$/.test(t)) t = dataConBarre(t); // mk1.4 (R-102): solo cifre (es. 122026 → 12/2026)
  let g = null, m = null, a;
  let x;
  if ((x = t.match(/^(\d{1,2})\/(\d{1,2})\/(\d{4})$/))) { g = +x[1]; m = +x[2]; a = +x[3]; }
  else if ((x = t.match(/^(\d{1,2})\/(\d{4})$/))) { m = +x[1]; a = +x[2]; }
  else if ((x = t.match(/^(\d{4})$/))) { a = +x[1]; }
  else return null;
  if (a < 1900) return null;
  if (m !== null && (m < 1 || m > 12)) return null;
  if (g !== null) { const d = new Date(a, m - 1, g); if (d.getFullYear() !== a || d.getMonth() !== m - 1 || d.getDate() !== g) return null; }
  const oggi = new Date();
  const primo = new Date(a, m === null ? 0 : m - 1, g === null ? 1 : g);
  if (primo > oggi) return null;
  const due = n => String(n).padStart(2, '0');
  return g !== null ? `${due(g)}/${due(m)}/${a}` : m !== null ? `${due(m)}/${a}` : String(a);
}
// mk1.4 (R-102): con il tastierino numerico (senza "/") la barra la mette l'app, in base al numero di cifre:
// fino a 4 = anno; 5-6 = mm/aaaa; 7-8 = gg/mm/aaaa. Se si scrive a mano un carattere diverso da una cifra
// (tastiera completa, incolla) il campo non viene più toccato finché non si svuota.
function dataConBarre(cifre) {
  const d = cifre.slice(0, 8);
  if (d.length <= 4) return d;
  if (d.length <= 6) return d.slice(0, 2) + '/' + d.slice(2);
  return d.slice(0, 2) + '/' + d.slice(2, 4) + '/' + d.slice(4);
}
document.addEventListener('input', e => {
  const el = e.target;
  if (!el.matches || !el.matches('input[data-dataprod]')) return;
  if (!el.value) { delete el.dataset.manuale; return; }
  if (e.inputType && /Paste|Drop/.test(e.inputType)) el.dataset.manuale = '1';
  if (e.data && /\D/.test(e.data)) el.dataset.manuale = '1';
  if (el.dataset.manuale || /[^\d/]/.test(el.value)) return;
  const allaFine = el.selectionStart === null || el.selectionStart === el.value.length;
  if (!allaFine) return; // modifica a metà del testo: non si sposta nulla
  const nuovo = dataConBarre(el.value.replace(/\D/g, ''));
  if (nuovo !== el.value) { el.value = nuovo; try { el.setSelectionRange(nuovo.length, nuovo.length); } catch (x) { /* ignorato */ } }
});
// Chiave per ordinare la data di produzione (aaaa-mm-gg)
function chiaveDataProduzione(v) {
  const p = String(v || '').split('/').reverse();
  if (!p[0]) return '';
  return `${p[0]}-${(p[1] || '00').padStart(2, '0')}-${(p[2] || '00').padStart(2, '0')}`;
}
function valoreLeggibile(c, v) {
  if (c.t === 'sino') return v ? 'Sì' : 'No';
  if (c.t === 'euro') return fmtEuro(v);
  if (c.t === 'numero') return fmtNum(v);
  return v ?? '';
}

function inputCampo(c, v, id = 'f-' + c.k) {
  if (c.t === 'sino') {
    return `<div class="sino" id="${id}">
      <label><input type="radio" name="${id}" value="1" ${v === true ? 'checked' : ''}> Sì</label>
      <label><input type="radio" name="${id}" value="0" ${v === false ? 'checked' : ''}> No</label></div>`;
  }
  if (c.t === 'lista') {
    const voci = S.imp.liste[c.k] || [];
    const extra = v && !voci.includes(v) ? [v] : [];
    return `<select id="${id}"><option value="">— scegli —</option>${ordinaVoci([...voci, ...extra]).map(o => `<option ${o === v ? 'selected' : ''}>${esc(o)}</option>`).join('')}</select>`;
  }
  if (c.t === 'dataprod') return `<input id="${id}" inputmode="numeric" data-dataprod autocomplete="off" placeholder="gg/mm/aaaa, mm/aaaa o aaaa" value="${esc(v ?? '')}">`;
  const tipo = (c.t === 'numero' || c.t === 'euro') ? 'inputmode="decimal"' : '';
  return `<input id="${id}" ${tipo} value="${esc(v ?? '')}">`;
}
function leggiCampo(c, id = 'f-' + c.k) {
  if (c.t === 'sino') { const r = $(`input[name="${id}"]:checked`); return r ? r.value === '1' : null; }
  const v = $('#' + id).value;
  if (c.t === 'numero' || c.t === 'euro') return numOrNull(v);
  return v.trim();
}

// ---------------------------------------------------------------- navigazione
const ROTTE = {};
function vai(h) { if (location.hash === h) mostra(); else location.hash = h; }
// Icone (tratto semplice, colore del testo)
const ICONE = {
  home: '<path d="M3 11l9-7 9 7M5 10v10h5v-6h4v6h5V10"/>',
  ricerca: '<circle cx="10.5" cy="10.5" r="6.5"/><path d="M15.5 15.5L21 21"/>',
  nuovo: '<rect x="3" y="3" width="18" height="18" rx="3"/><path d="M12 8v8M8 12h8"/>',
  riordino: '<path d="M12 3.5L21.5 20h-19z"/><path d="M12 9.5v5"/><path d="M12 17.4v.2"/>',
  tabella: '<rect x="3" y="4" width="18" height="16" rx="2"/><path d="M3 9h18M3 14h18M9 4v16"/>',
  registro: '<path d="M4 8h15M15 4l4 4-4 4"/><path d="M20 16H5M9 12l-4 4 4 4"/>',
  controllo: '<path d="M9 5H6v16h12V5h-3"/><rect x="9" y="3" width="6" height="4" rx="1"/><path d="M9 13l2 2 4-4"/>',
  scarichi: '<path d="M12 3.5v13.5M7 12l5 5 5-5M6.5 21h11"/><path d="M21.6 4.4c-.3-.6-.9-.9-1.6-.9-.8 0-1.4.4-1.4 1 0 1.4 3 .7 3 2.1 0 .6-.6 1.1-1.5 1.1-.7 0-1.4-.4-1.7-.9M20.1 2.3v1.2M20.1 7.7v1.2"/>',
  impostazioni: '<circle cx="12" cy="12" r="2.8"/><path d="M12 2.8l1.6 2.3 2.7-.8.6 2.7 2.7.6-.8 2.7 2.4 1.7-2.4 1.7.8 2.7-2.7.6-.6 2.7-2.7-.8L12 21.2l-1.6-2.3-2.7.8-.6-2.7-2.7-.6.8-2.7L2.8 12l2.4-1.7-.8-2.7 2.7-.6.6-2.7 2.7.8z"/>',
};
const icona = k => `<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round">${ICONE[k]}</svg>`;

// Schermate raggiungibili da Home, barra e menu laterale
function vociMenu() {
  const admin = isAdmin();
  return [
    { r: 'ricerca', t: 'Ricerca' },
    { r: 'tabella', t: 'Tabella' },
    { r: 'registro', t: 'Registro movimenti' },
    { r: 'riordino', t: 'Da riacquistare', conta: daRiordinare().length },
    // funzioni riservate all'admin, separate dalle altre
    { r: 'nuovo', t: 'Nuovo articolo', admin: true },
    { r: 'controllo', t: 'Controllo inventario', admin: true },
    { r: 'scarichi', t: 'Scarico commesse', admin: true, conta: scarichiDaRegistrare().length },
    // Impostazioni sempre in fondo
    { r: 'impostazioni', t: 'Impostazioni', fondo: true },
  ].filter(v => !v.admin || admin);
}
function apriCassetto(apri) {
  $('#cassetto').classList.toggle('aperto', apri);
  $('#cassetto').setAttribute('aria-hidden', String(!apri));
  $('#velo').classList.toggle('nascosto', !apri);
}
// Legenda delle sigle delle posizioni (in impostazioni.json; elenco definitivo da Carlo)
const LEGENDA_ESEMPIO = { UT: 'Ufficio Tecnico', M: 'Magazzino' };
function mostraLegenda() {
  const leg = (S.imp && S.imp.legendaPosizioni) || {};
  const sigle = Object.keys(leg).sort((a, b) => a.localeCompare(b, 'it'));
  modale(`<h1>Legenda posizioni</h1>
    <table class="legenda"><thead><tr><th>Sigla</th><th>Significato</th></tr></thead><tbody>
    ${sigle.length ? sigle.map(k => `<tr><td><b>${esc(k)}</b></td><td>${esc(leg[k])}</td></tr>`).join('') : '<tr><td colspan="2">Nessuna sigla inserita</td></tr>'}</tbody></table>
    <p class="nota">Esempio: "UT 1.4" = Ufficio Tecnico, scaffale 1, ripiano 4.</p>
    <div class="azioni"><button class="primario" data-esito="ok">Chiudi</button></div>`);
}
function aggiornaBarra() {
  // mk1.4 (R-101): icona del carrello nella barra in alto, accesa quando contiene almeno un articolo
  if (!$('#apri-carrello')) {
    $('#stato-utente').insertAdjacentHTML('beforebegin', `<a id="apri-carrello" class="carrello-barra" href="#/carrello">${ICONA_CARRELLO}<span class="conta"></span></a>`);
  }
  $('#apri-carrello').classList.toggle('attivo', (location.hash.slice(2).split('/')[0]) === 'carrello');
  aggiornaIconaCarrello();
  $('#versione-app').textContent = `Magazzino digitale · versione ${VERSIONE_APP}${isAdmin() ? ' · modalità admin' : ''}`;
  $('#stato-utente').innerHTML = `${esc(S.operatore || '')} ${isAdmin() ? '<span class="badge-admin">ADMIN</span>' : ''}`;
  const corrente = location.hash.slice(2).split('/')[0] || 'home';
  document.body.classList.toggle('in-home', corrente === 'home'); // mk1.3 (R-90): nella Home niente barra delle schermate
  const voci = vociMenu();
  const comuni = voci.filter(v => !v.admin && !v.fondo), riservate = voci.filter(v => v.admin), fondo = voci.filter(v => v.fondo);
  const scheda = v => `<a href="#/${v.r}" class="${v.r === corrente ? 'attivo' : ''}">${esc(v.t)}${v.conta ? `<span class="conta">${v.conta}</span>` : ''}${v.admin ? '<span class="tag-admin">ADMIN</span>' : ''}</a>`;
  $('#menu').innerHTML = comuni.map(scheda).join('') + (riservate.length ? '<span class="separatore"></span>' + riservate.map(scheda).join('') + '<span class="separatore"></span>' : '') + fondo.map(scheda).join('');
  const riga = v => `<a href="#/${v.r}" class="${v.r === corrente ? 'attivo' : ''}">${icona(v.r)}<span>${esc(v.t)}</span>${v.conta ? `<span class="badge-conta">${v.conta}</span>` : ''}${v.admin ? '<span class="tag-admin">ADMIN</span>' : ''}</a>`;
  $('#cassetto').innerHTML = `<div class="chiudi"><button aria-label="Chiudi" data-chiudi>×</button></div>
    ${[{ r: 'home', t: 'Home' }, ...comuni].map(riga).join('')}
    ${riservate.length ? '<hr class="separatore">' + riservate.map(riga).join('') + '<hr class="separatore">' : ''}${fondo.map(riga).join('')}
    <div class="versione">Versione ${VERSIONE_APP}</div>`;
}
// ---------------------------------------------------------------- Manutenzione (app sospesa)
let inManutenzione = false;
const appSospesa = () => S.imp && S.imp.appAttiva === false;
// Rilegge lo stato dall'archivio: così blocca anche chi aveva già l'app aperta su un altro dispositivo.
async function controllaStato() {
  try { const imp = await archivio.leggiJSON('impostazioni.json'); if (imp) S.imp.appAttiva = imp.appAttiva; } catch (e) { /* si tiene lo stato in memoria */ }
  if (appSospesa() && !isAdmin()) { mostraManutenzione(); return false; }
  if (inManutenzione) { inManutenzione = false; document.body.classList.remove('manutenzione'); await caricaTutto(); }
  return true;
}
function mostraManutenzione() {
  inManutenzione = true;
  document.body.classList.add('manutenzione');
  apriCassetto(false);
  $('#modale').classList.add('nascosto');
  $('#menu').innerHTML = ''; $('#stato-utente').innerHTML = '';
  $('#contenuto').innerHTML = `<div class="manutenzione-box">
    <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round"><path d="M14.7 6.3a4 4 0 0 0-5.3 5.3L3.5 17.5a1.4 1.4 0 0 0 2 2l5.9-5.9a4 4 0 0 0 5.3-5.3l-2.4 2.4-2-.5-.5-2z"/></svg>
    <h1>App in manutenzione</h1>
    <p>L'app è momentaneamente sospesa dall'amministratore.<br>Riprova più tardi.</p>
    <button class="discreto" id="m-admin">Accesso admin</button></div>`;
  $('#m-admin').onclick = async () => {
    if (!await entraAdmin()) return;
    inManutenzione = false; document.body.classList.remove('manutenzione');
    await caricaTutto();
    if (!S.operatore || !(S.imp.liste.operatori || []).includes(S.operatore)) await scegliOperatore(true);
    vai('#/home');
  };
}
window.addEventListener('unhandledrejection', e => { if (e.reason && (e.reason.manutenzione || e.reason.gestito)) e.preventDefault(); });

// R-86 · la schermata si disegna subito con i dati già in memoria; i controlli vanno in sottofondo
async function mostra() {
  if (!archivio) return;
  if (await uscitaDallaTabella()) return; // mk1.3 (R-93)
  apriCassetto(false);
  if (inManutenzione) { if (!await controllaStato()) return; }
  else if (appSospesa() && !isAdmin()) return mostraManutenzione();
  window.scrollTo(0, 0);
  await disegnaRotta(false);
  controllaInSottofondo();
}
async function disegnaRotta(mantieniPosizione) {
  const y = window.scrollY;
  const [nome, ...arg] = location.hash.slice(2).split('/');
  const f = ROTTE[nome || 'home'] || ROTTE.home;
  aggiornaBarra();
  try { await f(...arg.map(decodeURIComponent)); }
  catch (e) { if (e.manutenzione || e.gestito) return; console.error(e); $('#contenuto').innerHTML = `<div class="riquadro"><b>Errore:</b> ${esc(e.message)}</div>`; }
  if (appSospesa() && isAdmin()) $('#contenuto').insertAdjacentHTML('afterbegin', '<div class="striscia-sospesa">App sospesa: gli operatori vedono la schermata di manutenzione. Riattivala da Impostazioni.</div>');
  if (mantieniPosizione) window.scrollTo(0, y);
}

// ---------------------------------------------------------------- 1. Home
ROTTE.home = () => {
  const admin = isAdmin();
  const voci = vociMenu();
  const tile = v => `<a href="#/${v.r}" class="${v.admin ? 'admin' : ''}"><span class="icona">${icona(v.r)}</span>${v.conta ? `<span class="conta">${v.conta}</span>` : ''}${v.admin ? '<span class="tag-admin">ADMIN</span>' : ''}<span class="nome">${esc(v.t)}</span></a>`;
  const riservate = voci.filter(v => v.admin);
  // operatore: una sola riga con Impostazioni in fondo; admin: funzioni admin e Impostazioni su righe separate
  $('#contenuto').innerHTML = riservate.length
    ? `<div class="home">${voci.filter(v => !v.admin && !v.fondo).map(tile).join('')}</div>
       <hr class="separatore-home"><div class="home">${riservate.map(tile).join('')}</div>
       <hr class="separatore-home"><div class="home">${voci.filter(v => v.fondo).map(tile).join('')}</div>`
    : `<div class="home">${voci.map(tile).join('')}</div>`;

};
function soloAdmin() {
  if (isAdmin()) return true;
  $('#contenuto').innerHTML = `<div class="riquadro">Questa funzione richiede la modalità admin.<div class="azioni"><button class="primario" id="b-admin">Entra come admin</button></div></div>`;
  $('#b-admin').onclick = async () => { if (await entraAdmin()) mostra(); };
  return false;
}

// ---------------------------------------------------------------- 2. Ricerca
const filtriRicerca = { testo: '', categoria: '', posizione: '', stato: '', vendibile: '', pubblicato: '', giacenza: false, completare: false, ordine: 'codice:1' };
// R-78 · articoli con dati da completare (dopo l'importazione)
// mk1.3 (R-95): la descrizione "/" non conta più
const daCompletare = a => a.modello === '/' || norm(a.marca) === 'sconosciuto' || norm(a.posizione) === 'sconosciuta' ||
  a.costo === null || a.costo === undefined || a.valore === null || a.valore === undefined || !a.foto;
const ORDINI_RICERCA = [['codice:1', 'Codice (crescente)'], ['codice:-1', 'Codice (decrescente)'], ['creato:-1', 'Aggiunti di recente'], ['creato:1', 'Aggiunti da più tempo'],
  ['produzione:-1', 'Produzione (più recente)'], ['produzione:1', 'Produzione (meno recente)'],
  ['costo:-1', 'Costo (dal più alto)', true], ['costo:1', 'Costo (dal più basso)', true], ['valore:-1', 'Valore (dal più alto)', true], ['valore:1', 'Valore (dal più basso)', true]];
// Ordina articoli: i valori mancanti vanno sempre in fondo
function ordinaArticoli(lista, ordine) {
  const [k, verso] = ordine.split(':'); const v = Number(verso);
  const chiave = a => k === 'produzione' ? (chiaveDataProduzione(a.dataProduzione) || null)
    : k === 'costo' || k === 'valore' ? (a[k] === null || a[k] === undefined ? null : Number(a[k]))
    : (a[k] || null);
  return lista.slice().sort((a, b) => {
    const x = chiave(a), y = chiave(b);
    if (x === null && y === null) return a.codice.localeCompare(b.codice);
    if (x === null) return 1; if (y === null) return -1;
    return (x > y ? 1 : x < y ? -1 : a.codice.localeCompare(b.codice)) * (x === y ? 1 : v);
  });
}

const vistaRicerca = () => { try { return localStorage.getItem('magazzino.vista') === 'griglia' ? 'griglia' : 'lista'; } catch (e) { return 'lista'; } };
function cellaGriglia(a, conCarrello = false) {
  return `<li data-codice="${esc(a.codice)}" class="${statoScorta(a)}"><img data-foto="${esc(a.foto)}" alt="">
    <div class="nome"><b>${esc(a.marca)}</b><br>${esc(a.modello)}<br><span class="q">${conCarrello ? quantitaConCarrello(a) : fmtNum(a.quantita)} ${esc(a.um)}</span></div>${conCarrello ? controlloCarrello(a) : ''}</li>`;
}
ROTTE.ricerca = async () => {
  await caricaCarrello(); // mk1.4 (R-101)
  if (rottaCorrente() !== 'ricerca') return;
  const L = S.imp.liste, admin = isAdmin();
  if (!admin) { filtriRicerca.vendibile = ''; filtriRicerca.pubblicato = ''; filtriRicerca.completare = false; if (/costo|valore/.test(filtriRicerca.ordine)) filtriRicerca.ordine = 'codice:1'; }
  const sel = (k, voci, etichetta) => `<select data-filtro="${k}"><option value="">${etichetta}: tutte</option>${voci.map(v => `<option ${filtriRicerca[k] === v ? 'selected' : ''}>${esc(v)}</option>`).join('')}</select>`;
  $('#contenuto').innerHTML = `
    <div class="barra-ricerca"><input class="cerca" id="testo" type="search" placeholder="Cerca per codice, marca, modello, descrizione, misure…" value="${esc(filtriRicerca.testo)}">
      <div class="segmenti vista">${[['lista', 'Lista'], ['griglia', 'Griglia']].map(([k, t]) => `<button data-vista="${k}" class="${vistaRicerca() === k ? 'attivo' : ''}">${t}</button>`).join('')}</div></div>
    <div class="filtri">
      ${sel('categoria', L.categoria, 'Categoria')}${sel('posizione', L.posizione, 'Posizione')}${sel('stato', L.stato, 'Stato')}
      ${admin ? `<select data-filtro="vendibile"><option value="">Vend: tutti</option><option value="si" ${filtriRicerca.vendibile === 'si' ? 'selected' : ''}>Vendibili</option><option value="no" ${filtriRicerca.vendibile === 'no' ? 'selected' : ''}>Non vendibili</option></select>
      ${sel('pubblicato', L.pubblicato, 'Pubblicato')}` : ''}
      <label><input type="checkbox" id="giacenza" ${filtriRicerca.giacenza ? 'checked' : ''}> Disponibile a magazzino</label>
      ${admin ? `<label title="Modello &quot;/&quot;, marca &quot;Sconosciuto&quot;, posizione &quot;Sconosciuta&quot;, senza costo, valore o foto"><input type="checkbox" id="completare" ${filtriRicerca.completare ? 'checked' : ''}> Da completare</label>` : ''}
      <select id="ordine" aria-label="Ordina per">${ORDINI_RICERCA.filter(o => admin || !o[2]).map(([v, t]) => `<option value="${v}" ${v === filtriRicerca.ordine ? 'selected' : ''}>Ordina: ${t}</option>`).join('')}</select>
      <button class="elimina-filtri" id="pulisci">Elimina filtri</button>
    </div>
    <p class="nota" id="conteggio"></p><ul class="${vistaRicerca() === 'griglia' ? 'griglia' : 'elenco'}" id="risultati"></ul>`;
  const aggiorna = () => {
    // R-79 · ogni parola deve comparire, in qualsiasi ordine
    const parole = String(filtriRicerca.testo).split(/\s+/).map(norm).filter(Boolean);
    const r = ordinaArticoli(attivi().filter(a =>
      (!parole.length || (t => parole.every(p => t.includes(p)))(norm([a.codice, a.marca, a.modello, a.descrizione, a.dimensioni, a.varie, a.provenienza].join(' ')))) &&
      (!filtriRicerca.completare || daCompletare(a)) &&
      (!filtriRicerca.categoria || a.categoria === filtriRicerca.categoria) &&
      (!filtriRicerca.posizione || a.posizione === filtriRicerca.posizione) &&
      (!filtriRicerca.stato || a.stato === filtriRicerca.stato) &&
      (!filtriRicerca.pubblicato || a.pubblicato === filtriRicerca.pubblicato) &&
      (!filtriRicerca.vendibile || a.vendibile === (filtriRicerca.vendibile === 'si')) &&
      (!filtriRicerca.giacenza || Number(a.quantita) > 0)), filtriRicerca.ordine);
    $('#conteggio').textContent = `${r.length} articoli su ${attivi().length}`;
    $('#risultati').innerHTML = r.length ? r.map(a => vistaRicerca() === 'griglia' ? cellaGriglia(a, true) : rigaArticolo(a, true)).join('') : '<p class="vuoto">Nessun articolo trovato</p>';
    caricaImmagini($('#risultati'));
    collegaCaselleCarrello($('#risultati'), aggiornaConScorrimento);
  };
  const aggiornaConScorrimento = () => { const y = window.scrollY; aggiorna(); window.scrollTo(0, y); };
  $('#testo').oninput = e => { filtriRicerca.testo = e.target.value; aggiorna(); };
  $$('[data-filtro]').forEach(s => s.onchange = () => { filtriRicerca[s.dataset.filtro] = s.value; aggiorna(); });
  $('#giacenza').onchange = e => { filtriRicerca.giacenza = e.target.checked; aggiorna(); };
  if ($('#completare')) $('#completare').onchange = e => { filtriRicerca.completare = e.target.checked; aggiorna(); };
  $('#ordine').onchange = e => { filtriRicerca.ordine = e.target.value; aggiorna(); };
  $('#pulisci').onclick = () => { Object.assign(filtriRicerca, { testo: '', categoria: '', posizione: '', stato: '', vendibile: '', pubblicato: '', giacenza: false, completare: false }); ROTTE.ricerca(); };
  $$('[data-vista]').forEach(b => b.onclick = () => { try { localStorage.setItem('magazzino.vista', b.dataset.vista); } catch (e) { /* ignorato */ } ROTTE.ricerca(); });
  $('#risultati').onclick = e => { if (clicCarrello(e, aggiornaConScorrimento)) return; const li = e.target.closest('li[data-codice]'); if (li) vai('#/articolo/' + li.dataset.codice); };
  aggiorna();
  await avvisaSeCarrelloCambiato();
};
function rigaArticolo(a, conCarrello = false) {
  return `<li data-codice="${esc(a.codice)}" class="${statoScorta(a)}${conCarrello ? ' con-carrello' : ''}"><img data-foto="${esc(a.foto)}" alt="">
    <div class="info"><div class="riga1">${esc(a.marca)} - ${esc(a.modello)}</div>
      <div class="riga2">${esc(a.codice)} · ${esc(a.descrizione)}${a.dimensioni ? ` · <span class="dimensioni">${esc(a.dimensioni)}</span>` : ''}</div>
      <div class="riga2">${esc(a.posizione)} · ${esc(a.stato)}${inAllarme(a) ? ' · <span>da riacquistare</span>' : ''}</div></div>
    ${conCarrello === true ? latoCarrello(a) : `<div class="qta">${fmtNum(a.quantita)}<small>${esc(a.um)}</small></div>`}</li>`;
}

// ---------------------------------------------------------------- 2b. Carrello (mk1.4, R-101)
// Ogni operatore ha il suo carrello, salvato in rete nel file carrelli.json della cartella dati:
// { versione: 1, carrelli: { "<operatore>": { aggiornato, voci: [{ codice, quantita }] } } }.
// Resta finché non viene scaricato su una commessa o svuotato. Il file non fa parte dei dati
// dell'inventario: si scrive senza il controllo delle modifiche altrui (ogni operatore tocca solo il suo).
const FILE_CARRELLI = 'carrelli.json';
const carrello = { op: null, voci: new Map(), caricato: false };
const ICONA_CARRELLO = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M2.5 3.5h2.6l2.3 11.2a1.6 1.6 0 0 0 1.6 1.3h8.4a1.6 1.6 0 0 0 1.6-1.2l1.6-6.8H6.1"/><circle cx="9.5" cy="20" r="1.4"/><circle cx="17.5" cy="20" r="1.4"/></svg>';
const ICONA_CESTINO = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 7h16M9 7V4.5h6V7M6.5 7l1 13h9l1-13M10 11v6M14 11v6"/></svg>';
async function leggiCarrelli() {
  try { return (await archivio.leggiJSON(FILE_CARRELLI)) || { versione: 1, carrelli: {} }; }
  catch (e) { console.error(e); return null; }
}
// Carica il carrello dell'operatore corrente (sempre, o solo se è cambiato l'operatore)
async function caricaCarrello(forza = false) {
  if (!archivio || !S.operatore) return;
  if (!forza && carrello.caricato && carrello.op === S.operatore) return;
  const f = await leggiCarrelli();
  if (!f) { if (carrello.op !== S.operatore) { carrello.op = S.operatore; carrello.voci = new Map(); } return; }
  const mio = (f.carrelli || {})[S.operatore];
  carrello.op = S.operatore; carrello.caricato = true;
  carrello.voci = new Map(((mio && mio.voci) || []).filter(v => v && v.codice && Number(v.quantita) > 0).map(v => [v.codice, Number(v.quantita)]));
  aggiornaIconaCarrello();
}
// Salvataggio in rete: rilegge il file e cambia solo il carrello dell'operatore corrente
let salvaCarrelloInCorso = Promise.resolve(), tempoCarrello = null;
function salvaCarrello(subito = false) {
  clearTimeout(tempoCarrello);
  const esegui = () => {
    salvaCarrelloInCorso = salvaCarrelloInCorso.then(async () => {
      const op = carrello.op; if (!op) return;
      const voci = [...carrello.voci].map(([codice, quantita]) => ({ codice, quantita }));
      salvataggiInCorso++;
      try {
        const f = (await leggiCarrelli()) || { versione: 1, carrelli: {} };
        f.carrelli = f.carrelli || {};
        if (voci.length) f.carrelli[op] = { aggiornato: adessoISO(), voci }; else delete f.carrelli[op];
        await archivio.scriviJSON(FILE_CARRELLI, f);
      } catch (e) { console.error(e); avviso('Carrello non salvato in rete: controlla la connessione', true); }
      finally { salvataggiInCorso--; }
    });
    return salvaCarrelloInCorso;
  };
  if (subito) return esegui();
  tempoCarrello = setTimeout(esegui, 500);
  return Promise.resolve();
}
const nelCarrello = codice => carrello.voci.get(codice) || 0;
function aggiornaIconaCarrello() {
  const b = $('#apri-carrello'); if (!b) return;
  const n = carrello.voci.size;
  b.classList.toggle('pieno', n > 0);
  b.title = n ? `Carrello: ${n} ${n === 1 ? 'articolo' : 'articoli'}` : 'Carrello vuoto';
  b.setAttribute('aria-label', b.title);
  $('.conta', b).textContent = n || '';
}
// Controlla le quantità del carrello con le giacenze attuali (altri utenti possono aver scaricato nel frattempo).
// Riduce le quantità a quelle rimaste e toglie gli articoli esauriti o archiviati; restituisce le righe cambiate.
function riconciliaCarrello() {
  const cambi = [];
  for (const [codice, q] of [...carrello.voci]) {
    const a = trova(codice);
    const disp = a && !a.archiviato ? Math.max(0, Number(a.quantita) || 0) : 0;
    const nome = a ? `${a.codice} · ${a.marca} ${a.modello}` : codice;
    if (disp <= 0) { carrello.voci.delete(codice); cambi.push(`<li><b>${esc(nome)}</b>: non più disponibile, tolto dal carrello</li>`); }
    else if (q > disp) { carrello.voci.set(codice, disp); cambi.push(`<li><b>${esc(nome)}</b>: ${fmtNum(q)} → <b>${fmtNum(disp)} ${esc(a.um)}</b> (rimasti in magazzino)</li>`); }
  }
  return cambi;
}
async function avvisaSeCarrelloCambiato() {
  const cambi = riconciliaCarrello();
  if (!cambi.length) return false;
  aggiornaIconaCarrello();
  salvaCarrello(true);
  await modale(`<h1>Attenzione: alcuni articoli non sono più disponibili</h1>
    <p>Nel frattempo altri utenti hanno scaricato o modificato alcuni articoli del tuo carrello. Ho aggiornato le quantità con quelle rimaste:</p>
    <ul>${cambi.join('')}</ul>
    <div class="azioni"><button class="primario" data-esito="ok">Ho capito</button></div>`);
  return true;
}
// mk1.5 (R-105): controlli compatti. Fuori dal carrello: pulsante con il carrello. Nel carrello il pulsante diventa
// "− quantità +" (la cifra si può anche scrivere; il + si ferma alla giacenza) e la quantità in magazzino compare
// barrata in rosso con accanto, in rosso, quella che resterebbe.
const restoCarrello = a => Number(a.quantita) - nelCarrello(a.codice);
const quantitaConCarrello = a => nelCarrello(a.codice)
  ? `<span class="con-carrello-q"><span class="barrata">${fmtNum(a.quantita)}</span> <span class="resto" data-resto="${esc(a.codice)}">${fmtNum(restoCarrello(a))}</span></span>`
  : fmtNum(a.quantita);
function controlloCarrello(a, conCestino = false) {
  const q = nelCarrello(a.codice);
  if (!q) return `<button class="btn-carrello" data-carrello="${esc(a.codice)}" aria-label="Metti nel carrello" title="Metti nel carrello" ${Number(a.quantita) <= 0 ? 'disabled' : ''}>${ICONA_CARRELLO}</button>`;
  return `<div class="controllo-carrello"><div class="contatore" data-contatore="${esc(a.codice)}">
      <button data-meno="${esc(a.codice)}" aria-label="${q <= 1 ? 'Togli dal carrello' : 'Uno in meno'}">−</button>
      <input inputmode="decimal" data-qta-carrello="${esc(a.codice)}" value="${esc(String(q).replace('.', ','))}" aria-label="Quantità nel carrello">
      <button data-piu="${esc(a.codice)}" aria-label="Uno in più" ${q >= Number(a.quantita) ? 'disabled' : ''}>+</button></div>
    ${conCestino ? `<button class="cestino" data-togli-carrello="${esc(a.codice)}" aria-label="Togli dal carrello" title="Togli dal carrello">${ICONA_CESTINO}</button>` : ''}</div>`;
}
// Colonna di destra delle righe in lista: fuori dal carrello quantità e pulsante affiancati (come prima);
// nel carrello quantità barrata in alto (con il cestino, nella schermata Carrello) e contatore sotto, così
// la riga resta larga e alta come prima.
function latoCarrello(a, conCestino = false) {
  if (!nelCarrello(a.codice)) return `<div class="lato-carrello"><div class="qta">${fmtNum(a.quantita)}<small>${esc(a.um)}</small></div>${controlloCarrello(a)}</div>`;
  return `<div class="lato-carrello nel-carrello"><div class="riga-q"><div class="qta">${quantitaConCarrello(a)}<small>${esc(a.um)}</small></div>${conCestino ? `<button class="cestino" data-togli-carrello="${esc(a.codice)}" aria-label="Togli dal carrello" title="Togli dal carrello">${ICONA_CESTINO}</button>` : ''}</div>${controlloCarrello(a)}</div>`;
}
// Clic nei controlli del carrello dentro un elenco (Ricerca o Carrello).
// Restituisce true se il clic riguardava il carrello (così non si apre la scheda dell'articolo).
function clicCarrello(e, ridisegna) {
  const el = e.target.closest('[data-carrello], [data-meno], [data-piu], [data-togli-carrello], .contatore, .controllo-carrello, .lato-carrello.nel-carrello');
  if (!el) return false;
  const codice = el.dataset.carrello || el.dataset.meno || el.dataset.piu || el.dataset.togliCarrello;
  if (!codice) return true; // clic sulla cifra o accanto ai pulsanti
  const a = trova(codice); if (!a) return true;
  const disp = Number(a.quantita) || 0, q = nelCarrello(codice);
  const cambia = n => {
    if (n <= 0) { carrello.voci.delete(codice); avviso('Tolto dal carrello'); } else carrello.voci.set(codice, n);
    salvaCarrello(); aggiornaIconaCarrello(); ridisegna();
  };
  if (el.dataset.togliCarrello) return cambia(0), true;
  if (el.dataset.meno) return cambia(q <= 1 ? 0 : q - 1), true;
  if (el.dataset.piu) { if (q < disp) cambia(Math.min(q + 1, disp)); return true; }
  // pulsante del carrello: entra con quantità 1 (o tutta la giacenza, se è meno di 1)
  if (disp <= 0) { avviso('Articolo esaurito: non si può mettere nel carrello', true); return true; }
  cambia(Math.min(1, disp)); avviso('Aggiunto al carrello');
  return true;
}
// Cifra scritta a mano nel contatore
function collegaCaselleCarrello(radice, ridisegna) {
  for (const inp of $$('[data-qta-carrello]', radice)) {
    const codice = inp.dataset.qtaCarrello, a = trova(codice);
    const contatore = inp.closest('.contatore'), resto = $(`[data-resto="${CSS.escape(codice)}"]`, radice), piu = $('[data-piu]', contatore);
    const segna = errato => contatore.classList.toggle('sbagliato', errato);
    inp.onfocus = () => inp.select();
    inp.oninput = () => {
      const q = numOrNull(inp.value);
      if (q === null || Number.isNaN(q) || q < 0) return segna(true);
      if (q > Number(a.quantita)) { segna(true); if (resto) resto.textContent = fmtNum(Number(a.quantita) - q); return; }
      segna(false);
      if (resto) resto.textContent = fmtNum(Number(a.quantita) - q);
      if (piu) piu.disabled = q >= Number(a.quantita);
      if (q > 0) { carrello.voci.set(codice, q); salvaCarrello(); aggiornaIconaCarrello(); }
    };
    inp.onchange = () => {
      const q = numOrNull(inp.value);
      if (q === 0) { carrello.voci.delete(codice); salvaCarrello(); aggiornaIconaCarrello(); avviso('Tolto dal carrello'); return ridisegna(); }
      if (q === null || Number.isNaN(q) || q < 0) { avviso('Quantità non valida', true); return ridisegna(); }
      if (q > Number(a.quantita)) { avviso(`In magazzino ce ne sono solo ${fmtNum(a.quantita)} ${a.um}`, true); return ridisegna(); }
      ridisegna();
    };
    inp.onkeydown = e => { if (e.key === 'Enter') inp.blur(); };
  }
}

ROTTE.carrello = async () => {
  await caricaCarrello(true);
  const disegna = () => {
    const vista = (() => { try { return localStorage.getItem('magazzino.vistaCarrello') === 'griglia' ? 'griglia' : 'lista'; } catch (e) { return 'lista'; } })();
    const arts = [...carrello.voci.keys()].map(trova).filter(Boolean);
    const voce = a => vista === 'griglia'
      ? `<li data-codice="${esc(a.codice)}" class="${statoScorta(a)}"><img data-foto="${esc(a.foto)}" alt=""><div class="nome"><b>${esc(a.marca)}</b><br>${esc(a.modello)}<br><span class="q">${quantitaConCarrello(a)} ${esc(a.um)}</span></div><div class="fondo-cella">${controlloCarrello(a, true)}</div></li>`
      : `<li data-codice="${esc(a.codice)}" class="${statoScorta(a)} con-carrello"><img data-foto="${esc(a.foto)}" alt="">
          <div class="info"><div class="riga1">${esc(a.marca)} - ${esc(a.modello)}</div><div class="riga2">${esc(a.codice)} · ${esc(a.descrizione)}${a.dimensioni ? ` · <span class="dimensioni">${esc(a.dimensioni)}</span>` : ''}</div><div class="riga2">${esc(a.posizione)}</div></div>
          ${latoCarrello(a, true)}</li>`;
    $('#contenuto').innerHTML = `<h1>Carrello</h1>
      ${arts.length ? `<div class="barra-ricerca"><p class="nota" style="flex:1;margin:0">${arts.length} ${arts.length === 1 ? 'articolo' : 'articoli'} · operatore ${esc(S.operatore)}</p>
        <div class="segmenti vista">${[['lista', 'Lista'], ['griglia', 'Griglia']].map(([k, t]) => `<button data-vista="${k}" class="${vista === k ? 'attivo' : ''}">${t}</button>`).join('')}</div></div>
      <ul class="${vista === 'griglia' ? 'griglia' : 'elenco'} lista-carrello" id="voci-carrello">${arts.map(voce).join('')}</ul>
      <div class="riquadro scarico-carrello">
        <label>Cliente <span class="obbl">*</span></label>${selectClienti('k-cliente')}
        <p class="nota">Il cliente non è nell'elenco? Chiama l'admin per farlo aggiungere.</p>
        <label>Lavoro <span class="obbl">*</span></label><input id="k-lavoro">
        <label>Note</label><textarea id="k-note"></textarea>
        <p class="nota">Cliente, lavoro e note valgono per tutti gli articoli del carrello.</p>
        <div class="azioni"><button class="scarico" id="k-scarica">Scarica tutti su commessa</button><button class="pericolo" id="k-svuota">Svuota carrello</button></div>
      </div>` : `<p class="vuoto">Il carrello è vuoto.<br>Metti gli articoli nel carrello dalla <a href="#/ricerca">Ricerca</a>, con il pulsante del carrello.</p>`}`;
    caricaImmagini();
    if (!arts.length) return;
    $$('[data-vista]').forEach(b => b.onclick = () => { try { localStorage.setItem('magazzino.vistaCarrello', b.dataset.vista); } catch (e) { /* ignorato */ } disegna(); });
    $('#voci-carrello').onclick = e => { if (!clicCarrello(e, disegna)) { const li = e.target.closest('li[data-codice]'); if (li) vai('#/articolo/' + li.dataset.codice); } };
    collegaCaselleCarrello($('#voci-carrello'), disegna);
    $('#k-svuota').onclick = async () => {
      if (!await conferma(`<h1>Svuotare il carrello?</h1><p>Tolgo tutti gli articoli (${carrello.voci.size}) dal carrello. Il magazzino non cambia.</p>`, 'Svuota')) return;
      carrello.voci.clear(); await salvaCarrello(true); aggiornaIconaCarrello(); avviso('Carrello svuotato'); disegna();
    };
    $('#k-scarica').onclick = e => scaricaCarrello(e.target, disegna);
  };
  disegna();
  if (await avvisaSeCarrelloCambiato()) disegna(); // prima la pagina, poi l'avviso sopra di essa
};

// Scarico di tutto il carrello sul cliente scelto: un movimento "Scarico commessa" per articolo
async function scaricaCarrello(bottone, ridisegna) {
  const cliente = $('#k-cliente').value.trim(), lavoro = $('#k-lavoro').value.trim(), note = $('#k-note').value.trim();
  if ($$('.contatore.sbagliato').length) return avviso('Correggi le quantità segnate in rosso', true);
  if (!cliente || !lavoro) return avviso('Cliente e lavoro sono obbligatori', true);
  if (await avvisaSeCarrelloCambiato()) return ridisegna();
  const righe = [...carrello.voci].map(([codice, q]) => ({ a: trova(codice), q })).filter(x => x.a);
  if (!righe.length) return avviso('Il carrello è vuoto', true);
  for (const { a, q } of righe) if (!(q > 0) || q > Number(a.quantita)) return avviso(`Quantità non valida per ${a.codice}`, true);
  const ok = await conferma(`<h1>Scaricare tutto il carrello?</h1>
    <p>Cliente: <b>${esc(cliente)}</b><br>Lavoro: <b>${esc(lavoro)}</b>${note ? `<br>Note: ${esc(note)}` : ''}</p>
    <div class="contenitore-tabella"><table><thead><tr><th>Articolo</th><th class="num">Scarico</th><th class="num">Restano</th></tr></thead><tbody>
    ${righe.map(({ a, q }) => `<tr><td>${esc(a.codice)} · ${esc(a.marca)} ${esc(a.modello)}</td><td class="num">${fmtNum(q)} ${esc(a.um)}</td><td class="num">${fmtNum(Number(a.quantita) - q)}</td></tr>`).join('')}
    </tbody></table></div><p class="nota">Operatore: ${esc(S.operatore)} · ${righe.length} ${righe.length === 1 ? 'movimento' : 'movimenti'} di scarico</p>`, 'Scarica tutti');
  if (!ok) return;
  bottone.disabled = true;
  try {
    for (const { a, q } of righe) {
      const dopo = Number(a.quantita) - q;
      a.quantita = dopo; a.modificato = oggiISO();
      nuovoMovimento(a, { causale: 'Scarico commessa', quantita: -q, giacenzaDopo: dopo, cliente, lavoro, note, registrato: false, registratoIl: null, costoUnit: a.costo ?? null, valoreUnit: a.valore ?? null });
    }
    await salvaInventario(); await salvaMovimenti();
    carrello.voci.clear(); await salvaCarrello(true); aggiornaIconaCarrello();
    avviso(`Scaricati ${righe.length} articoli su ${cliente}`);
    vai('#/ricerca');
  } catch (err) {
    bottone.disabled = false;
    if (!err.gestito && !err.manutenzione) { console.error(err); avviso('Errore nello scarico: ' + err.message, true); }
  }
}

// ---------------------------------------------------------------- 3. Scheda articolo
ROTTE.articolo = async codice => {
  const a = trova(codice);
  if (!a) { $('#contenuto').innerHTML = '<p class="vuoto">Articolo non trovato</p>'; return; }
  const admin = isAdmin();
  if (a.archiviato && !admin) { $('#contenuto').innerHTML = '<p class="vuoto">Articolo non più disponibile</p>'; return; }
  const vuoto = v => (v === null || v === undefined || v === '') ? '/' : v;
  const righe = CAMPI.filter(c => !c.admin || admin).map(c => `<dt>${esc(c.l.replace(' (€)', ''))}</dt><dd>${esc(c.t === 'sino' ? valoreLeggibile(c, a[c.k]) : vuoto(a[c.k] === null || a[c.k] === undefined || a[c.k] === '' ? '' : valoreLeggibile(c, a[c.k])))}</dd>`).join('');
  const movs = S.movimenti.filter(m => m.codice === a.codice && movimentoVisibile(m, admin)).slice(-8).reverse();
  $('#contenuto').innerHTML = `
    <h1>${esc(a.codice)} · ${esc(a.modello)}</h1>
    <p class="nota" style="margin-top:-8px">${esc(a.marca)} · ${esc(a.descrizione)}</p>
    ${a.archiviato ? `<div class="riquadro striscia-archivio">Articolo archiviato il ${fmtGiorno(a.archiviatoIl)}${a.archiviatoDa ? ` da ${esc(a.archiviatoDa)}` : ''}. Non compare nell'inventario.<div class="azioni"><button class="primario" id="b-ripristina">Ripristina</button></div></div>` : ''}
    ${!a.archiviato && inAllarme(a) ? `<div class="riquadro avviso-scorta">Da riacquistare: ${fmtNum(a.quantita)} ${esc(a.um)} rimasti${admin ? `, soglia ${fmtNum(a.soglia)}` : ''}</div>` : ''}
    <div class="scheda">
      <div>${a.foto ? `<img class="grande" data-foto="${esc(a.foto)}" data-grande="1" id="foto-grande" alt="">` : `<img class="grande" src="${FOTO_ASSENTE}" alt="Nessuna foto">`}
        ${(a.fotoAltre || []).length ? `<button class="larga" id="b-altre-foto">Altre foto (${a.fotoAltre.length})</button>` : ''}</div>
      <div class="riquadro"><dl class="campi">${righe}
        ${admin ? `<dt>Totale costo</dt><dd>${a.costo == null ? '/' : fmtEuro(a.costo * a.quantita)}</dd><dt>Totale valore</dt><dd>${a.valore == null ? '/' : fmtEuro(a.valore * a.quantita)}</dd>` : ''}
        <dt>Aggiunto</dt><dd>${esc(vuoto(fmtGiorno(a.creato)))}</dd><dt>Modificato</dt><dd>${esc(vuoto(fmtGiorno(a.modificato)))}</dd></dl></div>
    </div>
    ${a.archiviato ? '' : `<div class="azioni">
      ${admin ? `<button class="carico" onclick="vai('#/carico/${a.codice}')">Carico</button>` : ''}
      <button class="scarico" onclick="vai('#/scarico/${a.codice}')" ${Number(a.quantita) <= 0 ? 'disabled' : ''}>Scarica su commessa</button>
      ${admin ? `<button onclick="vai('#/smaltimento/${a.codice}')" ${Number(a.quantita) <= 0 ? 'disabled' : ''}>Smaltisci</button>
        <button onclick="vai('#/rettifica/${a.codice}')">Rettifica</button>
        <button onclick="vai('#/modifica/${a.codice}')">Modifica</button>
        <button onclick="vai('#/simile/${a.codice}')">Aggiungi articolo simile</button>
        <button class="archivia" id="b-archivia">Archivia</button>` : ''}
    </div>`}
    <h2>Ultimi movimenti</h2>${tabellaMovimenti(movs, false)}`;
  await caricaImmagini();
  const g = $('#foto-grande');
  if (g) g.onclick = () => (a.fotoAltre || []).length ? apriGalleria(a.codice, 0) : ingrandisciFoto(a.foto);
  if ($('#b-altre-foto')) $('#b-altre-foto').onclick = () => apriGalleria(a.codice, 1);
  if ($('#b-archivia')) $('#b-archivia').onclick = () => archiviaArticolo(a);
  if ($('#b-ripristina')) $('#b-ripristina').onclick = () => ripristinaArticolo(a);
};

function tabellaMovimenti(movs, conArticolo = true, conAnnulla = false) {
  if (!movs.length) return '<p class="vuoto">Nessun movimento</p>';
  const admin = isAdmin();
  const annulla = conAnnulla && admin;
  return `<div class="contenitore-tabella"><table><thead><tr><th>Data</th>${conArticolo ? '<th>Articolo</th>' : ''}<th>Causale</th><th class="num">Q.tà</th><th class="num">Giacenza</th><th>Cliente</th><th>Lavoro</th><th>Note</th><th>Operatore</th>${annulla ? '<th></th>' : ''}</tr></thead><tbody>
    ${movs.map(m => {
      let note = m.note || '';
      if (m.causale === 'Modifica dati') {
        const nascosto = !admin && campo(m.campo) && campo(m.campo).admin;
        note = `${campo(m.campo) ? campo(m.campo).l : m.campo}: ${nascosto ? '(riservato)' : `${m.prima ?? ''} → ${m.dopo ?? ''}`}`;
      }
      const motivo = annulla ? motivoNonAnnullabile(m) : '';
      const senzaQta = MOVIMENTI_RISERVATI.includes(m.causale);
      return `<tr><td>${fmtData(m.data)}</td>${conArticolo ? `<td class="testo-lungo"><div>${nomeArticolo(m)}</div></td>` : ''}
        <td>${esc(m.causale)}</td><td class="num">${senzaQta ? '' : (m.quantita > 0 ? '+' : '') + fmtNum(m.quantita)}</td><td class="num">${senzaQta ? '' : fmtNum(m.giacenzaDopo)}</td>
        <td>${esc(m.cliente)}</td><td>${esc(m.lavoro)}</td><td>${esc(note)}</td><td>${esc(m.operatore)}</td>
        ${annulla ? `<td><button class="pericolo piccolo" data-annulla="${esc(m.id)}" ${motivo ? `disabled title="${esc(motivo)}"` : ''}>Annulla</button></td>` : ''}</tr>`;
    }).join('')}</tbody></table></div>`;
}

// ---------------------------------------------------------------- 4. Nuovo / Modifica
ROTTE.nuovo = () => formArticolo(null);
ROTTE.simile = codice => { const s = trova(codice); if (s) formArticolo(null, s); else vai('#/nuovo'); };
ROTTE.modifica = codice => formArticolo(trova(codice));

function formArticolo(a, sorgente = null) {
  if (!soloAdmin()) return;
  const nuovo = !a;
  // "Aggiungi articolo simile": tutti i dati della sorgente (foto comprese), quantità vuota
  const base = a || (sorgente ? Object.assign({}, sorgente, { quantita: null }) : { vendibile: null, pubblicato: (S.imp.liste.pubblicato || []).includes('Non pubblicato') ? 'Non pubblicato' : '', allarme: false });
  const fotoSorgente = sorgente && sorgente.foto ? sorgente.foto : null;
  const campi = CAMPI.filter(c => !(c.k === 'quantita' && !nuovo));
  // R-88 · altre foto: quelle già salvate (o da copiare dall'articolo sorgente) e quelle nuove, già ritagliate
  const altre = { esistenti: [...((a || sorgente || {}).fotoAltre || [])], tolte: [], nuove: [] };
  const copertinaAttuale = nuovo ? fotoSorgente : a.foto;
  $('#contenuto').innerHTML = `
    <h1>${nuovo ? (sorgente ? `Nuovo articolo simile a ${esc(sorgente.codice)}` : 'Nuovo articolo') : `Modifica ${esc(a.codice)}`}</h1>
    ${sorgente ? `<p class="nota">Dati e foto copiati da ${esc(sorgente.codice)} · ${esc(sorgente.marca)} ${esc(sorgente.modello)}. Inserisci la quantità e cambia i campi diversi.</p>` : ''}
    <div class="riquadro"><div class="griglia-form">
      ${campi.map(c => `<div><label>${esc(c.l)} ${c.obbl ? '<span class="obbl">*</span>' : ''}</label>${inputCampo(c, base[c.k])}</div>`).join('')}
    </div>
    ${nuovo ? '' : '<p class="nota">La quantità si cambia con Rettifica, Scarico o Smaltimento, così resta traccia nel registro.</p>'}
    <label>Foto</label>
    <div class="pulsanti-foto"><button type="button" class="primario" id="b-copertina">+ Foto di copertina</button><button type="button" id="b-altre">+ Aggiungi altre foto</button></div>
    <input type="file" id="f-foto" class="file-nascosto" accept="image/*" tabindex="-1" aria-hidden="true">
    <input type="file" id="f-altre" class="file-nascosto" accept="image/*" multiple tabindex="-1" aria-hidden="true">
    <div id="copertina-box" class="${copertinaAttuale ? '' : 'nascosto'}"><p class="titoletto-foto">Copertina (usata per la miniatura)</p>
      <img id="anteprima" class="foto-anteprima nascosto" alt="">
      ${copertinaAttuale ? `<img id="copertina-attuale" class="foto-anteprima" data-foto="${esc(copertinaAttuale)}" alt="">` : ''}</div>
    <div id="altre-box"></div>
    <p class="nota">Dalla galleria puoi sceglierne più di una insieme. Ogni foto passa dal ritaglio in 3:2.${copertinaAttuale ? ' Una nuova copertina sostituisce quella attuale.' : ''}</p>
    </div>
    <div class="azioni"><button class="primario" id="b-salva">Salva</button><button onclick="history.back()">Annulla</button></div>`;
  caricaImmagini();
  const disegnaAltre = () => {
    const voci = [...altre.esistenti.map((n, i) => `<li><img data-foto="${esc(n)}" alt=""><button type="button" class="togli" data-togli="e${i}" aria-label="Togli foto">×</button></li>`),
      ...altre.nuove.map((b, i) => `<li><img src="${b.url}" alt=""><button type="button" class="togli" data-togli="n${i}" aria-label="Togli foto">×</button></li>`)];
    $('#altre-box').innerHTML = voci.length ? `<p class="titoletto-foto">Altre foto (${voci.length})</p><ul class="striscia-foto">${voci.join('')}</ul>` : '';
    caricaImmagini($('#altre-box'));
  };
  disegnaAltre();
  $('#altre-box').onclick = e => {
    const b = e.target.closest('[data-togli]'); if (!b) return;
    const tipo = b.dataset.togli[0], i = Number(b.dataset.togli.slice(1));
    if (tipo === 'e') altre.tolte.push(...altre.esistenti.splice(i, 1));
    else URL.revokeObjectURL(altre.nuove.splice(i, 1)[0].url);
    disegnaAltre();
  };
  let fotoScelta = null; // copertina già ritagliata in 3:2
  $('#b-copertina').onclick = () => $('#f-foto').click();
  $('#b-altre').onclick = () => $('#f-altre').click();
  $('#f-foto').onchange = async e => {
    const f = e.target.files[0]; const img = $('#anteprima');
    if (!f) return;
    const ritagliata = await ritagliaFoto(f, { titolo: 'copertina' });
    e.target.value = ''; // così si può scegliere di nuovo lo stesso file
    if (!ritagliata) return; // annullato: resta la foto scelta prima (se c'era)
    fotoScelta = ritagliata;
    img.src = URL.createObjectURL(fotoScelta); img.classList.remove('nascosto');
    if ($('#copertina-attuale')) $('#copertina-attuale').classList.add('nascosto');
    $('#copertina-box').classList.remove('nascosto');
  };
  $('#f-altre').onchange = async e => {
    const files = [...e.target.files]; e.target.value = '';
    for (let i = 0; i < files.length; i++) {
      const r = await ritagliaFoto(files[i], { titolo: files.length > 1 ? `foto ${i + 1} di ${files.length}` : '', multiplo: files.length > 1 });
      if (r === 'stop') break;
      if (r) altre.nuove.push({ blob: r, url: URL.createObjectURL(r) });
      disegnaAltre();
    }
  };
  const aggiornaSoglia = () => { const on = leggiCampo(campo('allarme')) === true; $('#f-soglia').disabled = !on; };
  $$('input[name="f-allarme"]').forEach(r => r.onchange = aggiornaSoglia); aggiornaSoglia();
  $('#b-salva').onclick = async e => {
    e.target.disabled = true;
    try { await salvaArticolo(a, campi, fotoSorgente, fotoScelta, { esistenti: altre.esistenti, tolte: altre.tolte, nuove: altre.nuove.map(x => x.blob) }); }
    catch (err) { if (!err.gestito && !err.manutenzione) { console.error(err); avviso('Errore nel salvataggio: ' + err.message, true); } }
    e.target.disabled = false;
  };
}

async function salvaArticolo(a, campi, fotoSorgente = null, file = null, altre = { esistenti: [], tolte: [], nuove: [] }) {
  const nuovo = !a;
  const v = {};
  for (const c of campi) v[c.k] = leggiCampo(c);
  if (!v.allarme) v.soglia = null;
  const mancanti = campi.filter(c => c.obbl && (v[c.k] === null || v[c.k] === '')).map(c => c.l);
  if (v.allarme && v.soglia === null) mancanti.push('Soglia minima');
  if (mancanti.length) return avviso('Campi obbligatori mancanti: ' + mancanti.join(', '), true);
  if ('dataProduzione' in v) {
    const d = normalizzaDataProduzione(v.dataProduzione);
    if (d === null) return avviso('Data produzione non valida: usa gg/mm/aaaa, mm/aaaa oppure aaaa (non nel futuro)', true);
    v.dataProduzione = d;
  }
  for (const k of ['quantita', 'costo', 'valore', 'soglia']) {
    if (k in v && (Number.isNaN(v[k]) || (v[k] !== null && v[k] < 0))) return avviso(`Valore non valido in "${campo(k).l}"`, true);
  }

  if (nuovo) {
    const uguale = x => norm(x.marca) === norm(v.marca) && norm(x.modello) === norm(v.modello) && norm(x.stato) === norm(v.stato);
    const dop = attivi().find(uguale);
    if (dop && (await gestisciDoppione(dop, v, file, altre.nuove)) !== 'nuovo') return;
    const arch = S.articoli.find(x => x.archiviato && uguale(x));
    if (arch) {
      const r = await modale(`<h1>Articolo in archivio</h1>
        <p>In archivio c'è già <b>${esc(arch.codice)} · ${esc(arch.marca)} - ${esc(arch.modello)}</b> (${esc(arch.stato)}), archiviato il ${fmtGiorno(arch.archiviatoIl)}.</p>
        <p>Vuoi ripristinarlo invece di creare un articolo nuovo? Dopo il ripristino potrai caricare la quantità con "Carico".</p>
        <div class="azioni"><button class="primario" data-esito="ripristina">Ripristina ${esc(arch.codice)}</button><button data-esito="nuovo">Crea comunque un nuovo articolo</button><button data-esito="no">Annulla</button></div>`);
      if (r === 'ripristina') return ripristinaArticolo(arch, true);
      if (r !== 'nuovo') return;
    }
    const codice = String(S.imp.prossimoCodice).padStart(4, '0');
    const art = Object.assign({ codice }, v, { foto: '', fotoAltre: [], creato: oggiISO(), modificato: oggiISO() });
    delete art.fotoNumero;
    art.foto = file ? await salvaFoto(codice, file) : fotoSorgente ? await copiaFoto(fotoSorgente, codice) : '';
    // R-88 · le altre foto (copiate dall'articolo simile e nuove) prendono i nomi del nuovo codice
    art.fotoAltre = await caricaAltreFoto(art, altre.nuove, altre.esistenti);
    if (!art.foto && art.fotoAltre.length) art.foto = art.fotoAltre.shift(); // senza copertina: la prima foto diventa copertina
    if (!art.fotoAltre.length) { delete art.fotoAltre; delete art.fotoNumero; }
    S.articoli.push(art);
    S.imp.prossimoCodice += 1;
    const nAltre = (art.fotoAltre || []).length;
    nuovoMovimento(art, { causale: 'Carico', quantita: art.quantita, giacenzaDopo: art.quantita, note: 'Nuovo articolo' + (nAltre ? ` (${nAltre} altre foto)` : '') });
    await salvaImpostazioni(); await salvaInventario(); await salvaMovimenti();
    avviso(`Articolo ${codice} creato`);
    return vai('#/articolo/' + codice);
  }

  let cambi = 0;
  for (const c of campi) {
    const prima = a[c.k] ?? null, dopo = v[c.k] ?? null;
    if (String(prima ?? '') === String(dopo ?? '')) continue;
    a[c.k] = dopo; cambi++;
    nuovoMovimento(a, { causale: 'Modifica dati', campo: c.k, prima: valoreLeggibile(c, prima), dopo: valoreLeggibile(c, dopo), primaV: prima, dopoV: dopo });
  }
  if (file) {
    // la nuova copertina sostituisce il file della copertina attuale (di solito 0001.jpg)
    a.foto = await salvaFoto(a.foto || a.codice, file); cambi++;
    nuovoMovimento(a, { causale: 'Modifica dati', campo: 'foto', prima: '', dopo: 'foto sostituita', nonAnnullabile: true });
  }
  // R-88 · altre foto tolte e aggiunte
  const tolte = altre.tolte.filter(n => (a.fotoAltre || []).includes(n));
  if (tolte.length || altre.nuove.length) {
    const aggiunte = await caricaAltreFoto(a, altre.nuove);
    a.fotoAltre = (a.fotoAltre || []).filter(n => !tolte.includes(n)).concat(aggiunte);
    if (!a.foto && a.fotoAltre.length) a.foto = a.fotoAltre.shift();
    cambi++;
    nuovoMovimento(a, { causale: 'Modifica dati', campo: 'foto', prima: '', nonAnnullabile: true,
      dopo: [aggiunte.length ? `aggiunte ${aggiunte.length} altre foto` : '', tolte.length ? `tolte ${tolte.length} altre foto` : ''].filter(Boolean).join(', ') });
  }
  if (!cambi) { avviso('Nessuna modifica'); return vai('#/articolo/' + a.codice); }
  a.modificato = oggiISO();
  await salvaInventario(); await salvaMovimenti();
  if (tolte.length) await spostaInEliminate(tolte);
  avviso('Modifiche salvate');
  vai('#/articolo/' + a.codice);
}

async function gestisciDoppione(dop, v, file, nuoveAltre = []) {
  const posDiversa = v.posizione !== dop.posizione;
  const attesa = modale(`<h1>Articolo già presente</h1>
    <p>Esiste già <b>${esc(dop.codice)} · ${esc(dop.modello)}</b> (${esc(dop.marca)} – ${esc(dop.descrizione)}, ${esc(dop.stato)}) con <b>${fmtNum(dop.quantita)} ${esc(dop.um)}</b> in ${esc(dop.posizione)}.</p>
    <img data-foto="${esc(dop.foto)}" class="foto-anteprima" alt="">
    <p>Aggiungo <b>${fmtNum(v.quantita)} ${esc(dop.um)}</b> a questo articolo?</p>
    <ul class="nota"><li>Costo e valore saranno sostituiti da quelli inseriti (se compilati).</li><li>Gli altri campi restano quelli esistenti.</li></ul>
    ${posDiversa ? `<p class="allarme">Attenzione: hai indicato la posizione ${esc(v.posizione)}, ma l'articolo è registrato in ${esc(dop.posizione)}. La posizione resta ${esc(dop.posizione)}.</p>` : ''}
    ${file ? '<label class="sino"><label><input type="checkbox" id="sostituisci"> Sostituisci la foto con quella nuova</label></label>' : ''}
    ${nuoveAltre.length ? `<label class="sino"><label><input type="checkbox" id="aggiungi-altre" checked> Aggiungi anche ${nuoveAltre.length === 1 ? "l'altra foto" : `le ${nuoveAltre.length} altre foto`} a questo articolo</label></label>` : ''}
    <p class="nota">Se invece è un articolo diverso (per esempio con lo stesso modello "/"), crealo come articolo nuovo.</p>
    <div class="azioni"><button class="primario" data-esito="si">Aggiungi quantità</button><button data-esito="nuovo">Crea comunque un articolo nuovo</button><button data-esito="no">Annulla</button></div>`);
  caricaImmagini($('#modale'));
  const r = await attesa;
  const sostituisci = file && $('#sostituisci') && $('#sostituisci').checked;
  const conAltre = nuoveAltre.length && $('#aggiungi-altre') && $('#aggiungi-altre').checked;
  if (r === 'nuovo') return 'nuovo';
  if (r !== 'si') return;
  dop.quantita = Number(dop.quantita) + Number(v.quantita);
  const note = ['Carico su articolo esistente'];
  for (const k of ['costo', 'valore']) {
    if (v[k] !== null && v[k] !== dop[k]) {
      nuovoMovimento(dop, { causale: 'Modifica dati', campo: k, prima: valoreLeggibile(campo(k), dop[k]), dopo: valoreLeggibile(campo(k), v[k]), primaV: dop[k] ?? null, dopoV: v[k] });
      dop[k] = v[k];
    }
  }
  if (sostituisci) { dop.foto = await salvaFoto(dop.foto || dop.codice, file); note.push('foto sostituita'); }
  if (conAltre) {
    const aggiunte = await caricaAltreFoto(dop, nuoveAltre);
    dop.fotoAltre = (dop.fotoAltre || []).concat(aggiunte);
    if (!dop.foto) dop.foto = dop.fotoAltre.shift();
    note.push(`aggiunte ${aggiunte.length} altre foto`);
  }
  dop.modificato = oggiISO();
  nuovoMovimento(dop, { causale: 'Carico', quantita: v.quantita, giacenzaDopo: dop.quantita, note: note.join(', ') });
  await salvaInventario(); await salvaMovimenti();
  avviso(`Aggiunti ${fmtNum(v.quantita)} ${dop.um} a ${dop.codice}`);
  vai('#/articolo/' + dop.codice);
}

// ---------------------------------------------------------------- 5. Scarico, 6. Smaltimento e rettifica
ROTTE.scarico = codice => formMovimento(trova(codice), 'scarico');
ROTTE.carico = codice => { if (soloAdmin()) formCarico(trova(codice)); };

// Carico di altri pezzi di un articolo già presente (admin)
function formCarico(a) {
  if (!a || a.archiviato) { $('#contenuto').innerHTML = `<p class="vuoto">${a ? 'Articolo archiviato: ripristinalo per movimentarlo' : 'Articolo non trovato'}</p>`; return; }
  $('#contenuto').innerHTML = `<h1>Carico</h1>
    <ul class="elenco">${rigaArticolo(a)}</ul>
    <div class="riquadro">
      <label>Quantità da caricare <span class="obbl">*</span></label><input id="c-qta" inputmode="decimal">
      <div class="griglia-form">
        <div><label>Costo acquisto (€)</label><input id="c-costo" inputmode="decimal" placeholder="attuale: ${esc(fmtEuro(a.costo))}"></div>
        <div><label>Valore (€)</label><input id="c-valore" inputmode="decimal" placeholder="attuale: ${esc(fmtEuro(a.valore))}"></div>
      </div>
      <p class="nota">Costo e valore sono facoltativi: se li compili sostituiscono quelli attuali.</p>
      <label>Note</label><textarea id="c-note"></textarea>
    </div>
    <div class="azioni"><button class="carico" id="b-ok">Continua</button><button onclick="history.back()">Annulla</button></div>`;
  caricaImmagini();
  $('#b-ok').onclick = async () => {
    const q = numOrNull($('#c-qta').value), costo = numOrNull($('#c-costo').value), valore = numOrNull($('#c-valore').value), note = $('#c-note').value.trim();
    if (q === null || Number.isNaN(q) || q <= 0) return avviso('Inserisci una quantità valida', true);
    if (Number.isNaN(costo) || (costo !== null && costo < 0)) return avviso('Costo non valido', true);
    if (Number.isNaN(valore) || (valore !== null && valore < 0)) return avviso('Valore non valido', true);
    const dopo = Number(a.quantita) + q;
    const ok = await conferma(`<h1>Confermi il carico?</h1><p><b>${esc(a.codice)} · ${esc(a.marca)} ${esc(a.modello)}</b></p>
      <p>Quantità: ${fmtNum(a.quantita)} → <b>${fmtNum(dopo)} ${esc(a.um)}</b> (+${fmtNum(q)})</p>
      ${costo !== null ? `<p>Costo: ${fmtEuro(a.costo)} → <b>${fmtEuro(costo)}</b></p>` : ''}${valore !== null ? `<p>Valore: ${fmtEuro(a.valore)} → <b>${fmtEuro(valore)}</b></p>` : ''}
      ${note ? `<p>Note: ${esc(note)}</p>` : ''}`);
    if (!ok) return;
    for (const [k, v] of [['costo', costo], ['valore', valore]]) {
      if (v !== null && v !== a[k]) {
        nuovoMovimento(a, { causale: 'Modifica dati', campo: k, prima: valoreLeggibile(campo(k), a[k]), dopo: valoreLeggibile(campo(k), v), primaV: a[k] ?? null, dopoV: v });
        a[k] = v;
      }
    }
    a.quantita = dopo; a.modificato = oggiISO();
    nuovoMovimento(a, { causale: 'Carico', quantita: q, giacenzaDopo: dopo, note });
    await salvaInventario(); await salvaMovimenti();
    avviso(`Caricati ${fmtNum(q)} ${a.um}`);
    vai('#/articolo/' + a.codice);
  };
}
ROTTE.smaltimento = codice => { if (soloAdmin()) formMovimento(trova(codice), 'smaltimento'); };
ROTTE.rettifica = codice => { if (soloAdmin()) formMovimento(trova(codice), 'rettifica'); };

function formMovimento(a, tipo) {
  if (!a || a.archiviato) { $('#contenuto').innerHTML = `<p class="vuoto">${a ? 'Articolo archiviato: ripristinalo per movimentarlo' : 'Articolo non trovato'}</p>`; return; }
  const titoli = { scarico: 'Scarico su commessa', smaltimento: 'Smaltimento', rettifica: 'Rettifica inventario' };
  const campiExtra = {
    scarico: `<label>Quantità da scaricare <span class="obbl">*</span></label><input id="m-qta" inputmode="decimal">
      <label>Cliente <span class="obbl">*</span></label>
      ${selectClienti('m-cliente')}
      <p class="nota">Il cliente non è nell'elenco? Chiama l'admin per farlo aggiungere.</p>
      <label>Lavoro <span class="obbl">*</span></label><input id="m-lavoro">
      <label>Note</label><textarea id="m-note"></textarea>`,
    smaltimento: `<label>Quantità da smaltire <span class="obbl">*</span></label><input id="m-qta" inputmode="decimal">
      <label>Motivo <span class="obbl">*</span></label><textarea id="m-note"></textarea>`,
    rettifica: `<label>Quantità contata <span class="obbl">*</span></label><input id="m-qta" inputmode="decimal" value="${esc(a.quantita)}">
      <label>Nota</label><textarea id="m-note"></textarea>`,
  };
  $('#contenuto').innerHTML = `<h1>${titoli[tipo]}</h1>
    <ul class="elenco">${rigaArticolo(a)}</ul>
    <div class="riquadro">${campiExtra[tipo]}</div>
    <div class="azioni"><button class="primario" id="b-ok">Continua</button><button onclick="history.back()">Annulla</button></div>`;
  caricaImmagini();
  $('#b-ok').onclick = async () => {
    const q = numOrNull($('#m-qta').value), note = $('#m-note').value.trim();
    const cliente = $('#m-cliente') ? $('#m-cliente').value.trim() : '', lavoro = $('#m-lavoro') ? $('#m-lavoro').value.trim() : '';
    if (q === null || Number.isNaN(q) || q < 0 || (tipo !== 'rettifica' && q === 0)) return avviso('Inserisci una quantità valida', true);
    if (tipo !== 'rettifica' && q > Number(a.quantita)) return avviso(`Non puoi togliere più di ${fmtNum(a.quantita)} ${a.um}`, true);
    if (tipo === 'scarico' && (!cliente || !lavoro)) return avviso('Cliente e lavoro sono obbligatori', true);
    if (tipo === 'smaltimento' && !note) return avviso('Scrivi il motivo dello smaltimento', true);
    const delta = tipo === 'rettifica' ? q - Number(a.quantita) : -q;
    if (tipo === 'rettifica' && delta === 0) return avviso('La quantità contata è uguale a quella registrata: nessuna rettifica');
    const dopo = Number(a.quantita) + delta;
    const ok = await conferma(`<h1>Confermi?</h1><p><b>${titoli[tipo]}</b> di <b>${esc(a.codice)} · ${esc(a.modello)}</b> (${esc(a.marca)} – ${esc(a.descrizione)})</p>
      <p>Quantità: ${fmtNum(a.quantita)} → <b>${fmtNum(dopo)} ${esc(a.um)}</b> (${delta > 0 ? '+' : ''}${fmtNum(delta)})</p>
      ${tipo === 'scarico' ? `<p>Cliente: <b>${esc(cliente)}</b><br>Lavoro: <b>${esc(lavoro)}</b></p>` : ''}
      ${note ? `<p>Note: ${esc(note)}</p>` : ''}<p class="nota">Operatore: ${esc(S.operatore)}</p>`);
    if (!ok) return;
    a.quantita = dopo; a.modificato = oggiISO();
    const extra = tipo === 'scarico' ? { registrato: false, registratoIl: null, costoUnit: a.costo ?? null, valoreUnit: a.valore ?? null } : {};
    nuovoMovimento(a, Object.assign({ causale: { scarico: 'Scarico commessa', smaltimento: 'Smaltimento', rettifica: 'Rettifica' }[tipo], quantita: delta, giacenzaDopo: dopo, cliente, lavoro, note }, extra));
    await salvaInventario(); await salvaMovimenti();
    avviso('Movimento registrato');
    vai('#/articolo/' + a.codice);
  };
}

// ---------------------------------------------------------------- 7. Controllo inventario
ROTTE.controllo = (pos = '') => {
  if (!soloAdmin()) return;
  const arts = pos ? attivi().filter(a => a.posizione === pos) : [];
  $('#contenuto').innerHTML = `<h1>Controllo inventario</h1>
    <label>Posizione da controllare</label>
    <select id="c-pos"><option value="">— scegli —</option>${S.imp.liste.posizione.map(p => `<option ${p === pos ? 'selected' : ''}>${esc(p)}</option>`).join('')}</select>
    ${pos ? (arts.length ? `<p class="nota">Inserisci la quantità contata. Le righe uguali a quelle registrate non generano movimenti.</p>
      <ul class="elenco" id="lista-controllo">${arts.map(a => `<li style="cursor:default" class="${statoScorta(a)}"><img data-foto="${esc(a.foto)}" alt="" class="ingrandibile"><div class="info"><div class="riga1">${esc(a.marca)} - ${esc(a.modello)}</div>
        <div class="riga2">${esc(a.codice)} · ${esc(a.descrizione)} · registrati ${fmtNum(a.quantita)} ${esc(a.um)}</div></div>
        <div style="width:90px"><input inputmode="decimal" data-conta="${esc(a.codice)}" value="${esc(a.quantita)}"></div></li>`).join('')}</ul>
      <label>Nota per le rettifiche</label><input id="c-nota" value="Controllo inventario ${esc(pos)}">
      <div class="azioni"><button class="primario" id="c-salva">Salva differenze</button></div>` : '<p class="vuoto">Nessun articolo in questa posizione</p>') : ''}`;
  $('#c-pos').onchange = e => vai('#/controllo/' + encodeURIComponent(e.target.value));
  caricaImmagini();
  if ($('#lista-controllo')) $('#lista-controllo').onclick = e => { const img = e.target.closest('img'); if (img && img.dataset.foto) ingrandisciFoto(img.dataset.foto); };
  if (!$('#c-salva')) return;
  $('#c-salva').onclick = async () => {
    const diff = [];
    for (const inp of $$('[data-conta]')) {
      const a = trova(inp.dataset.conta), q = numOrNull(inp.value);
      if (q === null || Number.isNaN(q) || q < 0) return avviso(`Quantità non valida per ${a.codice}`, true);
      if (q !== Number(a.quantita)) diff.push([a, q]);
    }
    if (!diff.length) return avviso('Nessuna differenza: tutto corrisponde');
    const ok = await conferma(`<h1>Confermi ${diff.length} rettifiche?</h1><ul>${diff.map(([a, q]) => `<li><b>${esc(a.codice)} ${esc(a.modello)}</b> ${esc(a.descrizione)}: ${fmtNum(a.quantita)} → <b>${fmtNum(q)}</b></li>`).join('')}</ul>`);
    if (!ok) return;
    const nota = $('#c-nota').value.trim() || 'Controllo inventario';
    for (const [a, q] of diff) {
      const delta = q - Number(a.quantita); a.quantita = q; a.modificato = oggiISO();
      nuovoMovimento(a, { causale: 'Rettifica', quantita: delta, giacenzaDopo: q, note: nota });
    }
    await salvaInventario(); await salvaMovimenti();
    avviso(`${diff.length} rettifiche registrate`);
    mostra();
  };
};

// ---------------------------------------------------------------- 8. Tabella
const statoTabella = { ordina: 'codice', verso: 1, filtri: {}, selezione: null, completare: false, sospese: new Map() };
// mk1.3 (R-93): le modifiche fatte in Tabella restano "in sospeso" finché non si preme Salva (o si annullano)
let hashTabella = '#/tabella';
const chiaveSospesa = (codice, k) => codice + '|' + k;
const valoreInTabella = (a, k) => { const x = statoTabella.sospese.get(chiaveSospesa(a.codice, k)); return x ? x.v : a[k]; };
const ciSonoSospese = () => statoTabella.sospese.size > 0;
// mk1.3 (R-94): ridisegna la tabella lasciando lo scorrimento (della pagina e della tabella) dov'era
function ridisegnaTabella() {
  const c = $('.contenitore-tabella'), y = window.scrollY, t = c ? c.scrollTop : 0, l = c ? c.scrollLeft : 0;
  ROTTE.tabella();
  window.scrollTo(0, y);
  const n = $('.contenitore-tabella'); if (n) { n.scrollTop = t; n.scrollLeft = l; }
}
const COLONNE = [
  { k: 'foto', l: 'Foto' }, { k: 'codice', l: 'Codice' },
  ...CAMPI.map(c => ({ k: c.k, l: c.l.replace(' (€)', ''), c })),
];

ROTTE.tabella = () => {
  const admin = isAdmin();
  const cols = COLONNE.filter(x => !(x.c && x.c.admin) || admin);
  const valoreTesto = (a, x) => x.c ? String(valoreLeggibile(x.c, a[x.k])) : String(a[x.k] ?? '');
  // filtri: a tendina (valore esatto) per i campi con lista o Sì/No, a testo (contiene) per gli altri
  const aTendina = x => x.c && (x.c.t === 'lista' || x.c.t === 'sino');
  const passa = (a, x) => {
    const f = statoTabella.filtri[x.k]; if (!f) return true;
    if (x.c && x.c.t === 'sino') return (a[x.k] ? '1' : '0') === f;
    if (x.c && x.c.t === 'lista') return (a[x.k] ?? '') === f;
    return norm(valoreTesto(a, x)).includes(norm(f));
  };
  const cellaFiltro = x => {
    const f = statoTabella.filtri[x.k] || '', cl = f ? ' class="attivo"' : '';
    if (!aTendina(x)) return `<input data-filtra="${x.k}"${cl} value="${esc(f)}" placeholder="filtra">`;
    const voci = x.c.t === 'sino' ? [['1', 'Sì'], ['0', 'No']] : ordinaVoci([...new Set([...(S.imp.liste[x.c.lista || x.k] || []), ...attivi().map(a => a[x.k]).filter(Boolean)])]).map(v => [v, v]);
    return `<select data-filtra="${x.k}"${cl}><option value="">Tutti</option>${voci.map(([v, t]) => `<option value="${esc(v)}" ${v === f ? 'selected' : ''}>${esc(t)}</option>`).join('')}</select>`;
  };
  if (!admin) statoTabella.completare = false;
  // R-85 · "Da completare" (solo admin): stesso criterio della Ricerca
  let righe = attivi().filter(a => cols.every(x => passa(a, x)) && (!statoTabella.completare || daCompletare(a)));
  const o = statoTabella.ordina, cOrd = COLONNE.find(x => x.k === o);
  righe = righe.slice().sort((a, b) => {
    const numerico = cOrd && cOrd.c && ['numero', 'euro'].includes(cOrd.c.t);
    const chiave = x => o === 'dataProduzione' ? chiaveDataProduzione(x.dataProduzione) : numerico ? Number(x[o] ?? -Infinity) : String(valoreTesto(x, cOrd || { k: o })).toLowerCase();
    const va = chiave(a), vb = chiave(b);
    return (va > vb ? 1 : va < vb ? -1 : 0) * statoTabella.verso;
  });
  const num = x => x.c && ['numero', 'euro'].includes(x.c.t);
  // R-80 · selezione di più righe (solo admin)
  if (!admin) statoTabella.selezione = null;
  const sel = statoTabella.selezione;
  if (sel) for (const c of [...sel]) if (!righe.some(a => a.codice === c)) sel.delete(c); // solo righe visibili
  const tutteSel = sel && righe.length > 0 && righe.every(a => sel.has(a.codice));
  $('#contenuto').innerHTML = `<h1>Tabella inventario</h1>
    <div class="azioni">${admin ? `<button id="b-statistiche">Statistiche</button><button id="b-seleziona" class="${sel ? 'attivo' : ''}">${sel ? 'Fine selezione' : 'Seleziona'}</button>
      <label class="spunta-filtro${statoTabella.completare ? ' attivo' : ''}" title="Modello &quot;/&quot;, marca &quot;Sconosciuto&quot;, posizione &quot;Sconosciuta&quot;, senza costo, valore o foto"><input type="checkbox" id="t-completare" ${statoTabella.completare ? 'checked' : ''}> Da completare</label>` : ''}<button class="elimina-filtri" id="t-pulisci">Elimina filtri</button></div>
    <p class="nota">${righe.length} articoli. Clic sull'intestazione per ordinare.${sel ? ' Tocca le righe da modificare insieme, poi "Modifica" in basso.' : admin ? ' Clic su una cella per modificarla: le modifiche si salvano tutte insieme con «Salva» in basso. Una modifica della quantità viene registrata come rettifica.' : ''}</p>
    <div class="contenitore-tabella"><table id="tab"><thead>
      <tr>${sel ? `<th class="spunta"><input type="checkbox" id="sel-tutti" ${tutteSel ? 'checked' : ''} aria-label="Seleziona tutte le righe"></th>` : ''}${cols.map(x => `<th data-ord="${x.k}" class="${num(x) ? 'num' : ''}${statoTabella.ordina === x.k ? ' ordinata' : ''}">${esc(x.l)}${statoTabella.ordina === x.k ? (statoTabella.verso > 0 ? ' ▲' : ' ▼') : ''}</th>`).join('')}${admin ? '<th></th>' : ''}</tr>
      <tr class="filtro">${sel ? '<th></th>' : ''}${cols.map(x => x.k === 'foto' ? '<th></th>' : `<th>${cellaFiltro(x)}</th>`).join('')}${admin ? '<th></th>' : ''}</tr>
    </thead><tbody>
      ${righe.map(a => `<tr data-codice="${esc(a.codice)}" class="${statoScorta(a)}${sel && sel.has(a.codice) ? ' selezionata' : ''}">${sel ? `<td class="spunta"><input type="checkbox" data-sel="${esc(a.codice)}" ${sel.has(a.codice) ? 'checked' : ''} aria-label="Seleziona ${esc(a.codice)}"></td>` : ''}${cols.map(x => {
        if (x.k === 'foto') return `<td><img class="mini" data-foto="${esc(a.foto)}" alt=""></td>`;
        if (x.k === 'codice') return `<td><a href="#/articolo/${esc(a.codice)}">${esc(a.codice)}</a></td>`;
        const mod = admin && !sel && !(x.k === 'soglia' && !valoreInTabella(a, 'allarme'));
        const testo = esc(valoreLeggibile(x.c, valoreInTabella(a, x.k)));
        const lungo = ['modello', 'descrizione', 'varie'].includes(x.k);
        const sosp = statoTabella.sospese.has(chiaveSospesa(a.codice, x.k));
        return `<td class="${num(x) ? 'num ' : ''}${mod ? 'modificabile ' : ''}${lungo ? 'testo-lungo ' : ''}${sosp ? 'in-sospeso' : ''}" data-campo="${x.k}">${lungo ? `<div title="${testo}">${testo}</div>` : testo}</td>`;
      }).join('')}${admin ? `<td>${sel ? '' : `<button class="archivia piccolo" data-archivia="${esc(a.codice)}">Archivia</button>`}</td>` : ''}</tr>`).join('')}
    </tbody></table></div>
    ${admin && !sel ? '<div id="barra-sospese" class="nascosto"></div>' : ''}
    ${sel ? `<div class="barra-selezione"><span><b>${sel.size}</b> selezionati</span><button class="primario" id="b-modifica-sel" ${sel.size ? '' : 'disabled'}>Modifica ${sel.size || ''} articoli</button><button id="b-annulla-sel">Annulla</button></div>` : ''}`;
  caricaImmagini($('#tab'));
  hashTabella = location.hash || '#/tabella';
  aggiornaBarraSospese();
  if ($('#b-statistiche')) $('#b-statistiche').onclick = mostraStatistiche;
  $('#t-pulisci').onclick = () => { statoTabella.filtri = {}; statoTabella.completare = false; ridisegnaTabella(); };
  if ($('#t-completare')) $('#t-completare').onchange = e => { statoTabella.completare = e.target.checked; ridisegnaTabella(); };
  if ($('#b-seleziona')) $('#b-seleziona').onclick = () => {
    if (!sel && ciSonoSospese()) return avviso('Prima salva o annulla le modifiche in sospeso', true);
    statoTabella.selezione = sel ? null : new Set(); ridisegnaTabella();
  };
  if (sel) {
    $('#sel-tutti').onchange = e => { for (const a of righe) e.target.checked ? sel.add(a.codice) : sel.delete(a.codice); ridisegnaTabella(); };
    $('#b-annulla-sel').onclick = () => { statoTabella.selezione = null; ridisegnaTabella(); };
    $('#b-modifica-sel').onclick = () => modificaSelezionati([...sel].map(trova).filter(Boolean));
  }
  $$('th[data-ord]').forEach(th => th.onclick = () => {
    if (statoTabella.ordina === th.dataset.ord) statoTabella.verso *= -1; else { statoTabella.ordina = th.dataset.ord; statoTabella.verso = 1; }
    ridisegnaTabella();
  });
  $$('[data-filtra]').forEach(inp => inp.onchange = () => { statoTabella.filtri[inp.dataset.filtra] = inp.value.trim(); ridisegnaTabella(); });
  $('#tab tbody').onclick = e => {
    if (sel) { // in selezione: un tocco sulla riga la seleziona o deseleziona
      const tr = e.target.closest('tr[data-codice]'); if (!tr) return;
      if (e.target.closest('a')) e.preventDefault();
      const c = tr.dataset.codice; sel.has(c) ? sel.delete(c) : sel.add(c);
      return ridisegnaTabella();
    }
    const arch = e.target.closest('[data-archivia]');
    if (arch) return ciSonoSospese() ? avviso('Prima salva o annulla le modifiche in sospeso', true) : archiviaArticolo(trova(arch.dataset.archivia));
    const img = e.target.closest('img.mini');
    if (img) { if (img.dataset.foto) ingrandisciFoto(img.dataset.foto); return; }
    const td = e.target.closest('td.modificabile');
    if (td && !td.querySelector('input,select')) return modificaCella(td);
    const lungo = e.target.closest('td.testo-lungo');
    if (lungo) lungo.classList.toggle('espanso');
  };
};

// R-80 · modifica di più articoli insieme: Posizione, Categoria, Vend (mk1.4, R-103) e Pubblicato
const CAMPI_MULTIPLI = ['posizione', 'categoria', 'vendibile', 'pubblicato'];
async function modificaSelezionati(lista) {
  if (!lista.length) return;
  const opzioni = k => campo(k).t === 'sino' ? [['1', 'Sì'], ['0', 'No']] : (S.imp.liste[k] || []).map(v => [v, v]);
  const r = await modale(`<h1>Modifica ${lista.length} articoli</h1>
    <p class="nota">Scegli solo i campi da cambiare; gli altri restano come sono.</p>
    ${CAMPI_MULTIPLI.map(k => { const c = campo(k); return `<label>${esc(c.l)}</label><select id="multi-${k}"><option value="">— non cambiare —</option>${opzioni(k).map(([v, t]) => `<option value="${esc(v)}">${esc(t)}</option>`).join('')}</select>`; }).join('')}
    <div class="azioni"><button class="primario" data-esito="ok">Continua</button><button data-esito="no">Annulla</button></div>`);
  const nuovi = Object.fromEntries(CAMPI_MULTIPLI.map(k => [k, $('#multi-' + k).value]).filter(([, v]) => v)
    .map(([k, v]) => [k, campo(k).t === 'sino' ? v === '1' : v]));
  if (r !== 'ok') return;
  if (!Object.keys(nuovi).length) return avviso('Nessun campo scelto', true);
  const cambi = lista.flatMap(a => Object.entries(nuovi).filter(([k, v]) => a[k] !== v).map(([k, v]) => ({ a, k, v })));
  if (!cambi.length) return avviso('Gli articoli selezionati hanno già questi valori');
  const leggibile = (k, v) => campo(k).t === 'sino' ? valoreLeggibile(campo(k), v) : (v ?? '');
  const testo = Object.entries(nuovi).map(([k, v]) => `<li>${esc(campo(k).l)} → <b>${esc(leggibile(k, v))}</b></li>`).join('');
  if (!await conferma(`<h1>Confermi?</h1><ul>${testo}</ul><p>Su ${new Set(cambi.map(x => x.a.codice)).size} articoli (${cambi.length} modifiche). Ogni modifica viene registrata nel Registro movimenti.</p>`, 'Applica')) return;
  for (const { a, k, v } of cambi) {
    nuovoMovimento(a, { causale: 'Modifica dati', campo: k, prima: leggibile(k, a[k]), dopo: leggibile(k, v), primaV: a[k] ?? null, dopoV: v, note: 'Modifica multipla' });
    a[k] = v; a.modificato = oggiISO();
  }
  await salvaInventario(); await salvaMovimenti();
  statoTabella.selezione = null;
  avviso(`Modificati ${new Set(cambi.map(x => x.a.codice)).size} articoli`);
  ridisegnaTabella();
}

// mk1.3 (R-93): la cella modificata non si salva subito: il nuovo valore resta in sospeso (cella evidenziata)
// e si salvano tutte insieme con "Salva" nella barra in basso.
function modificaCella(td) {
  const a = trova(td.closest('tr').dataset.codice), c = campo(td.dataset.campo);
  const id = 'cella-' + c.k, attuale = valoreInTabella(a, c.k);
  if (c.t === 'sino') td.innerHTML = `<select id="${id}"><option value="1" ${attuale ? 'selected' : ''}>Sì</option><option value="0" ${attuale ? '' : 'selected'}>No</option></select>`;
  else td.innerHTML = inputCampo(c, attuale, id);
  const el = $('#' + id); el.focus();
  let fatto = false;
  const chiudi = salva => {
    if (fatto) return; fatto = true;
    if (salva) {
      let v;
      if (c.t === 'sino') v = el.value === '1';
      else if (c.t === 'numero' || c.t === 'euro') v = numOrNull(el.value);
      else v = el.value.trim();
      if (c.t === 'dataprod' && !Number.isNaN(v)) v = normalizzaDataProduzione(v);
      if (Number.isNaN(v) || (typeof v === 'number' && v < 0)) avviso('Valore non valido', true);
      else if (c.obbl && (v === null || v === '')) avviso(`"${c.l}" è obbligatorio`, true);
      else if (c.t === 'dataprod' && v === null) avviso('Data produzione non valida: usa gg/mm/aaaa, mm/aaaa oppure aaaa', true);
      else metteInSospeso(a, c, v, td.closest('tr'));
    }
    disegnaCella(td, a, c);
    aggiornaBarraSospese();
  };
  el.onkeydown = e => { if (e.key === 'Enter') chiudi(true); if (e.key === 'Escape') chiudi(false); };
  el.onblur = () => chiudi(true);
  if (el.tagName === 'SELECT') el.onchange = () => chiudi(true);
}
// Uguale al valore salvato: la modifica in sospeso si toglie; diverso: si aggiorna
function metteInSospeso(a, c, v, tr) {
  const k = chiaveSospesa(a.codice, c.k);
  const uguale = c.k === 'quantita' ? v === Number(a.quantita) : String(a[c.k] ?? '') === String(v ?? '');
  if (uguale) statoTabella.sospese.delete(k); else statoTabella.sospese.set(k, { codice: a.codice, k: c.k, v });
  if (c.k === 'allarme') {
    // senza allarme la soglia si svuota al salvataggio: niente soglia in sospeso
    if (!v) statoTabella.sospese.delete(chiaveSospesa(a.codice, 'soglia'));
    else if (valoreInTabella(a, 'soglia') === null || valoreInTabella(a, 'soglia') === undefined) avviso('Allarme attivato: ora imposta la soglia minima nella colonna accanto');
    const tdSoglia = tr && tr.querySelector('td[data-campo="soglia"]');
    if (tdSoglia) { tdSoglia.classList.toggle('modificabile', !!v); disegnaCella(tdSoglia, a, campo('soglia')); }
  }
}
function disegnaCella(td, a, c) {
  const testo = esc(valoreLeggibile(c, valoreInTabella(a, c.k)));
  td.innerHTML = td.classList.contains('testo-lungo') ? `<div title="${testo}">${testo}</div>` : testo;
  td.classList.toggle('in-sospeso', statoTabella.sospese.has(chiaveSospesa(a.codice, c.k)));
}
// Barra in basso con il numero di modifiche in sospeso. I pulsanti restano gli stessi (si aggiorna solo il testo),
// così un clic su "Salva" mentre una cella è aperta non si perde.
function aggiornaBarraSospese() {
  const b = $('#barra-sospese'); if (!b) return;
  const n = statoTabella.sospese.size;
  if (!b.firstChild) {
    b.innerHTML = '<span id="sospese-testo"></span><button class="primario" id="b-salva-sospese">Salva</button><button id="b-annulla-sospese">Annulla</button>';
    $('#b-salva-sospese').onclick = async () => {
      const bt = $('#b-salva-sospese'); bt.disabled = true;
      try { const k = await salvaSospese(); avviso(k ? `Salvate ${k} ${k === 1 ? 'modifica' : 'modifiche'}` : 'Nessuna modifica da salvare'); }
      catch (e) { if (!e.gestito && !e.manutenzione) { console.error(e); avviso('Salvataggio non riuscito: ' + e.message, true); } }
      finally { bt.disabled = false; }
      if (rottaCorrente() === 'tabella') ridisegnaTabella();
    };
    $('#b-annulla-sospese').onclick = async () => {
      const m = statoTabella.sospese.size; if (!m) return;
      if (!await conferma(`<h1>Annullare ${m === 1 ? 'la modifica' : `le ${m} modifiche`}?</h1><p>Le celle tornano ai valori salvati.</p>`, 'Annulla le modifiche', 'Indietro')) return;
      statoTabella.sospese.clear(); ridisegnaTabella();
    };
  }
  b.className = n ? 'barra-selezione barra-sospese' : 'nascosto';
  $('#sospese-testo').innerHTML = `<b>${n}</b> ${n === 1 ? 'modifica non salvata' : 'modifiche non salvate'}`;
}
// Salva tutte le modifiche in sospeso: un movimento per campo (rettifica per la quantità) e un solo salvataggio dei file.
// Se il salvataggio non riesce le modifiche restano in sospeso e si può riprovare.
async function salvaSospese() {
  const voci = [...statoTabella.sospese.values()];
  if (!voci.length) return 0;
  // l'allarme per ultimo, così se viene tolto la soglia si svuota dopo un'eventuale modifica
  voci.sort((x, y) => (x.k === 'allarme') - (y.k === 'allarme'));
  let n = 0;
  for (const { codice, k, v } of voci) {
    const a = trova(codice), c = campo(k); if (!a || !c) continue;
    if (k === 'quantita') {
      if (v === Number(a.quantita)) continue;
      const delta = v - Number(a.quantita);
      a.quantita = v; a.modificato = oggiISO();
      nuovoMovimento(a, { causale: 'Rettifica', quantita: delta, giacenzaDopo: v });
      n++;
    } else if (String(a[k] ?? '') !== String(v ?? '')) {
      nuovoMovimento(a, { causale: 'Modifica dati', campo: k, prima: valoreLeggibile(c, a[k]), dopo: valoreLeggibile(c, v), primaV: a[k] ?? null, dopoV: v });
      a[k] = v;
      if (k === 'allarme' && !v && a.soglia !== null && a.soglia !== undefined) {
        nuovoMovimento(a, { causale: 'Modifica dati', campo: 'soglia', prima: valoreLeggibile(campo('soglia'), a.soglia), dopo: '', primaV: a.soglia, dopoV: null });
        a.soglia = null;
      }
      a.modificato = oggiISO();
      n++;
    }
  }
  if (n) { await salvaInventario(); await salvaMovimenti(); }
  statoTabella.sospese.clear();
  aggiornaBarra();
  return n;
}
// Uscita dalla Tabella con modifiche non salvate (barra delle schermate, menu, Home, scheda articolo, tasto Indietro…)
async function uscitaDallaTabella() {
  if (!ciSonoSospese() || rottaCorrente() === 'tabella') return false;
  const destinazione = location.hash, n = statoTabella.sospese.size;
  apriCassetto(false);
  const r = await modale(`<h1>Modifiche non salvate</h1>
    <p>In Tabella ${n === 1 ? 'c\u2019è <b>1 modifica non salvata</b>' : `ci sono <b>${n} modifiche non salvate</b>`}.</p>
    <p>Vuoi ${n === 1 ? 'salvarla' : 'salvarle'} prima di uscire?</p>
    <div class="azioni"><button class="primario" data-esito="salva">Salva</button><button data-esito="scarta">Non salvare</button><button data-esito="resta">Resta qui</button></div>`);
  if (r === 'scarta') { statoTabella.sospese.clear(); return false; }
  history.replaceState(null, '', hashTabella); // si torna (senza ridisegnare) sulla Tabella
  if (r !== 'salva') return true;
  try {
    const k = await salvaSospese();
    avviso(`Salvate ${k} ${k === 1 ? 'modifica' : 'modifiche'}`);
  } catch (e) { if (!e.gestito && !e.manutenzione) { console.error(e); avviso('Salvataggio non riuscito: ' + e.message, true); } return true; }
  location.hash = destinazione;
  return true;
}
window.addEventListener('beforeunload', e => { if (ciSonoSospese()) { e.preventDefault(); e.returnValue = ''; } });

// mk1.4 (R-99): pezzi in "pz" sommati; ogni articolo con un'altra UM e quantità > 0 conta 1
function totalePezzi(inv) {
  let pz = 0, altri = 0;
  for (const a of inv) {
    const q = Number(a.quantita) || 0;
    if (q <= 0) continue;
    if (norm(a.um) === 'pz') pz += q; else altri++;
  }
  return { pz, altri, totale: pz + altri };
}
function mostraStatistiche() {
  const inv = attivi();
  const conCosto = inv.filter(a => a.costo !== null && a.costo !== undefined);
  const conValore = inv.filter(a => a.valore !== null && a.valore !== undefined);
  const costo = conCosto.reduce((t, a) => t + Number(a.costo) * Number(a.quantita), 0);
  const valore = conValore.reduce((t, a) => t + Number(a.valore) * Number(a.quantita), 0);
  const senza = (n, cosa) => n ? `<p class="nota">${n === 1 ? '1 articolo' : n + ' articoli'} senza ${cosa} non ${n === 1 ? 'è conteggiato' : 'sono conteggiati'}.</p>` : '';
  const pezzi = totalePezzi(inv);
  modale(`<h1>Statistiche</h1>
    <div class="statistiche">
      <span>Numero articoli</span><b id="st-articoli">${inv.length}</b>
      <span>Numero totale di pezzi</span><b id="st-pezzi">${fmtNum(pezzi.totale)}</b>
      <span>Costo acquisto complessivo</span><b id="st-costo">${fmtEuro(costo)}</b>
      <span>Valore complessivo</span><b id="st-valore">${fmtEuro(valore)}</b>
    </div>
    <p class="nota">Pezzi: ${fmtNum(pezzi.pz)} pz${pezzi.altri ? ` + ${pezzi.altri === 1 ? '1 articolo' : pezzi.altri + ' articoli'} con altra unità di misura (conta 1 ciascuno, se in giacenza)` : ''}.</p>
    <p class="nota">Costo e valore complessivi = somma di (prezzo unitario × quantità in giacenza) su tutto l'inventario.</p>
    ${senza(inv.length - conCosto.length, 'costo')}${senza(inv.length - conValore.length, 'valore')}
    <div class="azioni"><button class="primario" data-esito="ok">Chiudi</button></div>`);
}


// ---------------------------------------------------------------- Archivio articoli (admin)
// L'articolo resta nel file con archiviato = true: sparisce dall'inventario ma conserva codice e movimenti.
async function archiviaArticolo(a) {
  if (!a || !isAdmin()) return;
  const ok = await conferma(`<h1>Archiviare questo articolo?</h1>
    <p><b>${esc(a.codice)} · ${esc(a.marca)} - ${esc(a.modello)}</b><br>${esc(a.descrizione)}</p>
    ${Number(a.quantita) > 0 ? `<p class="avviso-scorta riquadro">Attenzione: ha ancora <b>${fmtNum(a.quantita)} ${esc(a.um)}</b> in magazzino.</p>` : ''}
    <p class="nota">Sparirà da ricerca, tabella e controllo inventario. Lo trovi in Impostazioni → Archivio, da dove puoi ripristinarlo. I movimenti restano nel registro.</p>`, 'Archivia');
  if (!ok) return;
  a.archiviato = true; a.archiviatoIl = adessoISO(); a.archiviatoDa = S.operatore || ''; a.modificato = oggiISO();
  nuovoMovimento(a, { causale: 'Archiviazione', quantita: 0, giacenzaDopo: a.quantita });
  await salvaInventario(); await salvaMovimenti();
  avviso(`Articolo ${a.codice} archiviato`);
  mostra();
}
async function ripristinaArticolo(a, apriScheda = false) {
  if (!a || !isAdmin()) return;
  if (!apriScheda && !await conferma(`<h1>Ripristinare ${esc(a.codice)}?</h1><p>${esc(a.marca)} - ${esc(a.modello)} tornerà nell'inventario con ${fmtNum(a.quantita)} ${esc(a.um)}.</p>`, 'Ripristina')) return;
  delete a.archiviato; delete a.archiviatoIl; delete a.archiviatoDa; a.modificato = oggiISO();
  nuovoMovimento(a, { causale: 'Ripristino', quantita: 0, giacenzaDopo: a.quantita });
  await salvaInventario(); await salvaMovimenti();
  avviso(`Articolo ${a.codice} ripristinato`);
  if (apriScheda || location.hash.startsWith('#/articolo/')) vai('#/articolo/' + a.codice); else mostra();
}

// ---------------------------------------------------------------- Annullamento di un movimento (admin)
// Il movimento viene cancellato dal registro e l'app applica l'operazione inversa.
// Una copia del movimento cancellato finisce nel file nascosto cancellati.json.
function motivoNonAnnullabile(m) {
  const a = trova(m.codice);
  if (!a) return 'Articolo non trovato';
  if (m.causale === 'Archiviazione' || m.causale === 'Ripristino') return 'Usa i pulsanti Archivia / Ripristina';
  if (a.archiviato) return 'Articolo archiviato: ripristinalo prima di annullare i suoi movimenti';
  if (m.causale === 'Modifica dati') {
    if (m.nonAnnullabile || m.campo === 'foto') return 'La sostituzione della foto non si può annullare';
    if (!('primaV' in m)) return 'Modifica fatta con una versione precedente dell\'app: non annullabile';
    if (String(a[m.campo] ?? '') !== String(m.dopoV ?? '')) return 'Il campo è stato modificato di nuovo dopo questo movimento';
    return '';
  }
  if (Number(a.quantita) - Number(m.quantita) < 0) return `Giacenza insufficiente: annullando si andrebbe sotto zero (${fmtNum(Number(a.quantita) - Number(m.quantita))})`;
  return '';
}

async function annullaMovimento(id) {
  const m = S.movimenti.find(x => x.id === id);
  if (!m) return;
  const motivo = motivoNonAnnullabile(m);
  if (motivo) return avviso(motivo, true);
  const a = trova(m.codice);
  let effetto;
  if (m.causale === 'Modifica dati') {
    const c = campo(m.campo);
    effetto = `<p>${esc(c ? c.l : m.campo)}: <b>${esc(valoreLeggibile(c, a[m.campo]))}</b> → <b>${esc(valoreLeggibile(c, m.primaV))}</b></p>`;
  } else {
    effetto = `<p>Giacenza di ${esc(a.codice)}: <b>${fmtNum(a.quantita)}</b> → <b>${fmtNum(Number(a.quantita) - Number(m.quantita))} ${esc(a.um)}</b></p>`;
  }
  const ok = await conferma(`<h1>Annullare questo movimento?</h1>
    <p><b>${esc(m.causale)}</b> del ${fmtData(m.data)}<br>${esc(m.codice)} · ${esc(m.descrizione)}
    ${m.causale !== 'Modifica dati' ? `<br>Quantità: ${m.quantita > 0 ? '+' : ''}${fmtNum(m.quantita)}` : ''}
    ${m.cliente ? `<br>Cliente: ${esc(m.cliente)}${m.lavoro ? ` – ${esc(m.lavoro)}` : ''}` : ''}<br>Operatore: ${esc(m.operatore)}</p>
    ${effetto}
    ${m.causale === 'Scarico commessa' && m.registrato ? '<p class="allarme">Questo scarico era già segnato come "Registrato": ricordati di correggerlo anche dove l\'avevi registrato.</p>' : ''}
    <p class="nota">Il movimento verrà cancellato dal registro.</p>`, 'Annulla il movimento', 'Indietro');
  if (!ok) return;
  if (m.causale === 'Modifica dati') {
    a[m.campo] = m.primaV;
  } else {
    a.quantita = Number(a.quantita) - Number(m.quantita);
    // ricalcola la giacenza dei movimenti successivi dello stesso articolo
    const i = S.movimenti.indexOf(m);
    for (const x of S.movimenti.slice(i + 1)) if (x.codice === m.codice && x.causale !== 'Modifica dati' && typeof x.giacenzaDopo === 'number') x.giacenzaDopo -= Number(m.quantita);
  }
  a.modificato = oggiISO();
  S.movimenti.splice(S.movimenti.indexOf(m), 1);
  await salvaInventario(); await salvaMovimenti(); await salvaCancellato(m);
  avviso('Movimento annullato');
  mostra();
}

// ---------------------------------------------------------------- Filtro date con stagioni (15 agosto – 14 agosto)
const PRIMA_STAGIONE = 1975;
function stagioni() {
  const oggi = new Date();
  const anno = (oggi.getMonth() > 7 || (oggi.getMonth() === 7 && oggi.getDate() >= 15)) ? oggi.getFullYear() : oggi.getFullYear() - 1;
  const r = [];
  for (let y = anno; y >= PRIMA_STAGIONE; y--) r.push({ nome: `Stagione ${y}-${String(y + 1).slice(2)}`, dal: `${y}-08-15`, al: `${y + 1}-08-14` });
  return r;
}
function campiDate(id, f) {
  const st = stagioni().find(x => x.dal === f.dal && x.al === f.al);
  return `<select id="${id}-stagione"><option value="">${f.dal || f.al ? 'Date personalizzate' : 'Tutte le date'}</option>${stagioni().map(x => `<option value="${x.dal}" ${st && st.dal === x.dal ? 'selected' : ''}>${x.nome}</option>`).join('')}</select>
    <label>Dal <input type="date" id="${id}-dal" value="${f.dal}"></label>
    <label>Al <input type="date" id="${id}-al" value="${f.al}"></label>`;
}
function collegaDate(id, f, aggiorna) {
  const sel = $(`#${id}-stagione`), dal = $(`#${id}-dal`), al = $(`#${id}-al`);
  sel.onchange = () => {
    const st = stagioni().find(x => x.dal === sel.value);
    f.dal = st ? st.dal : ''; f.al = st ? st.al : ''; dal.value = f.dal; al.value = f.al;
    sel.options[0].textContent = 'Tutte le date';
    aggiorna();
  };
  const manuale = () => {
    f.dal = dal.value; f.al = al.value;
    const st = stagioni().find(x => x.dal === f.dal && x.al === f.al);
    sel.value = st ? st.dal : ''; sel.options[0].textContent = f.dal || f.al ? 'Date personalizzate' : 'Tutte le date';
    aggiorna();
  };
  dal.onchange = manuale; al.onchange = manuale;
}
const nelPeriodo = (data, f) => (!f.dal || data.slice(0, 10) >= f.dal) && (!f.al || data.slice(0, 10) <= f.al);

// ---------------------------------------------------------------- 9. Registro movimenti
const filtriRegistro = { testo: '', causale: '', cliente: '', operatore: '', dal: '', al: '', ordine: 'data:-1' };
const ORDINI_REGISTRO = [['data:-1', 'Data (più recenti)'], ['data:1', 'Data (meno recenti)'], ['codice:1', 'Codice (crescente)'], ['codice:-1', 'Codice (decrescente)'],
  ['quantita:-1', 'Q.tà (dalla più alta)'], ['quantita:1', 'Q.tà (dalla più bassa)'], ['cliente:1', 'Cliente (A-Z)'], ['cliente:-1', 'Cliente (Z-A)'], ['operatore:1', 'Operatore (A-Z)'], ['operatore:-1', 'Operatore (Z-A)']];
ROTTE.registro = () => {
  const admin = isAdmin();
  const causali = ['Carico', 'Scarico commessa', 'Smaltimento', 'Rettifica', ...(admin ? MOVIMENTI_RISERVATI : [])];
  if (!causali.includes(filtriRegistro.causale)) filtriRegistro.causale = '';
  const visibili = S.movimenti.filter(m => movimentoVisibile(m, admin)); // mk1.4: R-96 e R-98
  const unici = valori => { const v = new Map(); for (const x of valori) if (x && !v.has(norm(x))) v.set(norm(x), x); return ordinaVoci([...v.values()]); };
  const clienti = unici([...(S.imp.liste.clienti || []), ...visibili.map(m => m.cliente)]).filter(c => admin || !clienteNascosto(c));
  const operatori = unici([...(S.imp.liste.operatori || []), ...visibili.map(m => m.operatore)]).filter(o => admin || !operatoreTecnico(o));
  if (!admin && clienteNascosto(filtriRegistro.cliente)) filtriRegistro.cliente = '';
  if (!admin && operatoreTecnico(filtriRegistro.operatore)) filtriRegistro.operatore = '';
  const opz = (voci, scelto) => voci.map(v => `<option ${norm(v) === norm(scelto) ? 'selected' : ''}>${esc(v)}</option>`).join('');
  $('#contenuto').innerHTML = `<h1>Registro movimenti</h1>
    <div class="filtri">
      <input id="r-testo" placeholder="Cerca articolo, cliente, lavoro…" value="${esc(filtriRegistro.testo)}">
      <select id="r-causale"><option value="">Tutte le causali</option>${causali.map(c => `<option ${c === filtriRegistro.causale ? 'selected' : ''}>${c}</option>`).join('')}</select>
      <select id="r-cliente"><option value="">Tutti i clienti</option>${opz(clienti, filtriRegistro.cliente)}</select>
      <select id="r-operatore"><option value="">Tutti gli operatori</option>${opz(operatori, filtriRegistro.operatore)}</select>
      ${campiDate('r', filtriRegistro)}
      <select id="r-ordine" aria-label="Ordina per">${ORDINI_REGISTRO.map(([v, t]) => `<option value="${v}" ${v === filtriRegistro.ordine ? 'selected' : ''}>Ordina: ${t}</option>`).join('')}</select>
      <button class="elimina-filtri" id="r-pulisci">Elimina filtri</button>
    </div>
    <div id="r-tab"></div>`;
  const aggiorna = () => {
    const t = norm(filtriRegistro.testo);
    const r = visibili.filter(m =>
      (!t || norm([m.codice, m.descrizione, m.cliente, m.lavoro, m.note, m.operatore].join(' ')).includes(t)) &&
      (!filtriRegistro.causale || m.causale === filtriRegistro.causale) &&
      (!filtriRegistro.cliente || norm(m.cliente) === norm(filtriRegistro.cliente)) &&
      (!filtriRegistro.operatore || norm(m.operatore) === norm(filtriRegistro.operatore)) &&
      nelPeriodo(m.data, filtriRegistro));
    const [k, verso] = filtriRegistro.ordine.split(':'); const v = Number(verso);
    r.sort((a, b) => {
      let x = a[k], y = b[k];
      if (k === 'quantita') { x = Math.abs(Number(x) || 0); y = Math.abs(Number(y) || 0); }
      else { x = String(x ?? '').toLowerCase(); y = String(y ?? '').toLowerCase(); }
      const c = x > y ? 1 : x < y ? -1 : 0;
      return c ? c * v : (a.data < b.data ? 1 : -1);
    });
    $('#r-tab').innerHTML = `<p class="nota">${r.length} movimenti</p>` + tabellaMovimenti(r, true, true);
    $$('[data-annulla]').forEach(b => b.onclick = () => annullaMovimento(b.dataset.annulla));
  };
  $('#r-testo').oninput = e => { filtriRegistro.testo = e.target.value; aggiorna(); };
  for (const k of ['causale', 'cliente', 'operatore', 'ordine']) $('#r-' + k).onchange = e => { filtriRegistro[k] = e.target.value; aggiorna(); };
  $('#r-pulisci').onclick = () => { Object.assign(filtriRegistro, { testo: '', causale: '', cliente: '', operatore: '', dal: '', al: '' }); ROTTE.registro(); };
  collegaDate('r', filtriRegistro, aggiorna);
  aggiorna();
};

// ---------------------------------------------------------------- 10. Da riordinare
ROTTE.riordino = () => {
  const admin = isAdmin();
  const r = daRiordinare().sort((a, b) => (Number(a.quantita) - Number(a.soglia)) - (Number(b.quantita) - Number(b.soglia)));
  $('#contenuto').innerHTML = `<h1>Da riacquistare</h1>
    <p class="nota">Articoli con quantità scesa al livello minimo impostato.</p>
    ${r.length ? `<div class="contenitore-tabella"><table id="tab-riordino"><thead><tr><th>Foto</th><th>Codice</th><th class="num">Q.tà</th>${admin ? '<th class="num">Soglia</th>' : ''}<th>Posizione</th><th>Articolo</th>${admin ? '<th class="num">Ultimo costo</th>' : ''}</tr></thead><tbody>
      ${r.map(a => { const art = [a.marca, a.modello, a.descrizione].map(esc).join(' - '); return `<tr class="${statoScorta(a)}"><td><img class="mini" data-foto="${esc(a.foto)}" alt=""></td><td><a href="#/articolo/${esc(a.codice)}">${esc(a.codice)}</a></td>
        <td class="num">${fmtNum(a.quantita)} ${esc(a.um)}</td>${admin ? `<td class="num">${fmtNum(a.soglia)}</td>` : ''}<td>${esc(a.posizione)}</td><td class="testo-lungo"><div title="${art}">${art}</div></td>${admin ? `<td class="num">${fmtEuro(a.costo)}</td>` : ''}</tr>`; }).join('')}
      </tbody></table></div>` : '<p class="vuoto">Nessun articolo da riacquistare</p>'}`;
  caricaImmagini();
  if ($('#tab-riordino')) $('#tab-riordino').onclick = e => { const img = e.target.closest('img.mini'); if (img && img.dataset.foto) ingrandisciFoto(img.dataset.foto); };
};

// Nome dell'articolo nelle tabelle dei movimenti: Codice - Marca - Modello - Descrizione
function nomeArticolo(m) {
  const a = trova(m.codice);
  const testo = a ? [a.marca, a.modello, a.descrizione].map(esc).join(' - ') : esc(m.descrizione);
  return `<a href="#/articolo/${esc(m.codice)}">${esc(m.codice)}</a> - ${testo}${a && a.archiviato ? ' <span class="etichetta-archivio">(archiviato)</span>' : ''}`;
}
// Costo e valore unitari al momento dello scarico (per i movimenti vecchi: quelli attuali dell'articolo)
const prezzoScarico = (m, k) => { const u = m[k + 'Unit'] !== undefined ? m[k + 'Unit'] : (trova(m.codice) || {})[k]; return u === null || u === undefined ? null : Number(u) * Math.abs(Number(m.quantita)); };

// ---------------------------------------------------------------- 11. Scarico commesse (admin)
let filtroScarichi = 'da';
const filtriScarichi = { dal: '', al: '' };
ROTTE.scarichi = () => {
  if (!soloAdmin()) return;
  const tutti = S.movimenti.filter(m => m.causale === 'Scarico commessa').slice().reverse();
  const r = tutti.filter(m => (filtroScarichi === 'tutti' || (filtroScarichi === 'da' ? !m.registrato : m.registrato)) && nelPeriodo(m.data, filtriScarichi));
  const nDa = tutti.filter(m => !m.registrato).length;
  $('#contenuto').innerHTML = `<h1>Scarico commesse</h1>
    <p class="nota">Spunta "Registrato" quando lo scarico è stato riportato dove serve. ${nDa} scarichi da registrare.</p>
    <div class="segmenti">${[['da', 'Da registrare'], ['si', 'Registrati'], ['tutti', 'Tutti']].map(([k, t]) => `<button data-filtro-sc="${k}" class="${filtroScarichi === k ? 'attivo' : ''}">${t}</button>`).join('')}</div>
    <div class="filtri">${campiDate('s', filtriScarichi)}<button class="elimina-filtri" id="s-pulisci">Elimina filtri</button></div>
    ${r.length ? `<div class="contenitore-tabella"><table id="tab-scarichi"><thead><tr><th class="spunta">Registrato</th><th>Foto</th><th>Data</th><th class="num">Q.tà</th><th>Articolo</th><th>Cliente</th><th>Lavoro</th><th>Note</th><th>Operatore</th><th class="num">Costo acquisto totale</th><th class="num">Valore totale</th><th>Registrato il</th></tr></thead><tbody>
      ${r.map(m => `<tr><td class="spunta"><input type="checkbox" data-registra="${esc(m.id)}" ${m.registrato ? 'checked' : ''} aria-label="Registrato"></td>
        <td><img class="mini" data-foto="${esc((trova(m.codice) || {}).foto || '')}" alt=""></td>
        <td>${fmtData(m.data)}</td><td class="num">${fmtNum(-m.quantita)}</td>
        <td class="testo-lungo"><div>${nomeArticolo(m)}</div></td>
        <td>${esc(m.cliente)}</td><td>${esc(m.lavoro)}</td><td>${esc(m.note)}</td><td>${esc(m.operatore)}</td>
        <td class="num">${fmtEuro(prezzoScarico(m, 'costo'))}</td><td class="num">${fmtEuro(prezzoScarico(m, 'valore'))}</td><td>${fmtData(m.registratoIl)}</td></tr>`).join('')}
    </tbody></table></div>` : `<p class="vuoto">${filtroScarichi === 'da' ? 'Nessuno scarico da registrare' : 'Nessuno scarico'}</p>`}`;
  caricaImmagini();
  if ($('#tab-scarichi')) $('#tab-scarichi').addEventListener('click', e => { const img = e.target.closest('img.mini'); if (img && img.dataset.foto) ingrandisciFoto(img.dataset.foto); });
  $('#s-pulisci').onclick = () => { filtroScarichi = 'da'; filtriScarichi.dal = ''; filtriScarichi.al = ''; ROTTE.scarichi(); };
  $$('[data-filtro-sc]').forEach(b => b.onclick = () => { filtroScarichi = b.dataset.filtroSc; ROTTE.scarichi(); });
  collegaDate('s', filtriScarichi, () => ROTTE.scarichi());
  $$('[data-registra]').forEach(cb => cb.onchange = async () => {
    const m = S.movimenti.find(x => x.id === cb.dataset.registra);
    m.registrato = cb.checked; m.registratoIl = cb.checked ? adessoISO() : null;
    try { await salvaMovimenti(); avviso(cb.checked ? 'Segnato come registrato' : 'Segnato come da registrare'); }
    catch (e) { avviso('Errore nel salvataggio: ' + e.message, true); }
    aggiornaBarra(); setTimeout(() => { if (location.hash === '#/scarichi') ROTTE.scarichi(); }, 400);
  });
};

// ---------------------------------------------------------------- Impostazioni
ROTTE.impostazioni = () => {
  const admin = isAdmin();
  $('#contenuto').innerHTML = `<h1>Impostazioni</h1>
    <div class="riquadro"><b>Operatore:</b> ${esc(S.operatore)} <div class="azioni"><button id="i-op">Cambia operatore</button></div></div>
    <div class="riquadro"><b>Modalità admin:</b> ${admin ? 'attiva' : 'non attiva'}
      <div class="azioni">${admin ? '<button id="i-esci">Esci da admin</button><button id="i-pw">Cambia password</button>' : '<button class="primario" id="i-entra">Entra come admin</button>'}</div></div>
    ${admin ? `<div class="riquadro"><b>Stato dell'app</b>
      <div class="stato-app" style="margin-top:10px">
        <button class="interruttore ${appSospesa() ? '' : 'acceso'}" id="i-attiva" role="switch" aria-checked="${!appSospesa()}" aria-label="App attiva"></button>
        <span class="spia ${appSospesa() ? 'sospesa' : 'attiva'}">${appSospesa() ? 'In manutenzione' : 'In funzione'}</span></div>
      <p class="nota">${appSospesa() ? 'Gli operatori vedono la schermata "App in manutenzione" e non possono consultare né modificare nulla.' : 'App attiva: tutti gli operatori possono usarla.'}</p></div>` : ''}
    ${admin ? `<div class="riquadro"><b>Export</b><p class="nota">Excel con inventario (prezzi inclusi), da riacquistare, scarico commesse, movimenti e archivio.</p>
      <div class="azioni"><button id="i-export">Esporta in Excel</button></div></div>` : ''}
    ${admin ? `<div class="riquadro"><b>Articoli archiviati</b> <span class="nota">(${S.articoli.filter(a => a.archiviato).length})</span>
      <div class="azioni"><button id="i-archiviati">Articoli archiviati</button></div></div>
    <div class="riquadro"><b>Menu a tendina</b> <span class="nota">(${ORDINE_LISTE.map(k => NOMI_LISTE[k]).join(', ')})</span>
      <div class="azioni"><button id="i-liste">Modifica menu a tendina</button></div></div>` : ''}
    ${admin ? `<div class="riquadro"><b>Legenda posizioni</b>
      <ul class="lista-voci">${Object.keys(S.imp.legendaPosizioni || {}).sort((a, b) => a.localeCompare(b, 'it')).map(k => `<li><span><b>${esc(k)}</b> = ${esc(S.imp.legendaPosizioni[k])}</span><button data-leg-modifica="${esc(k)}">Modifica</button><button class="pericolo" data-leg-elimina="${esc(k)}">Elimina</button></li>`).join('')}</ul>
      <div class="aggiungi"><input id="leg-sigla" placeholder="Sigla (es. UT)" style="max-width:120px"><input id="leg-testo" placeholder="Significato (es. Ufficio Tecnico)"><button id="leg-aggiungi">Aggiungi</button></div></div>` : ''}
    <div class="riquadro"><b>Account e dati</b>
      ${archivio === ArchivioSharePoint
        ? `<p>Account: <b>${esc((Accesso.account && (Accesso.account.username || Accesso.account.name)) || '')}</b><br>Cartella SharePoint: <b>${esc(archivio.cartella.nome)}</b> <span class="nota">(formato dati v${FORMATO_DATI})</span></p>
           <div class="azioni"><button id="i-cartella">Collega un'altra cartella</button><button id="i-logout">Esci dall'account</button></div>`
        : `<p>Modalità sviluppo – cartella del PC${archivio.dir ? ` "${esc(archivio.dir.name)}"` : ''} <span class="nota">(formato dati v${FORMATO_DATI})</span></p>
           <div class="azioni"><button id="i-archivio">Cambia cartella</button></div>`}</div>`;
  if ($('#i-archiviati')) $('#i-archiviati').onclick = finestraArchiviati;
  if ($('#i-liste')) $('#i-liste').onclick = finestraListe;
  const salvaLegenda = async () => { await salvaImpostazioni(); mostra(); };
  if ($('#leg-aggiungi')) $('#leg-aggiungi').onclick = async () => {
    const k = $('#leg-sigla').value.trim().toUpperCase(), t = $('#leg-testo').value.trim();
    if (!k || !t) return avviso('Scrivi la sigla e il significato', true);
    S.imp.legendaPosizioni = S.imp.legendaPosizioni || {};
    if (S.imp.legendaPosizioni[k] !== undefined) return avviso(`La sigla ${k} esiste già: usa Modifica`, true);
    S.imp.legendaPosizioni[k] = t; avviso('Sigla aggiunta'); await salvaLegenda();
  };
  $$('[data-leg-elimina]').forEach(b => b.onclick = async () => {
    const k = b.dataset.legElimina;
    if (!await conferma(`<h1>Eliminare la sigla ${esc(k)}?</h1>`, 'Elimina')) return;
    delete S.imp.legendaPosizioni[k]; avviso('Sigla eliminata'); await salvaLegenda();
  });
  $$('[data-leg-modifica]').forEach(b => b.onclick = async () => {
    const k = b.dataset.legModifica;
    const r = await modale(`<h1>Modifica sigla</h1><label>Sigla</label><input id="leg-k" value="${esc(k)}"><label>Significato</label><input id="leg-t" value="${esc(S.imp.legendaPosizioni[k])}">
      <div class="azioni"><button class="primario" data-esito="ok">Salva</button><button data-esito="no">Annulla</button></div>`);
    const nk = $('#leg-k').value.trim().toUpperCase(), nt = $('#leg-t').value.trim();
    if (r !== 'ok' || !nk || !nt) return;
    if (nk !== k && S.imp.legendaPosizioni[nk] !== undefined) return avviso(`La sigla ${nk} esiste già`, true);
    delete S.imp.legendaPosizioni[k]; S.imp.legendaPosizioni[nk] = nt; avviso('Sigla modificata'); await salvaLegenda();
  });
  $('#i-op').onclick = () => scegliOperatore(false).then(mostra);
  if ($('#i-entra')) $('#i-entra').onclick = async () => { if (await entraAdmin()) mostra(); };
  if ($('#i-esci')) $('#i-esci').onclick = () => { esciAdmin(); vai('#/home'); };
  if ($('#i-pw')) $('#i-pw').onclick = cambiaPassword;
  if ($('#i-export')) $('#i-export').onclick = esportaExcel;
  if ($('#i-attiva')) $('#i-attiva').onclick = async () => {
    const sospendi = !appSospesa();
    const ok = await conferma(sospendi
      ? '<h1>Sospendere l\'app?</h1><p>Gli operatori vedranno "App in manutenzione" e non potranno consultare né modificare nulla, anche chi ha già l\'app aperta. Tu potrai continuare a usarla in modalità admin.</p>'
      : '<h1>Riattivare l\'app?</h1><p>Tutti gli operatori potranno di nuovo usarla.</p>', sospendi ? 'Sospendi' : 'Riattiva');
    if (!ok) return;
    S.imp.appAttiva = !sospendi; await salvaImpostazioni();
    avviso(sospendi ? 'App sospesa' : 'App riattivata'); mostra();
  };
  if ($('#i-archivio')) $('#i-archivio').onclick = () => { location.hash = ''; location.reload(); };
  if ($('#i-cartella')) $('#i-cartella').onclick = async () => {
    if (!await conferma('<h1>Collegare un\'altra cartella?</h1><p>Su questo dispositivo dovrai incollare di nuovo il link della cartella SharePoint.</p>', 'Continua')) return;
    localStorage.removeItem('magam.cartella'); location.hash = ''; location.reload();
  };
  if ($('#i-logout')) $('#i-logout').onclick = async () => {
    if (!await conferma('<h1>Uscire dall\'account?</h1><p>Per usare di nuovo l\'app su questo dispositivo servirà l\'accesso Microsoft e il link della cartella.</p>', 'Esci')) return;
    Accesso.esci();
  };
};

// ---------------------------------------------------------------- Finestre di Impostazioni (admin)
// Pannello grande sopra la pagina; le conferme (#modale) si aprono sopra di esso.
function apriFinestra(titolo, disegna) {
  chiudiFinestra();
  const f = document.createElement('div');
  f.id = 'finestra';
  f.innerHTML = `<div class="pannello"><div class="pannello-testa"><h1>${esc(titolo)}</h1><button class="chiudi" id="f-chiudi" aria-label="Chiudi">Chiudi</button></div><div class="pannello-corpo"></div></div>`;
  document.body.appendChild(f);
  const corpo = f.querySelector('.pannello-corpo');
  const ridisegna = () => { if (document.body.contains(f)) { const y = corpo.scrollTop; disegna(corpo, ridisegna); corpo.scrollTop = y; } };
  f.querySelector('#f-chiudi').onclick = () => { chiudiFinestra(); mostra(); };
  f.addEventListener('click', e => { if (e.target === f) { chiudiFinestra(); mostra(); } });
  ridisegna();
}
function chiudiFinestra() { const f = $('#finestra'); if (f) f.remove(); }
window.addEventListener('hashchange', chiudiFinestra);

function finestraArchiviati() {
  apriFinestra('Articoli archiviati', (box, ridisegna) => {
    const arch = S.articoli.filter(a => a.archiviato).sort((a, b) => a.codice.localeCompare(b.codice));
    box.innerHTML = arch.length ? `<p class="nota">${arch.length} articoli archiviati. Clic sul codice per aprire la scheda.</p><div class="contenitore-tabella"><table id="tab-archivio"><thead><tr><th>Foto</th><th>Codice</th><th>Articolo</th><th class="num">Q.tà</th><th>Archiviato il</th><th>Da</th><th></th></tr></thead><tbody>
        ${arch.map(a => `<tr><td><img class="mini" data-foto="${esc(a.foto)}" alt=""></td><td><a href="#/articolo/${esc(a.codice)}">${esc(a.codice)}</a></td><td class="testo-lungo"><div>${[a.marca, a.modello, a.descrizione].map(esc).join(' - ')}</div></td>
          <td class="num">${fmtNum(a.quantita)} ${esc(a.um)}</td><td>${fmtGiorno(a.archiviatoIl)}</td><td>${esc(a.archiviatoDa || '')}</td><td><button class="piccolo" data-ripristina="${esc(a.codice)}">Ripristina</button></td></tr>`).join('')}
      </tbody></table></div>` : '<p class="nota">Nessun articolo archiviato.</p>';
    caricaImmagini();
    const t = box.querySelector('#tab-archivio');
    if (t) t.onclick = async e => {
      const b = e.target.closest('[data-ripristina]'); if (b) { await ripristinaArticolo(trova(b.dataset.ripristina)); return ridisegna(); }
      const img = e.target.closest('img.mini'); if (img && img.dataset.foto) ingrandisciFoto(img.dataset.foto);
    };
  });
}

function finestraListe() {
  apriFinestra('Modifica menu a tendina', (box, ridisegna) => {
    // mk1.4 (R-98): per i clienti, spunta "visibile a tutti" (senza spunta: solo admin)
    const voce = (k, v, i) => {
      const nascosto = k === 'clienti' && clienteNascosto(v);
      const spunta = k === 'clienti' ? `<input type="checkbox" class="spunta-visibile" data-visibile="${i}" ${nascosto ? '' : 'checked'} aria-label="${esc(v)} visibile a tutti" title="Visibile a tutti">` : '';
      return `<li class="${nascosto ? 'solo-admin' : ''}">${spunta}<span>${esc(v)}${nascosto ? ' <span class="tag-admin">ADMIN</span>' : ''}</span><button data-rinomina="${k}" data-i="${i}">Rinomina</button><button class="pericolo" data-elimina="${k}" data-i="${i}">Elimina</button></li>`;
    };
    box.innerHTML = `${ORDINE_LISTE.map(k => `<div class="riquadro"><b>${NOMI_LISTE[k]}</b>
      ${k === 'clienti' ? '<p class="nota">✓ = visibile a tutti. Senza spunta il cliente si vede <b>solo in modalità admin</b> (scarichi, filtri e Registro).</p>' : ''}
      <ul class="lista-voci${k === 'clienti' ? ' con-spunta' : ''}">${(S.imp.liste[k] || []).map((v, i) => voce(k, v, i)).join('')}</ul>
      <div class="aggiungi"><input data-nuova="${k}" placeholder="Nuova voce"><button data-aggiungi="${k}">Aggiungi</button></div></div>`).join('')}`;
  $$('#finestra [data-visibile]').forEach(cb => cb.onchange = async () => {
    const v = S.imp.liste.clienti[Number(cb.dataset.visibile)];
    const n = (S.imp.clientiNascosti || []).filter(x => x !== v);
    if (!cb.checked) n.push(v);
    S.imp.clientiNascosti = n;
    await salvaImpostazioni(); avviso(cb.checked ? `"${v}" visibile a tutti` : `"${v}" visibile solo all'admin`); ridisegna();
  });
  $$('#finestra [data-aggiungi]').forEach(b => b.onclick = async () => {
    const k = b.dataset.aggiungi, inp = $(`#finestra [data-nuova="${k}"]`), v = inp.value.trim();
    if (!v) return;
    if (S.imp.liste[k].some(x => norm(x) === norm(v))) return avviso('Voce già presente', true);
    S.imp.liste[k].push(v); await salvaImpostazioni(); avviso('Voce aggiunta'); ridisegna();
  });
  $$('#finestra [data-rinomina]').forEach(b => b.onclick = async () => {
    const k = b.dataset.rinomina, i = Number(b.dataset.i), vecchio = S.imp.liste[k][i];
    const r = await modale(`<h1>Rinomina voce</h1><label>${NOMI_LISTE[k]}</label><input id="nuovo-nome" value="${esc(vecchio)}">
      <p class="nota">${{ operatori: 'Tutti i movimenti di questo operatore verranno aggiornati.', clienti: 'Tutti gli scarichi di questo cliente verranno aggiornati.' }[k] || 'Tutti gli articoli che usano questa voce verranno aggiornati.'}</p>
      <div class="azioni"><button class="primario" data-esito="ok">Rinomina</button><button data-esito="no">Annulla</button></div>`);
    const nuovo = $('#nuovo-nome').value.trim();
    if (r !== 'ok' || !nuovo || nuovo === vecchio) return;
    if (S.imp.liste[k].some((x, j) => j !== i && norm(x) === norm(nuovo))) return avviso('Voce già presente', true);
    S.imp.liste[k][i] = nuovo;
    let n = 0, nm = 0;
    if (k === 'clienti') {
      for (const m of S.movimenti) if (m.cliente === vecchio) { m.cliente = nuovo; nm++; }
      if (S.imp.clientiNascosti) S.imp.clientiNascosti = S.imp.clientiNascosti.map(x => x === vecchio ? nuovo : x); // R-98
    }
    else if (k === 'operatori') {
      for (const m of S.movimenti) if (m.operatore === vecchio) { m.operatore = nuovo; nm++; }
      if (S.operatore === vecchio) { S.operatore = nuovo; sessionStorage.setItem('magazzino.operatore', nuovo); }
      // R-101: il carrello segue l'operatore rinominato
      await salvaCarrelloInCorso;
      const f = await leggiCarrelli();
      if (f && f.carrelli && f.carrelli[vecchio]) { f.carrelli[nuovo] = f.carrelli[vecchio]; delete f.carrelli[vecchio]; try { await archivio.scriviJSON(FILE_CARRELLI, f); } catch (e) { console.error(e); } }
      if (carrello.op === vecchio) carrello.op = nuovo;
    }
    else for (const a of S.articoli) if (a[k] === vecchio) { a[k] = nuovo; n++; }
    await salvaImpostazioni(); if (n) await salvaInventario(); if (nm) await salvaMovimenti();
    avviso(`Voce rinominata${n ? `, ${n} articoli aggiornati` : ''}${nm ? `, ${nm} movimenti aggiornati` : ''}`); ridisegna();
  });
  $$('#finestra [data-elimina]').forEach(b => b.onclick = async () => {
    const k = b.dataset.elimina, i = Number(b.dataset.i), v = S.imp.liste[k][i];
    const usati = k === 'operatori' ? 0 : k === 'clienti' ? S.movimenti.filter(m => m.cliente === v).length : S.articoli.filter(a => a[k] === v).length;
    if (usati) return avviso(`"${v}" è usata da ${usati} ${k === 'clienti' ? 'scarichi' : 'articoli'}: non si può eliminare`, true);
    if (k === 'operatori' && S.imp.liste.operatori.length === 1) return avviso('Serve almeno un operatore', true);
    if (!await conferma(`<h1>Eliminare "${esc(v)}"?</h1>`, 'Elimina')) return;
    S.imp.liste[k].splice(i, 1);
    if (k === 'clienti' && S.imp.clientiNascosti) S.imp.clientiNascosti = S.imp.clientiNascosti.filter(x => x !== v); // R-98
    await salvaImpostazioni(); avviso('Voce eliminata'); ridisegna();
  });
  });
}

async function cambiaPassword() {
  const r = await modale(`<h1>Cambia password admin</h1>
    <label>Password attuale</label><input type="password" id="pw0">
    <label>Nuova password</label><input type="password" id="pw1"><label>Ripeti la nuova password</label><input type="password" id="pw2">
    <div class="azioni"><button class="primario" data-esito="ok">Salva</button><button data-esito="no">Annulla</button></div>`);
  if (r !== 'ok') return;
  const p0 = $('#pw0').value, p1 = $('#pw1').value, p2 = $('#pw2').value;
  if (impronta(p0, S.imp.admin.sale, S.imp.admin.iterazioni) !== S.imp.admin.impronta) return avviso('Password attuale errata', true);
  if (p1.length < 4) return avviso('La password deve avere almeno 4 caratteri', true);
  if (p1 !== p2) return avviso('Le due password non coincidono', true);
  await impostaPassword(p1); avviso('Password cambiata');
}

// ---------------------------------------------------------------- Export Excel
async function blobInBase64(blob) {
  const buf = new Uint8Array(await blob.arrayBuffer()); let s = '';
  for (let i = 0; i < buf.length; i += 0x8000) s += String.fromCharCode.apply(null, buf.subarray(i, i + 0x8000));
  return btoa(s);
}

async function esportaExcel() {
  if (!isAdmin()) return avviso("L'export in Excel è riservato alla modalità admin", true);
  if (typeof ExcelJS === 'undefined') return avviso('Libreria Excel non caricata', true);
  avviso('Preparo il file Excel…');
  const admin = isAdmin();
  const wb = new ExcelJS.Workbook();
  wb.creator = 'Magazzino';
  const EURO = '"€" #,##0.00';
  const intesta = ws => {
    ws.getRow(1).font = { bold: true }; ws.getRow(1).fill = { type: 'pattern', pattern: 'solid', fgColor: { argb: 'FFEEF2F7' } };
    ws.views = [{ state: 'frozen', ySplit: 1 }];
    ws.autoFilter = { from: { row: 1, column: 1 }, to: { row: 1, column: ws.columnCount } };
  };

  // Inventario e Archivio: stesse colonne (l'archivio ha anche la data di archiviazione)
  const lettera = n => { let s = ''; while (n > 0) { const m = (n - 1) % 26; s = String.fromCharCode(65 + m) + s; n = Math.floor((n - 1) / 26); } return s; };
  async function foglioArticoli(nome, lista, conArchivio) {
    const ws = wb.addWorksheet(nome);
    const col = [
      ['Codice', 'codice', 9], ['Q.tà', 'quantita', 7], ['UM', 'um', 6], ['Marca', 'marca', 20], ['Modello', 'modello', 20],
      ['Descrizione', 'descrizione', 28], ['Dimensioni', 'dimensioni', 12], ['Stato', 'stato', 10], ['Varie', 'varie', 22], ['Data produzione', 'dataProduzione', 12], ['Provenienza', 'provenienza', 14],
      ['Posizione', 'posizione', 11], ['Costo acquisto', 'costo', 14], ['Valore', 'valore', 14], ['Categoria', 'categoria', 20],
      ['Foto', 'foto', 12], ['Vend', 'vendibile', 7], ['Pubblicato', 'pubblicato', 14], ['Allarme scorta', 'allarme', 9], ['Soglia minima', 'soglia', 9],
      ['Totale costo', '_tc', 14], ['Totale valore', '_tv', 14], ['Aggiunto', 'creato', 11],
      ...(conArchivio ? [['Archiviato il', 'archiviatoIl', 12]] : []),
    ];
    ws.columns = col.map(([header, key, width]) => ({ header, key, width }));
    const idx = k => col.findIndex(c => c[1] === k) + 1;
    const ordinati = lista.slice().sort((x, y) => x.codice.localeCompare(y.codice));
    for (let i = 0; i < ordinati.length; i++) {
      const a = ordinati[i], r = i + 2;
      const riga = ws.addRow(Object.assign({}, a, { vendibile: a.vendibile ? 'Sì' : 'No', allarme: a.allarme ? 'Sì' : 'No', foto: '', creato: fmtGiorno(a.creato), archiviatoIl: fmtGiorno(a.archiviatoIl) }));
      riga.height = 40;
      riga.getCell('_tc').value = { formula: `IF(${lettera(idx('costo'))}${r}="","",${lettera(idx('costo'))}${r}*${lettera(idx('quantita'))}${r})` };
      riga.getCell('_tv').value = { formula: `IF(${lettera(idx('valore'))}${r}="","",${lettera(idx('valore'))}${r}*${lettera(idx('quantita'))}${r})` };
      if (a.foto) {
        const blob = await archivio.leggiFile('foto/miniature/' + a.foto);
        if (blob) {
          const id = wb.addImage({ base64: await blobInBase64(blob), extension: 'jpeg' });
          ws.addImage(id, { tl: { col: idx('foto') - 1 + 0.05, row: r - 1 + 0.05 }, ext: { width: 75, height: 50 }, editAs: 'oneCell' });
        }
      }
    }
    for (const k of ['costo', 'valore', '_tc', '_tv']) ws.getColumn(k).numFmt = EURO;
    ws.eachRow(r => r.alignment = { vertical: 'middle', wrapText: true });
    intesta(ws);
  }
  await foglioArticoli('Inventario', attivi(), false);

  // Da riacquistare
  const rio = wb.addWorksheet('Da riacquistare');
  rio.columns = [['Codice', 9], ['Q.tà', 8], ['UM', 6], ['Soglia', 8], ['Posizione', 11], ['Articolo', 50], ['Ultimo costo', 14]].map(([header, width]) => ({ header, width }));
  for (const a of daRiordinare()) rio.addRow([a.codice, a.quantita, a.um, a.soglia, a.posizione, [a.marca, a.modello, a.descrizione].join(' - '), a.costo]);
  rio.getColumn(7).numFmt = EURO;
  intesta(rio);

  // Scarico commesse
  const sca = wb.addWorksheet('Scarico commesse');
  sca.columns = [['Registrato', 11], ['Foto', 11], ['Data', 17], ['Q.tà', 8], ['Codice', 9], ['Articolo', 45], ['Cliente', 22], ['Lavoro', 30], ['Note', 25], ['Operatore', 14], ['Costo acquisto totale', 16], ['Valore totale', 14], ['Registrato il', 17]].map(([header, width]) => ({ header, width }));
  let rSca = 1;
  for (const m of S.movimenti.filter(m => m.causale === 'Scarico commessa').slice().reverse()) {
    const a = trova(m.codice); rSca++;
    const riga = sca.addRow([m.registrato ? 'Sì' : 'No', '', fmtData(m.data), -m.quantita, m.codice, a ? [a.marca, a.modello, a.descrizione].join(' - ') : m.descrizione, m.cliente, m.lavoro, m.note, m.operatore, prezzoScarico(m, 'costo'), prezzoScarico(m, 'valore'), fmtData(m.registratoIl)]);
    riga.height = 40;
    if (a && a.foto) {
      const blob = await archivio.leggiFile('foto/miniature/' + a.foto);
      if (blob) sca.addImage(wb.addImage({ base64: await blobInBase64(blob), extension: 'jpeg' }), { tl: { col: 1 + 0.05, row: rSca - 1 + 0.05 }, ext: { width: 75, height: 50 }, editAs: 'oneCell' });
    }
  }
  sca.getColumn(11).numFmt = EURO; sca.getColumn(12).numFmt = EURO;
  intesta(sca);

  // Movimenti
  const mov = wb.addWorksheet('Movimenti');
  mov.columns = [['Data', 17], ['Codice', 9], ['Descrizione', 40], ['Causale', 16], ['Quantità', 10], ['Giacenza dopo', 12], ['Cliente', 20], ['Lavoro', 25], ['Campo modificato', 16], ['Prima', 18], ['Dopo', 18], ['Note', 25], ['Operatore', 14]].map(([header, width]) => ({ header, width }));
  for (const m of S.movimenti.slice().reverse()) {
    const riservato = !admin && ['costo', 'valore'].includes(m.campo);
    mov.addRow([fmtData(m.data), m.codice, m.descrizione, m.causale, m.causale === 'Modifica dati' ? null : m.quantita, m.causale === 'Modifica dati' ? null : m.giacenzaDopo,
      m.cliente, m.lavoro, m.campo ? (campo(m.campo) ? campo(m.campo).l : m.campo) : '', riservato ? '(riservato)' : (m.prima ?? ''), riservato ? '(riservato)' : (m.dopo ?? ''), m.note, m.operatore]);
  }
  intesta(mov);

  await foglioArticoli('Archivio', S.articoli.filter(a => a.archiviato), true);

  const buf = await wb.xlsx.writeBuffer();
  const blob = new Blob([buf], { type: 'application/vnd.openxmlformats-officedocument.spreadsheetml.sheet' });
  const a = document.createElement('a');
  a.href = URL.createObjectURL(blob); a.download = `Inventario_${oggiISO()}${admin ? '' : '_senza_prezzi'}.xlsx`;
  document.body.appendChild(a); a.click(); a.remove();
  setTimeout(() => URL.revokeObjectURL(a.href), 10000);
  avviso('File Excel scaricato');
}

// ---------------------------------------------------------------- Avvio
// Solo per sviluppo e test (indirizzo con ?sviluppo): dati in una cartella del PC
async function schermataAvvio() {
  $('#menu').innerHTML = '';
  const puoCartella = 'showDirectoryPicker' in window;
  let salvata = null;
  try { salvata = await IDB.get('sistema', 'cartella'); } catch (e) { /* ignorato */ }
  $('#contenuto').innerHTML = `<div class="avvio"><div class="riquadro">
    <h1>Modalità sviluppo</h1><p class="nota">Magazzino digitale · versione ${VERSIONE_APP}</p>
    <p>I dati vengono letti e scritti in una cartella del PC (Chrome o Edge).</p>
    ${puoCartella ? `<div class="azioni">${salvata ? `<button class="primario" id="a-riapri">Riapri la cartella "${esc(salvata.name)}"</button>` : ''}
      <button ${salvata ? '' : 'class="primario"'} id="a-cartella">Scegli la cartella dati…</button></div>`
      : '<p class="nota">Questo browser non permette di usare una cartella (serve Chrome o Edge sul computer).</p>'}
  </div></div>`;
  const usaCartella = async dir => {
    if ((await dir.queryPermission({ mode: 'readwrite' })) !== 'granted' && (await dir.requestPermission({ mode: 'readwrite' })) !== 'granted')
      throw new Error('Permesso di scrittura sulla cartella non concesso');
    ArchivioCartella.dir = dir; archivio = ArchivioCartella;
    try { await caricaTutto(); } catch (e) { archivio = null; throw e; }
    try { await IDB.put('sistema', 'cartella', dir); } catch (e) { /* ignorato */ }
  };
  const prova = fn => async () => { try { await fn(); await dopoAvvio(); } catch (e) { console.error(e); avviso(e.message, true); } };
  if ($('#a-riapri')) $('#a-riapri').onclick = prova(() => usaCartella(salvata));
  if ($('#a-cartella')) $('#a-cartella').onclick = prova(async () => usaCartella(await window.showDirectoryPicker({ id: 'magazzino-dati', mode: 'readwrite' })));
}

// Uso normale: accesso Microsoft, poi la cartella SharePoint (indicata una volta per dispositivo)
async function avvioMicrosoft() {
  $('#menu').innerHTML = '';
  let account;
  try { account = await Accesso.inizia(); }
  catch (e) { console.error(e); $('#contenuto').innerHTML = `<div class="accesso"><div class="riquadro"><h1>Accesso non disponibile</h1><p>${esc(e.message)}</p><div class="azioni"><button class="primario" onclick="location.reload()">Riprova</button></div></div></div>`; return; }
  if (!account) {
    $('#contenuto').innerHTML = `<div class="accesso"><div class="riquadro"><h1>Magazzino digitale</h1>
      <p>Accedi con il tuo account Microsoft di lavoro.</p>
      <div class="azioni" style="justify-content:center"><button class="primario" id="a-accedi">Accedi con Microsoft</button></div>
      <p class="nota">Versione ${VERSIONE_APP}</p></div></div>`;
    $('#a-accedi').onclick = () => Accesso.accedi().catch(e => avviso(e.message, true));
    return;
  }
  let salvata = null;
  try { salvata = JSON.parse(localStorage.getItem('magam.cartella') || 'null'); } catch (e) { /* ignorato */ }
  if (!salvata) return schermataCartella(account);
  ArchivioSharePoint.cartella = salvata; archivio = ArchivioSharePoint;
  try { await caricaTutto(); }
  catch (e) {
    console.error(e); archivio = null;
    $('#contenuto').innerHTML = `<div class="accesso"><div class="riquadro"><h1>Dati non raggiungibili</h1><p>${esc(e.message)}</p>
      <p class="nota">Controlla la connessione. Se la cartella è stata spostata, collegala di nuovo.</p>
      <div class="azioni" style="justify-content:center"><button class="primario" onclick="location.reload()">Riprova</button><button id="a-ricollega">Collega di nuovo la cartella</button></div></div></div>`;
    $('#a-ricollega').onclick = () => { localStorage.removeItem('magam.cartella'); location.reload(); };
    return;
  }
  await dopoAvvio();
}

function schermataCartella(account) {
  $('#contenuto').innerHTML = `<div class="accesso"><div class="riquadro"><h1>Collega la cartella dei dati</h1>
    <p>Hai effettuato l'accesso come <b>${esc(account.username || account.name || '')}</b>.</p>
    <p>Basta farlo una volta su questo dispositivo:</p>
    <ol class="passi"><li>apri in SharePoint la cartella del magazzino;</li>
      <li>copia l'indirizzo dalla barra del browser (oppure "Copia collegamento" → "Persone con accesso esistente");</li>
      <li>incollalo qui sotto.</li></ol>
    <input id="a-link" placeholder="https://…sharepoint.com/…" autocomplete="off">
    <div class="azioni" style="justify-content:center"><button class="primario" id="a-collega">Collega</button><button id="a-esci">Esci</button></div></div></div>`;
  $('#a-esci').onclick = () => Accesso.esci();
  $('#a-collega').onclick = async () => {
    const b = $('#a-collega'); b.disabled = true;
    try {
      const c = await ArchivioSharePoint.collega($('#a-link').value);
      localStorage.setItem('magam.cartella', JSON.stringify(c));
      archivio = ArchivioSharePoint; await caricaTutto(); await dopoAvvio();
    } catch (e) { console.error(e); avviso(e.message, true); b.disabled = false; }
  };
}

async function dopoAvvio() {
  caricaMarchio();
  // R-91: riordino una tantum delle liste scritte dalle versioni precedenti (solo se l'app non è sospesa)
  if (listeDaRiordinare && !appSospesa()) { try { await salvaImpostazioni(); listeDaRiordinare = false; } catch (e) { console.error(e); } }
  $('#piede-app').classList.remove('nascosto');
  S.operatore = sessionStorage.getItem('magazzino.operatore');
  if (appSospesa() && !isAdmin()) return mostraManutenzione();
  if (!S.operatore || !(S.imp.liste.operatori || []).includes(S.operatore)) await scegliOperatore(true);
  caricaCarrello().catch(e => console.error(e)); // mk1.4 (R-101)
  if (location.hash !== '#/home') location.hash = '#/home'; else mostra();
}

window.addEventListener('hashchange', mostra);
$('#apri-legenda').onclick = e => { e.preventDefault(); if (S.imp) mostraLegenda(); };
$('#apri-menu').onclick = () => { if (archivio && !inManutenzione) apriCassetto(true); };
$('#velo').onclick = () => apriCassetto(false);
$('#cassetto').onclick = e => { if (e.target.closest('[data-chiudi]')) apriCassetto(false); };
document.addEventListener('keydown', e => { if (e.key === 'Escape') apriCassetto(false); });
window.addEventListener('load', () => (SVILUPPO ? schermataAvvio() : avvioMicrosoft()));
