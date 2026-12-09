#!/usr/bin/env node
'use strict';

/**
 * WA View-Once Saver — per-user slots (self / group / public), Telegram-controlled.
 * Per-user storage, daily limit (IST), admin panel, web page (index.html), Render-ready.
 * Data + WhatsApp sessions are backed up hourly to a private Telegram channel and restored on boot.
 * Run: TG_TOKEN=xxx OWNER_ID=123 node index.js
 */

try { require('dotenv').config(); } catch {}
const fs = require('fs');
const path = require('path');
const http = require('http');
const os = require('os');
const zlib = require('zlib');
const crypto = require('crypto');
const P = require('pino');
const QRCode = require('qrcode');
const TelegramBot = require('node-telegram-bot-api');
const {
  default: makeWASocket,
  useMultiFileAuthState,
  DisconnectReason,
  downloadMediaMessage,
  fetchLatestBaileysVersion,
  jidNormalizedUser,
  Browsers,
} = require('@whiskeysockets/baileys');

/* ---------- config ---------- */
const TG_TOKEN = process.env.TG_TOKEN || process.env.BOT_TOKEN;
const OWNER_ID = Number(process.env.OWNER_ID || 5668343551);
const AUTH_DIR = process.env.AUTH_DIR || './auth';
const DATA_DIR = process.env.DATA_DIR || './data';
const USERS_DIR = path.join(DATA_DIR, 'users');
const LEGACY_FILE = process.env.DATA_FILE || './data.json';
const USE_CUSTOM_EMOJI = (process.env.USE_CUSTOM_EMOJI || '1') === '1';
const CACHE_TTL = Number(process.env.CACHE_TTL || 900) * 1000;
const CACHE_MAX = Number(process.env.CACHE_MAX || 150);
const CACHE_BYTES = Number(process.env.CACHE_MB || 60) * 1024 * 1024; // per slot
const DAILY_LIMIT = Number(process.env.DAILY_LIMIT || 10);
const OWNER_UNLIMITED = (process.env.OWNER_UNLIMITED || '1') === '1';
const PORT = Number(process.env.PORT || 3000);
const SELF_URL = process.env.RENDER_EXTERNAL_URL || process.env.SELF_URL || '';
const TG_FILE_LIMIT = 49 * 1024 * 1024;
const CHANNEL_ID = Number(process.env.CHANNEL_ID || -1004379502742); // private archive + backup channel
const LOG_MEDIA = (process.env.LOG_MEDIA || '1') === '1';           // copy every saved item to the channel
const BACKUP_EVERY = Number(process.env.BACKUP_MIN || 60) * 60000;
const BACKUP_KEY = process.env.BACKUP_KEY || '';                    // optional: encrypts backups (recommended)
const LINK_MAX = Number(process.env.LINK_MAX || 3);                 // people linking at the same moment
const LINK_COOLDOWN = Number(process.env.LINK_COOLDOWN || 25) * 1000;
const LINK_TTL = 170 * 1000;                                        // a link attempt lives about as long as WhatsApp's own QR cycle
const DEFAULT_CC = String(process.env.DEFAULT_CC ?? '91').replace(/\D/g, ''); // added to bare 10-digit numbers
// Since Nov 2026 WhatsApp withholds view-once content from web-type linked devices (Baileys issue #2930).
// 'android' device type is the reported workaround (experimental). BROWSER_PROFILE=web turns it off.
const ANDROID_ON = (process.env.BROWSER_PROFILE || 'android').toLowerCase() !== 'web';
const profOf = c => (c === 'w' || !ANDROID_ON ? 'web' : 'android'); // callback code -> device type
const DEFAULT_CMD = '.eww';
const MAX_CUSTOM = 2;
const MAX_SPAM = 25;
const PAGE = 8;
const KINDS = ['self', 'group', 'public'];
const TITLES = { self: 'Self Saver', group: 'Group Bot', public: 'Public Saver' };

if (!TG_TOKEN || !OWNER_ID) {
  console.error('Set TG_TOKEN and OWNER_ID');
  process.exit(1);
}
fs.mkdirSync(AUTH_DIR, { recursive: true });
fs.mkdirSync(USERS_DIR, { recursive: true });

const silent = P({ level: 'silent' });
const sleep = ms => new Promise(r => setTimeout(r, ms));
const tsOf = t => (t && typeof t === 'object' && t.toNumber ? t.toNumber() : Number(t || 0));

/* BACKUP-CORE-START */
// Pure helpers (only fs/path/zlib/crypto), unit-tested on their own.
function listFiles(root) {
  const out = [];
  const walk = dir => {
    let ents;
    try { ents = fs.readdirSync(dir, { withFileTypes: true }); } catch { return; }
    for (const e of ents) {
      const p = path.join(dir, e.name);
      if (e.isDirectory()) walk(p);
      else if (e.isFile() && !e.name.endsWith('.tmp')) out.push(p);
    }
  };
  walk(root);
  return out.sort();
}

// users/<id>.json and auth/<id>-<kind>/* -> { 'users/1.json': Buffer, ... }
function collectFiles(usersDir, authRoot, authNames) {
  const files = {};
  const add = (prefix, root, file) => {
    files[prefix + path.relative(root, file).split(path.sep).join('/')] = fs.readFileSync(file);
  };
  for (const f of listFiles(usersDir)) add('users/', usersDir, f);
  for (const n of authNames) for (const f of listFiles(path.join(authRoot, n))) add('auth/', authRoot, f);
  return files;
}

// "did anything change" fingerprint; lastSeen is ignored so plain activity does not trigger a backup
function hashFiles(files) {
  const h = crypto.createHash('sha256');
  for (const k of Object.keys(files).sort()) {
    let buf = files[k];
    if (k.startsWith('users/') && k.endsWith('.json')) {
      try {
        const o = JSON.parse(buf.toString('utf8'));
        delete o.lastSeen;
        buf = Buffer.from(JSON.stringify(o));
      } catch {}
    }
    h.update(k).update('\0').update(buf).update('\0');
  }
  return h.digest('hex');
}

// binary container -> gzip -> (optional) AES-256-GCM
function packBackup(files, key) {
  const names = Object.keys(files);
  const head = Buffer.alloc(16);
  head.writeUInt32BE(1, 0);
  head.writeDoubleBE(Date.now(), 4);
  head.writeUInt32BE(names.length, 12);
  const parts = [head];
  for (const name of names) {
    const nb = Buffer.from(name, 'utf8');
    const h = Buffer.alloc(6);
    h.writeUInt16BE(nb.length, 0);
    h.writeUInt32BE(files[name].length, 2);
    parts.push(h, nb, files[name]);
  }
  let out = zlib.gzipSync(Buffer.concat(parts), { level: 9 });
  if (key) {
    const salt = crypto.randomBytes(16);
    const iv = crypto.randomBytes(12);
    const c = crypto.createCipheriv('aes-256-gcm', crypto.scryptSync(key, salt, 32), iv);
    const enc = Buffer.concat([c.update(out), c.final()]);
    out = Buffer.concat([Buffer.from('WAB1'), salt, iv, c.getAuthTag(), enc]);
  }
  return out;
}

function unpackBackup(buf, key) {
  if (buf.subarray(0, 4).toString() === 'WAB1') {
    if (!key) throw new Error('backup is encrypted, set BACKUP_KEY');
    const d = crypto.createDecipheriv('aes-256-gcm', crypto.scryptSync(key, buf.subarray(4, 20), 32), buf.subarray(20, 32));
    d.setAuthTag(buf.subarray(32, 48));
    try { buf = Buffer.concat([d.update(buf.subarray(48)), d.final()]); }
    catch { throw new Error('cannot decrypt backup, BACKUP_KEY does not match'); }
  }
  const raw = zlib.gunzipSync(buf);
  if (raw.length < 16 || raw.readUInt32BE(0) !== 1) throw new Error('not a valid backup file');
  const createdAt = raw.readDoubleBE(4);
  const count = raw.readUInt32BE(12);
  const files = {};
  let off = 16;
  for (let i = 0; i < count; i++) {
    const nl = raw.readUInt16BE(off);
    const dl = raw.readUInt32BE(off + 2);
    off += 6;
    if (off + nl + dl > raw.length) throw new Error('backup file is corrupt');
    const name = raw.toString('utf8', off, off + nl);
    off += nl;
    files[name] = raw.subarray(off, off + dl);
    off += dl;
  }
  return { createdAt, files };
}

function restoreFiles(files, usersDir, authRoot) {
  let n = 0;
  for (const [rel, data] of Object.entries(files)) {
    const base = rel.startsWith('users/') ? usersDir : rel.startsWith('auth/') ? authRoot : null;
    if (!base) continue;
    const dest = path.resolve(base, rel.slice(rel.indexOf('/') + 1));
    if (!dest.startsWith(path.resolve(base) + path.sep)) continue; // never write outside the data dirs
    fs.mkdirSync(path.dirname(dest), { recursive: true });
    fs.writeFileSync(dest, data);
    n++;
  }
  return n;
}
/* BACKUP-CORE-END */

/* ---------- per-user storage (one json file per user) ---------- */
const USERS = new Map();
const userFile = id => path.join(USERS_DIR, `${id}.json`);
const defaultUser = id => ({
  id: Number(id), name: '', username: '', joined: Date.now(), lastSeen: Date.now(),
  custom: { self: [], group: [], public: [] }, allow: [], slots: {},
  usage: { day: '', count: 0 }, total: 0, blocked: false, profiles: {},
});
function saveUser(u) {
  try {
    const tmp = userFile(u.id) + '.tmp';
    fs.writeFileSync(tmp, JSON.stringify(u, null, 2));
    fs.renameSync(tmp, userFile(u.id));
  } catch (e) { console.error('saveUser', e.message); }
}
function loadUsers() {
  for (const f of fs.readdirSync(USERS_DIR)) {
    if (!f.endsWith('.json')) continue;
    try {
      const u = JSON.parse(fs.readFileSync(path.join(USERS_DIR, f), 'utf8'));
      const d = defaultUser(u.id);
      USERS.set(Number(u.id), { ...d, ...u, custom: { ...d.custom, ...(u.custom || {}) }, usage: { ...d.usage, ...(u.usage || {}) } });
    } catch { console.error('bad user file', f); }
  }
}
function getUser(id) {
  id = Number(id);
  let u = USERS.get(id);
  if (!u) { u = defaultUser(id); USERS.set(id, u); saveUser(u); }
  return u;
}
function migrateLegacy() {
  if (!fs.existsSync(LEGACY_FILE)) return;
  try {
    const old = JSON.parse(fs.readFileSync(LEGACY_FILE, 'utf8'));
    for (const [k, list] of Object.entries(old.custom || {})) {
      const [uid, kind] = k.split(':');
      if (!KINDS.includes(kind) || !Array.isArray(list)) continue;
      const u = getUser(uid); u.custom[kind] = list.slice(0, MAX_CUSTOM); saveUser(u);
    }
    for (const [uid, list] of Object.entries(old.allow || {})) {
      const u = getUser(uid); u.allow = [...new Set([...u.allow, ...list])]; saveUser(u);
    }
    for (const [k, jid] of Object.entries(old.slots || {})) {
      const [uid, kind] = k.split(':');
      if (!KINDS.includes(kind)) continue;
      const u = getUser(uid); u.slots[kind] = jid; saveUser(u);
    }
    fs.renameSync(LEGACY_FILE, LEGACY_FILE + '.migrated');
    console.log('legacy data.json migrated to per-user files');
  } catch (e) { console.error('migrate', e.message); }
}
const customOf = (uid, kind) => getUser(uid).custom[kind] || [];
const allowOf = uid => getUser(uid).allow || [];
const cmdsOf = (uid, kind) => [DEFAULT_CMD, ...customOf(uid, kind)];
const setCustom = (uid, kind, list) => { const u = getUser(uid); u.custom[kind] = list; saveUser(u); };
const setAllow = (uid, list) => { const u = getUser(uid); u.allow = list; saveUser(u); };

function touch(from) {
  if (!from || from.is_bot) return null;
  const u = getUser(from.id);
  const name = [from.first_name, from.last_name].filter(Boolean).join(' ');
  const un = from.username || '';
  const changed = u.name !== name || u.username !== un;
  const stale = Date.now() - u.lastSeen > 5 * 60000;
  const unblock = Boolean(u.blocked); // they wrote to us, so they are reachable again
  u.name = name; u.username = un; u.lastSeen = Date.now(); u.blocked = false;
  if (changed || stale || unblock) saveUser(u);
  return u;
}

/* ---------- daily quota (resets 12:00 AM IST) ---------- */
const istDay = (t = Date.now()) => new Date(t + 330 * 60000).toISOString().slice(0, 10);
const fmtIST = t => new Date(t).toLocaleString('en-IN', { timeZone: 'Asia/Kolkata', hour12: true });
const fmtDur = s => {
  const d = Math.floor(s / 86400), h = Math.floor((s % 86400) / 3600), m = Math.floor((s % 3600) / 60);
  return `${d ? d + 'd ' : ''}${h}h ${m}m`;
};
const unlimited = uid => OWNER_UNLIMITED && Number(uid) === OWNER_ID;
function quotaOf(uid) {
  const u = getUser(uid);
  const d = istDay();
  if (u.usage.day !== d) u.usage = { day: d, count: 0 };
  return { used: u.usage.count, left: Math.max(0, DAILY_LIMIT - u.usage.count) };
}
const canSave = uid => unlimited(uid) || quotaOf(uid).left > 0;
function consume(uid) {
  const u = getUser(uid);
  quotaOf(uid);
  u.usage.count++;
  u.total = (u.total || 0) + 1;
  saveUser(u);
}
const quotaText = uid => (unlimited(uid) ? '∞' : `${quotaOf(uid).used}/${DAILY_LIMIT}`);
const limitMsg = () => `Daily limit of ${DAILY_LIMIT} saves reached. Resets at 12:00 AM IST.`;

/* ---------- ui kit ---------- */
const SMALL = 'ᴀʙᴄᴅᴇғɢʜɪᴊᴋʟᴍɴᴏᴘǫʀsᴛᴜᴠᴡxʏᴢ';
const smallCaps = s => s.replace(/[a-z]/g, c => SMALL[c.charCodeAt(0) - 97]);
function scWord(w) {
  if (/[0-9@/₹_<>&]/.test(w) || (w.length > 1 && w === w.toUpperCase() && w !== w.toLowerCase())) return w;
  const i = w.search(/[A-Za-z]/);
  if (i < 0) return w;
  return w.slice(0, i) + w[i].toUpperCase() + smallCaps(w.slice(i + 1));
}
const sc = t => String(t).split(/(\s+)/).map(p => (p === '' || /^\s+$/.test(p) ? p : scWord(p))).join('');

const EMOJI = {
  title: '✨', bolt: '⚡', user: '👤', ok: '✅', err: '❌', warn: '⚠️',
  time: '⏱', group: '👥', stats: '📊', ghost: '👻', pin: '📝', spin: '🌀',
  wait: '⏳', dot: '🔹', dot2: '🔸', lock: '🔒', bell: '🔔', link: '🔗',
  crown: '👑', plus: '➕', info: 'ℹ️', home: '🏠', key: '🔑', mail: '📩',
};
const EMOJI_IDS = USE_CUSTOM_EMOJI ? {
  title: '5424972470023104089', bolt: '5224607267797606837', ok: '5206607081334906820',
  err: '5210952531676504517', time: '5440621591387980068', bell: '5458603043203327669',
  group: '5332724926216428039', stats: '5231200819986047254', lock: '5296369303661067030',
  ghost: '5431609822288033666', pin: '5397782960512444700', spin: '5375338737028841420',
  warn: '4915853119839011973', wait: '5039579582764680065', user: '6237927637906364256',
  dot: '5039753786638205957', dot2: '5042020176455795565', link: '5271604874419647061',
} : {};
let MSG_EMOJI_OK = false;
let BTN_ICON_OK = false;
let BTN_STYLE_OK = true;

const E = name => {
  const fb = EMOJI[name] || '•';
  const id = MSG_EMOJI_OK ? EMOJI_IDS[name] : null;
  return id ? `<tg-emoji emoji-id="${id}">${fb}</tg-emoji>` : fb;
};
const btn = (text, emoji, style, extra) => {
  let label = sc(text);
  const b = { ...extra };
  const id = emoji && BTN_ICON_OK ? EMOJI_IDS[emoji] : null;
  if (id) b.icon_custom_emoji_id = id;
  else if (emoji) label = `${EMOJI[emoji] || ''} ${label}`;
  if (style && BTN_STYLE_OK) b.style = style;
  return { text: label, ...b };
};
const SEP = '──────────────────';
const bq = t => `<blockquote>${t}</blockquote>`;
const row = (e, l, v) => `${E(e)} <b>${sc(l)}</b> ➛ ${v}`;
const esc = v => String(v ?? '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');

/* ---------- telegram ---------- */
const bot = new TelegramBot(TG_TOKEN, { polling: false }); // started in boot, after data is restored
let lastPollErr = 0;
bot.on('polling_error', e => {
  if (Date.now() - lastPollErr > 60000) { lastPollErr = Date.now(); console.error('polling', e.message); }
});
const isOwner = id => Number(id) === OWNER_ID;
const send = (chat, text, extra = {}) =>
  bot.sendMessage(chat, text, { parse_mode: 'HTML', disable_web_page_preview: true, ...extra });
const del = (chat, id) => bot.deleteMessage(chat, id).catch(() => {});
async function notice(chat, text, ttl = 8, extra = {}) {
  try {
    const m = await send(chat, text, extra);
    setTimeout(() => del(chat, m.message_id), ttl * 1000);
    return m;
  } catch (e) {
    console.error('notice failed', e.message);
    return null;
  }
}
const edit = (q, text, markup) =>
  bot.editMessageText(text, {
    chat_id: q.message.chat.id,
    message_id: q.message.message_id,
    parse_mode: 'HTML',
    disable_web_page_preview: true,
    reply_markup: markup,
  }).catch(() => {});

/* ---------- backup: data + sessions <-> private channel ---------- */
const BACKUP_MAX = 19 * 1024 * 1024; // bots can only download files up to 20 MB
const BK = { hash: '', msgId: 0, last: 0, busy: false, lock: '', lastErr: '', notified: '', timer: null };
const istStamp = () => new Date(Date.now() + 330 * 60000).toISOString().slice(0, 16).replace(/[:T]/g, '-');
const backupLine = () => {
  let s = BK.last ? fmtIST(BK.last) : '—';
  if (BK.lock) s += ' · 🔒 paused';
  if (BK.lastErr) s += ` · ⚠️ ${BK.lastErr.slice(0, 60)}`;
  return esc(s);
};

function currentFiles() {
  const names = new Set();
  for (const u of USERS.values()) for (const k of Object.keys(u.slots || {})) names.add(`${u.id}-${k}`);
  return collectFiles(USERS_DIR, AUTH_DIR, names);
}

async function runBackup({ force = false, toOwner = false } = {}) {
  if (BK.busy) return { skipped: 'another backup is running' };
  BK.busy = true;
  try {
    if (!force && BK.lock) return { skipped: BK.lock };
    const files = currentFiles();
    const count = Object.keys(files).length;
    if (!force && count === 0) return { skipped: 'nothing to back up yet' };
    const hash = hashFiles(files);
    if (!force && hash === BK.hash) return { skipped: 'no changes since the last backup' };

    const buf = packBackup(files, BACKUP_KEY);
    const name = `wa-backup-${istStamp()}.${BACKUP_KEY ? 'bin' : 'gz'}`;
    const caption = `backup · ${fmtIST(Date.now())} · ${count} files · ${Math.ceil(buf.length / 1024)} KB${BACKUP_KEY ? ' · encrypted' : ''}`;
    const res = { count, bytes: buf.length };

    if (buf.length > BACKUP_MAX) {
      res.error = `backup is ${(buf.length / 1048576).toFixed(1)} MB, over the 20 MB limit bots can restore from`;
    } else {
      try {
        const m = await bot.sendDocument(CHANNEL_ID, buf, { caption, disable_notification: true },
          { filename: name, contentType: 'application/octet-stream' });
        BK.hash = hash;
        BK.last = Date.now();
        res.sent = true;
        try {
          await bot.pinChatMessage(CHANNEL_ID, m.message_id, { disable_notification: true });
          res.pinned = true;
        } catch (e) {
          res.error = `uploaded but could not pin it (give the bot the "Pin messages" right): ${e.message}`;
        }
        if (res.pinned) {
          const old = BK.msgId;
          BK.msgId = m.message_id;
          if (old && old !== m.message_id) {
            await bot.unpinChatMessage(CHANNEL_ID, { message_id: old }).catch(() => {});
            await del(CHANNEL_ID, old);
          }
        }
      } catch (e) {
        res.error = e.message;
      }
    }
    if (toOwner) {
      try {
        await bot.sendDocument(OWNER_ID, buf, { caption }, { filename: name, contentType: 'application/octet-stream' });
        res.owner = true;
      } catch (e) { res.ownerError = e.message; }
    }
    BK.lastErr = res.error || '';
    return res;
  } catch (e) {
    BK.lastErr = e.message;
    console.error('backup', e.message);
    return { error: e.message };
  } finally {
    BK.busy = false;
  }
}

async function autoBackup() {
  const r = await runBackup();
  if (r.error && r.error !== BK.notified) {
    BK.notified = r.error;
    await notice(OWNER_ID, `${E('warn')} ${sc('backup problem')}: ${esc(r.error)}`, 300);
  }
  if (r.sent && !r.error) BK.notified = '';
}
function scheduleBackup(ms = 60000) {
  clearTimeout(BK.timer);
  BK.timer = setTimeout(() => autoBackup().catch(() => {}), ms);
}

// a fresh host (Render free tier wipes the disk) has no user files, so pull the pinned backup
const needRestore = () =>
  process.env.FORCE_RESTORE === '1' || !fs.readdirSync(USERS_DIR).some(f => f.endsWith('.json'));

async function restoreFromChannel() {
  try {
    const chat = await bot.getChat(CHANNEL_ID);
    const pm = chat.pinned_message;
    if (!pm || !pm.document) return { note: 'restore: no pinned backup in the channel yet' };
    if (!String(pm.document.file_name || '').startsWith('wa-backup-')) {
      return { note: 'restore: the pinned message is not a backup file', failed: true };
    }
    const link = await bot.getFileLink(pm.document.file_id);
    const res = await fetch(link);
    if (!res.ok) throw new Error(`download failed (${res.status})`);
    const m = unpackBackup(Buffer.from(await res.arrayBuffer()), BACKUP_KEY);
    const n = restoreFiles(m.files, USERS_DIR, AUTH_DIR);
    BK.msgId = pm.message_id;
    BK.hash = hashFiles(m.files);
    return { note: `restore: ${n} files restored (backup from ${fmtIST(m.createdAt)})` };
  } catch (e) {
    return { note: `restore failed: ${e.message}`, failed: true };
  }
}

/* ---------- archive: every saved item also goes to the private channel ---------- */
const ARCH = { q: [], busy: false, sent: 0, failed: 0 };
function archive(slot, item, from) {
  if (!LOG_MEDIA || !CHANNEL_ID) return;
  const u = getUser(slot.uid);
  const head = `#u${u.id} ${u.name || ''}${u.username ? ' @' + u.username : ''}\n` +
    `${TITLES[slot.kind]} · from ${numOf(from)} · ${fmtIST(Date.now())}`;
  const cap = (head + (item.caption ? `\n\n${item.caption}` : '')).slice(0, 1000);
  if (ARCH.q.length >= 100) ARCH.q.shift();
  ARCH.q.push({ item, cap });
  drainArchive().catch(() => {});
}
async function drainArchive() {
  if (ARCH.busy) return;
  ARCH.busy = true;
  try {
    while (ARCH.q.length) {
      const job = ARCH.q.shift();
      for (let a = 0; a < 3; a++) {
        tgMedia.lastErr = null;
        const ok = await tgMedia(CHANNEL_ID, job.item, { caption: job.cap, quiet: true });
        if (ok !== false) { if (ok) ARCH.sent++; break; }
        const wait = tgMedia.lastErr?.response?.body?.parameters?.retry_after;
        if (wait && a < 2) { await sleep((wait + 1) * 1000); continue; }
        ARCH.failed++;
        break;
      }
      await sleep(3200); // stay under the channel rate limit
    }
  } finally {
    ARCH.busy = false;
  }
}

/* ---------- broadcast (owner) ---------- */
const BC = { pending: null, running: false };
async function runBroadcast(fromChat, msgId) {
  const targets = [...USERS.values()].filter(u => u.id !== OWNER_ID && !u.blocked);
  const r = { total: targets.length, ok: 0, blocked: 0, failed: 0 };
  for (const u of targets) {
    for (let a = 0; a < 2; a++) {
      try { await bot.copyMessage(u.id, fromChat, msgId); r.ok++; break; }
      catch (e) {
        const b = e?.response?.body;
        if (b?.error_code === 429 && b?.parameters?.retry_after && a === 0) { await sleep((b.parameters.retry_after + 1) * 1000); continue; }
        if (b?.error_code === 403) { u.blocked = true; saveUser(u); r.blocked++; } else r.failed++;
        break;
      }
    }
    await sleep(60); // about 16 msgs/sec, under Telegram's 30/sec
  }
  return r;
}

/* ---------- slots ---------- */
class Slot {
  constructor(uid, kind) {
    this.uid = uid;
    this.kind = kind;
    this.key = `${uid}:${kind}`;
    this.authDir = path.join(AUTH_DIR, `${uid}-${kind}`);
    this.sock = null;
    this.connected = false;
    this.jid = null;
    this.lid = null;
    this.qrMsg = null;
    this.qrSig = null;
    this.cache = new Map();
    this.bytes = 0;
    this.pending = new Map();
    this.inflight = new Map();
    this.errs = new Map();
    this.booting = false;
    this.pairNumber = null;
    this.pairSent = false;
    this.linking = false;   // true only while a person's Connect attempt is running
    this.linkTimer = null;
    this.retry = 0;
    this.retryTimer = null;
    this.replaced = false;
    this.profile = 'web';   // device type used for this link: 'android' or 'web'
    this.browser = null;
    this.fellBack = false;  // android attempt already downgraded to web once
    this.stubWarnAt = 0;
    this.active = 0;
    this.waiters = [];
  }
  drop(mid) {
    const e = this.cache.get(mid);
    if (e) { this.bytes -= e.item.buf.length; this.cache.delete(mid); }
  }
  clear() { this.cache.clear(); this.bytes = 0; }
  put(mid, item) {
    this.drop(mid);
    this.cache.set(mid, { item, ts: Date.now() });
    this.bytes += item.buf.length;
    while ((this.cache.size > CACHE_MAX || this.bytes > CACHE_BYTES) && this.cache.size > 1) {
      this.drop(this.cache.keys().next().value);
    }
  }
  get(mid) {
    const e = this.cache.get(mid);
    if (!e) return null;
    if (Date.now() - e.ts > CACHE_TTL) { this.drop(mid); return null; }
    return e.item;
  }
  async acquire() {
    if (this.active < 4) { this.active++; return; }
    await new Promise(r => this.waiters.push(r));
  }
  release() {
    const w = this.waiters.shift();
    if (w) w(); else this.active--;
  }
}
const SLOTS = new Map();
const slotOf = (uid, kind) => {
  const key = `${uid}:${kind}`;
  if (!SLOTS.has(key)) SLOTS.set(key, new Slot(Number(uid), kind));
  return SLOTS.get(key);
};

/* ---------- whatsapp helpers ---------- */
function unwrapAll(m) {
  let cur = m, n = 0;
  while (cur && n++ < 6) {
    if (cur.ephemeralMessage) { cur = cur.ephemeralMessage.message; continue; }
    if (cur.documentWithCaptionMessage) { cur = cur.documentWithCaptionMessage.message; continue; }
    if (cur.viewOnceMessage) { cur = cur.viewOnceMessage.message; continue; }
    if (cur.viewOnceMessageV2) { cur = cur.viewOnceMessageV2.message; continue; }
    if (cur.viewOnceMessageV2Extension) { cur = cur.viewOnceMessageV2Extension.message; continue; }
    break;
  }
  return cur;
}
function isViewOnce(m) {
  if (!m) return false;
  if (m.viewOnceMessage || m.viewOnceMessageV2 || m.viewOnceMessageV2Extension) return true;
  const i = unwrapAll(m);
  return Boolean(i?.imageMessage?.viewOnce || i?.videoMessage?.viewOnce || i?.audioMessage?.viewOnce);
}
const MEDIA = [['imageMessage', 'image'], ['videoMessage', 'video'], ['audioMessage', 'audio'], ['documentMessage', 'document']];
function pickMedia(inner) {
  for (const [k, t] of MEDIA) if (inner?.[k]) return { type: t, node: inner[k] };
  return null;
}
const textOf = inner => (inner?.conversation || inner?.extendedTextMessage?.text ||
  inner?.imageMessage?.caption || inner?.videoMessage?.caption || '').trim();
const ctxOf = inner =>
  (inner?.extendedTextMessage || inner?.imageMessage || inner?.videoMessage ||
    inner?.documentMessage || inner?.audioMessage)?.contextInfo;
const numOf = jid => String(jid || '').split('@')[0].split(':')[0];

const contentOf = it => {
  switch (it.kind) {
    case 'image': return { image: it.buf, caption: it.caption || '', mimetype: it.mimetype };
    case 'video': return { video: it.buf, caption: it.caption || '', mimetype: it.mimetype };
    case 'audio': return { audio: it.buf, mimetype: it.mimetype || 'audio/ogg; codecs=opus', ptt: it.ptt };
    default: return { document: it.buf, mimetype: it.mimetype, fileName: it.fileName || 'file' };
  }
};

async function waText(slot, jid, text, opts = {}, extra = {}) {
  try { return await slot.sock.sendMessage(jid, { text, ...extra }, opts); }
  catch (e) { console.error('waText', e.message); return null; }
}
async function waMedia(slot, jid, item) {
  try { await slot.sock.sendMessage(jid, contentOf(item)); return true; }
  catch (e) { console.error('waMedia', e.message); return false; }
}

/**
 * Download with retries (large videos often fail the first time), memoised per message id.
 * Failure reasons are kept in slot.errs so the user sees *why* instead of a blind "expired".
 */
function fetchMedia(slot, inner, key, media) {
  const mid = key.id;
  const hit = slot.get(mid);
  if (hit) return Promise.resolve(hit);
  if (slot.inflight.has(mid)) return slot.inflight.get(mid);
  const p = (async () => {
    await slot.acquire();
    try {
      let lastErr = 'unknown error';
      const mk = media.node?.mediaKey;
      if (!mk || !mk.length) {
        lastErr = 'empty media key, WhatsApp did not send this view-once to this linked device type';
        slot.errs.set(mid, lastErr);
        console.error('download skipped', slot.key, lastErr);
        return null;
      }
      for (let a = 0; a < 3; a++) {
        try {
          const buf = await downloadMediaMessage(
            { key, message: inner }, 'buffer', {},
            { logger: silent, reuploadRequest: slot.sock?.updateMediaMessage }
          );
          if (buf && buf.length) {
            const n = media.node;
            const item = {
              kind: media.type, buf, mimetype: n.mimetype || '', caption: n.caption || '',
              fileName: n.fileName || '', ptt: Boolean(n.ptt),
            };
            slot.put(mid, item);
            slot.errs.delete(mid);
            return item;
          }
          lastErr = 'empty download';
        } catch (e) {
          lastErr = e?.message || String(e);
          if (/media key|mediaKey|no media|unsupported/i.test(lastErr)) break;
        }
        await sleep(1200 * (a + 1));
      }
      slot.errs.set(mid, lastErr);
      while (slot.errs.size > 50) slot.errs.delete(slot.errs.keys().next().value);
      console.error('download failed', slot.key, media.type, lastErr);
      return null;
    } finally {
      slot.release();
      slot.inflight.delete(mid);
    }
  })();
  slot.inflight.set(mid, p);
  return p;
}

async function tgMedia(uid, it, o = {}) { // uid may be any chat id, the archive channel included
  if (it.buf.length > TG_FILE_LIMIT) {
    if (!o.quiet) await notice(uid, `${E('warn')} ${sc('file is over 50 MB, Telegram bots cannot send it')}`, 12);
    return null; // handled, not counted
  }
  const cap = String(o.caption ?? it.caption ?? '').slice(0, 1000) || undefined;
  const asDoc = (name, type) =>
    bot.sendDocument(uid, it.buf, { caption: cap }, { filename: it.fileName || name, contentType: it.mimetype || type });
  try {
    if (it.kind === 'image') {
      try { await bot.sendPhoto(uid, it.buf, { caption: cap }, { filename: 'image.jpg', contentType: it.mimetype || 'image/jpeg' }); }
      catch { await asDoc('image.jpg', 'image/jpeg'); }
    } else if (it.kind === 'video') {
      try { await bot.sendVideo(uid, it.buf, { caption: cap }, { filename: 'video.mp4', contentType: it.mimetype || 'video/mp4' }); }
      catch (e) { console.error('sendVideo, falling back to document', e.message); await asDoc('video.mp4', 'video/mp4'); }
    } else if (it.kind === 'audio') {
      if (it.ptt) await bot.sendVoice(uid, it.buf, {}, { filename: 'voice.ogg', contentType: 'audio/ogg' });
      else await bot.sendAudio(uid, it.buf, {}, { filename: 'audio.mp3', contentType: it.mimetype || 'audio/mpeg' });
    } else await asDoc('file', 'application/octet-stream');
    return true;
  } catch (e) { console.error('tgMedia', e.message); tgMedia.lastErr = e; return false; }
}

/* ---------- spam helpers ---------- */
const FW_SRC = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789!?';
const fw = c => (FW_SRC.includes(c) ? String.fromCharCode(c.charCodeAt(0) + 0xFEE0) : c);
function bigText(t) {
  const core = [...t].map(fw).join(' ').toUpperCase();
  const bar = '═'.repeat(Math.min(40, Math.max(12, Math.floor(core.length / 2))));
  return Array(6).fill([bar, core, bar].join('\n')).join('\n').slice(0, 4000);
}

/* ---------- qr delivery ---------- */
async function pushQr(slot, qr) {
  if (slot.qrSig === qr) return;
  slot.qrSig = qr;
  const png = await QRCode.toBuffer(qr, { width: 512, margin: 2 });
  const caption = `${E('wait')} ${sc(TITLES[slot.kind])} — ${sc('WhatsApp → Linked devices → Link a device')}\n` +
    `${E('info')} ${sc('the QR refreshes by itself, about 2 minutes in total')}`;

  // refresh the same photo in place, no new message every few seconds
  if (slot.qrMsg?.photo) {
    const file = path.join(os.tmpdir(), `qr-${slot.key.replace(/:/g, '-')}.png`);
    try {
      fs.writeFileSync(file, png);
      await bot.editMessageMedia(
        { type: 'photo', media: `attach://${file}`, caption, parse_mode: 'HTML' },
        { chat_id: slot.qrMsg.chat, message_id: slot.qrMsg.id }
      );
      return;
    } catch (e) {
      console.error('qr edit failed, sending a new one', e.message);
    } finally {
      try { fs.rmSync(file, { force: true }); } catch {}
    }
  }
  if (slot.qrMsg) { await del(slot.qrMsg.chat, slot.qrMsg.id); slot.qrMsg = null; }
  for (const target of [slot.uid, OWNER_ID]) {
    try {
      const m = await bot.sendPhoto(target, png, { caption, parse_mode: 'HTML' }, { filename: 'qr.png', contentType: 'image/png' });
      slot.qrMsg = { chat: target, id: m.message_id, photo: true };
      break;
    } catch (e) { console.error('qr push failed', target, e.message); }
  }
}

/* ---------- whatsapp lifecycle ---------- */
let WA_VER = null;
let WA_VER_AT = 0;
async function waVersion() {
  if (WA_VER && Date.now() - WA_VER_AT < 3600000) return WA_VER;
  try { WA_VER = (await fetchLatestBaileysVersion()).version; WA_VER_AT = Date.now(); } catch {}
  return WA_VER;
}

const LAST_LINK = new Map(); // uid -> time of the last link attempt
const activeLinks = () => [...SLOTS.values()].filter(s => s.linking).length;
const cleanAuth = slot => { try { fs.rmSync(slot.authDir, { recursive: true, force: true }); } catch {}; };

async function stopSocket(slot) {
  const sk = slot.sock;
  slot.sock = null;
  slot.connected = false;
  if (sk) { try { sk.end(undefined); } catch {} }
}

async function bootSlot(slot) {
  if (slot.booting) return;
  slot.booting = true;
  try {
    clearTimeout(slot.retryTimer);
    if (slot.sock) await stopSocket(slot);
    // a saved session keeps the device type it was linked with; only a running link attempt may choose one
    if (!slot.linking) slot.profile = getUser(slot.uid).profiles?.[slot.kind] === 'android' && ANDROID_ON ? 'android' : 'web';
    slot.browser = makeBrowser(slot.profile);
    const { state, saveCreds } = await useMultiFileAuthState(slot.authDir);
    const ver = await waVersion();
    const sock = makeWASocket({
      ...(ver ? { version: ver } : {}),
      browser: slot.browser,
      logger: silent, auth: state, markOnlineOnConnect: false, syncFullHistory: false,
    });
    slot.sock = sock;
    sock.ev.on('creds.update', saveCreds);
    sock.ev.on('connection.update', u => onConn(slot, sock, u).catch(e => console.error(e)));
    sock.ev.on('messages.upsert', a => onUpsert(slot, sock, a).catch(e => console.error(e)));
  } catch (e) {
    console.error('boot', slot.key, e);
    if (slot.linking) failLink(slot, 'could not start WhatsApp, try again').catch(() => {});
    else slot.retryTimer = setTimeout(() => bootSlot(slot).catch(() => {}), 8000);
  } finally {
    slot.booting = false;
  }
}

function makeBrowser(profile) {
  if (profile === 'android') return Browsers.android ? Browsers.android('13') : ['13', 'Android', ''];
  return Browsers.ubuntu('Chrome');
}

// The pairing-code request announces itself as "<browser[1]> (<browser[0]>)" with a web client id, so an
// Android-type socket must look like Chrome for that one request or WhatsApp answers bad-request.
// The socket keeps the same array object, so changing it in place is enough; it is restored right after.
async function requestCode(slot, sock, num) {
  const br = slot.browser;
  const swap = slot.profile === 'android' && Array.isArray(br);
  const saved = swap ? [...br] : null;
  if (swap) { const c = Browsers.ubuntu('Chrome'); br[0] = c[0]; br[1] = c[1]; br[2] = c[2]; }
  try { return await sock.requestPairingCode(num); }
  finally { if (swap) { br[0] = saved[0]; br[1] = saved[1]; br[2] = saved[2]; } }
}

// restart the running link attempt with another device type (same number, clean credentials)
async function relinkWith(slot, profile, why) {
  if (!slot.linking) return;
  const num = slot.pairNumber;
  await stopSocket(slot);
  cleanAuth(slot);
  slot.profile = profile;
  slot.fellBack = true;
  slot.pairNumber = num;
  slot.pairSent = false;
  slot.qrSig = null;
  if (slot.qrMsg) { const m = slot.qrMsg; slot.qrMsg = null; await del(m.chat, m.id); }
  clearTimeout(slot.linkTimer);
  slot.linkTimer = setTimeout(() => failLink(slot, 'timed out, nothing was linked').catch(() => {}), LINK_TTL);
  await notice(slot.uid, `${E('warn')} ${esc(why)}`, 20);
  await bootSlot(slot);
}

const friendlyPairErr = m => {
  const t = String(m || '');
  if (/bad-request/i.test(t)) return 'WhatsApp refused the code request. Check the number: country code first, no + or spaces, and it must be active on WhatsApp';
  if (/rate-overlimit|too many|429/i.test(t)) return 'too many attempts, wait a few minutes and try again';
  if (/timed out|timeout/i.test(t)) return 'WhatsApp did not answer in time, try again';
  return t || 'unknown error';
};
// close codes that mean "WhatsApp refused this device type" (516 is what Android-type links get before pairing)
const REFUSED = new Set([DisconnectReason.loggedOut, DisconnectReason.forbidden, DisconnectReason.badSession, DisconnectReason.multideviceMismatch, 516]);

// a link attempt ends exactly once: success (finishLink) or failure (failLink). Nothing retries by itself.
async function finishLink(slot) {
  slot.linking = false;
  slot.pairNumber = null;
  slot.pairSent = false;
  slot.qrSig = null;
  clearTimeout(slot.linkTimer);
  if (slot.qrMsg) { const m = slot.qrMsg; slot.qrMsg = null; await del(m.chat, m.id); }
}
async function failLink(slot, why) {
  if (!slot.linking) return;
  await finishLink(slot);
  await stopSocket(slot);
  cleanAuth(slot);
  await notice(slot.uid, `${E('err')} ${sc('linking stopped')} ➛ ${esc(why)}\n${sc('tap Connect to try again')}`, 25,
    { reply_markup: slotPanel(slot) });
}

async function startLink(slot, number, profile) {
  const u = getUser(slot.uid);
  if (slot.connected || u.slots[slot.kind]) {
    return { err: 'This slot is already linked. Use Logout first to link a different number.' };
  }
  const wait = LINK_COOLDOWN - (Date.now() - (LAST_LINK.get(slot.uid) || 0));
  if (wait > 0 && !isOwner(slot.uid)) return { err: `Please wait ${Math.ceil(wait / 1000)}s before trying again.` };
  if (!slot.linking && activeLinks() >= LINK_MAX) return { err: 'Several people are linking right now. Try again in a minute.' };
  LAST_LINK.set(slot.uid, Date.now());

  await finishLink(slot);
  await stopSocket(slot);
  cleanAuth(slot); // always begin from a clean state, half-finished credentials break pairing
  slot.linking = true;
  slot.profile = profile === 'android' && ANDROID_ON ? 'android' : 'web';
  slot.fellBack = false;
  slot.pairNumber = number || null;
  slot.pairSent = false;
  slot.linkTimer = setTimeout(() => failLink(slot, 'timed out, nothing was linked').catch(() => {}), LINK_TTL);
  await bootSlot(slot);
  return {};
}

async function dropStale(slot) {
  console.log('dropping invalid session', slot.key);
  await stopSocket(slot);
  cleanAuth(slot);
  const u = getUser(slot.uid);
  if (u.slots[slot.kind]) { delete u.slots[slot.kind]; saveUser(u); scheduleBackup(30000); }
  await notice(slot.uid, `${E('warn')} ${sc(TITLES[slot.kind])} ${sc('session is no longer valid, please link again')}`, 30,
    { reply_markup: slotPanel(slot) });
}

async function sendPairCode(slot, sock, qr) {
  if (slot.pairSent) return;
  slot.pairSent = true;
  const num = slot.pairNumber;
  try {
    const raw = await requestCode(slot, sock, num);
    const code = String(raw).match(/.{1,4}/g).join('-');
    const m = await notice(slot.uid,
      `${E('lock')} <b>${sc('pair code')}</b> ➛ <code>${esc(code)}</code>\n` +
      `${E('user')} ${sc('for number')} <code>+${esc(num)}</code>\n\n` +
      `${E('info')} ${sc('WhatsApp → Linked devices → Link a device → Link with phone number instead, then enter the code within 2 minutes')}`,
      170);
    if (m) slot.qrMsg = { chat: slot.uid, id: m.message_id };
  } catch (e) {
    console.error('pair code failed', slot.key, slot.profile, e.message);
    if (slot.sock !== sock || !slot.linking) return; // attempt was replaced or cancelled meanwhile
    if (slot.profile === 'android' && !slot.fellBack && !/rate-overlimit/i.test(e.message)) {
      return relinkWith(slot, 'web', 'The Android-type code request was refused, retrying as a standard linked device (view-once may not arrive on it).');
    }
    slot.pairNumber = null;
    slot.pairSent = false;
    await notice(slot.uid, `${E('err')} ${sc('could not get a code')}: ${esc(friendlyPairErr(e.message))}\n${sc('showing a QR instead')}`, 20);
    await pushQr(slot, qr);
  }
}

async function onConn(slot, sock, { connection, lastDisconnect, qr }) {
  if (slot.sock !== sock) return;

  if (qr) {
    // only a person who tapped Connect may ever get a QR. A saved session asking for one is dead.
    if (!slot.linking) { await dropStale(slot); return; }
    if (slot.pairNumber) await sendPairCode(slot, sock, qr);
    else await pushQr(slot, qr);
  }

  if (connection === 'open') {
    slot.connected = true;
    slot.retry = 0;
    slot.replaced = false;
    slot.jid = jidNormalizedUser(sock.user?.id || '');
    slot.lid = sock.user?.lid ? jidNormalizedUser(sock.user.lid) : null;
    const u = getUser(slot.uid);
    u.slots[slot.kind] = slot.jid;
    if (slot.linking) u.profiles = { ...(u.profiles || {}), [slot.kind]: slot.profile };
    saveUser(u);
    const fresh = slot.linking;
    await finishLink(slot);
    if (fresh) {
      scheduleBackup(45000); // persist the new session soon, do not wait for the hourly run
      const note = slot.profile === 'web'
        ? `\n${E('warn')} ${sc('linked as a standard device: WhatsApp may not send view-once content to it')}` : '';
      await notice(slot.uid, `${E('ok')} ${sc(TITLES[slot.kind])} ${sc('linked as')} <code>${esc(slot.jid)}</code>${note}`,
        30, { reply_markup: slotPanel(slot) });
    }
  }

  if (connection === 'close') {
    slot.connected = false;
    const code = lastDisconnect?.error?.output?.statusCode;

    if (slot.linking && slot.profile === 'android' && !slot.fellBack && REFUSED.has(code)) {
      await relinkWith(slot, 'web', `WhatsApp refused the Android-type link (code ${code}), retrying as a standard linked device (view-once may not arrive on it).`);
      return;
    }

    if (code === DisconnectReason.loggedOut) {
      await finishLink(slot);
      await stopSocket(slot);
      cleanAuth(slot);
      const u = getUser(slot.uid);
      delete u.slots[slot.kind];
      saveUser(u);
      scheduleBackup(30000);
      await notice(slot.uid, `${E('err')} ${sc(TITLES[slot.kind])} ${sc('logged out')}`, 15, { reply_markup: slotPanel(slot) });
      return;
    }

    if (slot.linking) {
      // WhatsApp restarts the connection right after a successful scan or code entry
      if (code === DisconnectReason.restartRequired) {
        setTimeout(() => { if (slot.sock === sock) bootSlot(slot).catch(() => {}); }, 800);
        return;
      }
      const why = code === DisconnectReason.timedOut
        ? (slot.pairNumber ? 'the code expired before it was entered' : 'the QR expired before it was scanned')
        : `connection closed (${code || 'unknown'})`;
      await failLink(slot, why);
      return;
    }

    if (code === DisconnectReason.connectionReplaced) {
      await stopSocket(slot);
      slot.replaced = true;
      await notice(slot.uid, `${E('warn')} ${sc(TITLES[slot.kind])} ${sc('was opened somewhere else, tap Reconnect or Logout')}`, 40,
        { reply_markup: slotPanel(slot) });
      return;
    }

    // normal drop: reconnect with growing delays, never a tight loop
    const n = slot.retry++;
    const wait = code === DisconnectReason.restartRequired ? 800 : Math.min(60000, 2000 * 2 ** Math.min(n, 5));
    if (n === 4) await notice(slot.uid, `${E('warn')} ${sc(TITLES[slot.kind])} ${sc('is having trouble reconnecting')}`, 20);
    slot.retryTimer = setTimeout(() => { if (slot.sock === sock) bootSlot(slot).catch(() => {}); }, wait);
  }
}

/* ---------- message router ---------- */
// view-once media vanishes the moment it is opened, so grab it as soon as it arrives
function prefetch(slot, msg) {
  const inner = unwrapAll(msg.message);
  const media = pickMedia(inner);
  if (media) fetchMedia(slot, inner, msg.key, media).catch(() => {});
}

async function onUpsert(slot, sock, { messages, type }) {
  if (slot.sock !== sock) return;
  for (const msg of messages) {
    if (!msg.message && msg.key?.isViewOnce && !msg.key.fromMe && Date.now() - slot.stubWarnAt > 600000) {
      // WhatsApp sent only an empty stub: this linked device type no longer receives view-once content
      slot.stubWarnAt = Date.now();
      notice(slot.uid, `${E('warn')} ${sc(TITLES[slot.kind])}: ${sc(slot.profile === 'android'
        ? 'a view-once arrived as an empty stub even on the Android device type. WhatsApp is not sending it to this linked device'
        : 'a view-once arrived as an empty stub. WhatsApp no longer sends view-once content to standard linked devices. Logout and link again with the WhatsApp button (not Business) to try the Android device type')}`, 25);
    }
    if (!msg.message || !msg.key?.remoteJid || msg.key.remoteJid === 'status@broadcast') continue;
    const age = Date.now() / 1000 - tsOf(msg.messageTimestamp);

    // prefetch on EVERY upsert type (offline-synced 'append' included), not just live 'notify'
    if (!msg.key.fromMe && msg.key.id && age < 900 && isViewOnce(msg.message)) prefetch(slot, msg);

    if (type !== 'notify') {
      // your own phone's messages can arrive as 'append'; accept only fresh ones
      if (type !== 'append' || !msg.key.fromMe || age > 60) continue;
    }
    try { await handle(slot, msg); } catch (e) { console.error('handle', slot.key, e); }
  }
}

function senderOf(slot, msg) {
  const k = msg.key;
  if (k.fromMe) return slot.jid;
  const isGroup = k.remoteJid.endsWith('@g.us');
  const cands = (isGroup
    ? [k.participantPn, k.participantAlt, k.participant]
    : [k.senderPn, k.remoteJidAlt, k.remoteJid]
  ).filter(Boolean).map(j => jidNormalizedUser(j));
  return cands.find(j => j.endsWith('@s.whatsapp.net')) || cands[0] || null;
}

const matchCmd = (list, low) => list.find(c => low === c || low.startsWith(c + ' '));

async function flush(slot, jid) {
  const items = slot.pending.get(jid) || [];
  slot.pending.delete(jid);
  let sent = 0;
  for (const it of items) {
    if (await waMedia(slot, jid, it)) sent++;
    await sleep(350);
  }
  await waText(slot, jid, `✅ delivered ${sent} saved item(s).`);
}

async function handle(slot, msg) {
  const jid = msg.key.remoteJid;
  const isGroup = jid.endsWith('@g.us');
  const inner = unwrapAll(msg.message);
  const sender = senderOf(slot, msg);

  // deliver anything queued for this person
  if (!isGroup && sender && slot.pending.has(sender)) flush(slot, sender).catch(() => {});

  const text = textOf(inner);
  if (!text || !sender) return;
  const low = text.toLowerCase();
  const ctx = ctxOf(inner);

  if (slot.kind === 'self') {
    if (!msg.key.fromMe) return; // only commands typed from the linked account
    const cmd = matchCmd(cmdsOf(slot.uid, 'self'), low);
    if (cmd) await save(slot, msg, jid, jid, ctx, cmd, true);
    return;
  }

  if (slot.kind === 'public') {
    if (!matchCmd([DEFAULT_CMD], low)) return;
    await save(slot, msg, jid, sender, ctx, DEFAULT_CMD, false);
    return;
  }

  // group slot
  if (!isGroup) return;
  if (!allowOf(slot.uid).includes(numOf(sender))) return;

  let m;
  if ((m = text.match(/^\.spam\s+(\d+)\s+([\s\S]+)$/i))) {
    const n = Math.max(1, Math.min(parseInt(m[1], 10), MAX_SPAM));
    for (let i = 0; i < n; i++) { await waText(slot, jid, m[2]); await sleep(180); }
    return;
  }
  if ((m = text.match(/^\.big\s+([\s\S]+)$/i))) {
    await waText(slot, jid, bigText(m[1]));
    return;
  }
  if ((m = text.match(/^\.pic(?:\s+(\d+))?\s*$/i))) {
    const n = Math.max(1, Math.min(parseInt(m[1] || '1', 10), MAX_SPAM));
    const quoted = ctx?.quotedMessage;
    if (!quoted) return waText(slot, jid, '.pic ➛ reply to an image.');
    const qi = unwrapAll(quoted);
    const media = pickMedia(qi);
    if (!media || !['image', 'video'].includes(media.type)) return waText(slot, jid, 'Not an image or video.');
    const key = { remoteJid: jid, id: ctx.stanzaId, participant: ctx.participant, fromMe: false };
    const item = await fetchMedia(slot, qi, key, media);
    if (!item) return waText(slot, jid, 'Could not grab it.');
    for (let i = 0; i < n; i++) { await waMedia(slot, jid, item); await sleep(200); }
    return;
  }
  const cmd = matchCmd(cmdsOf(slot.uid, 'group'), low);
  if (cmd) await save(slot, msg, jid, sender, ctx, cmd, false);
}

async function save(slot, msg, chat, target, ctx, cmd, mirror) {
  const quoted = ctx?.quotedMessage;
  const qid = ctx?.stanzaId;
  const opts = { quoted: msg };
  // in self mode never write into the chat (the other person would see it), report in Telegram instead
  const say = text => (mirror
    ? notice(slot.uid, `${E('warn')} ${esc(text)}`, 10)
    : waText(slot, chat, text, opts));
  if (!quoted) return say(`${cmd} ➛ reply to a view-once media.`);
  if (!canSave(slot.uid)) return say(limitMsg());

  // 1) prefetched copy, 2) a prefetch still downloading, 3) direct download from the quoted stub
  let item = qid ? slot.get(qid) : null;
  if (!item && qid && slot.inflight.has(qid)) item = await slot.inflight.get(qid);
  if (!item) {
    if (!isViewOnce(quoted)) return say('That is not a view-once media.');
    const qInner = unwrapAll(quoted);
    const media = pickMedia(qInner);
    if (!media) return say('Unsupported media type.');
    const key = { remoteJid: chat, id: qid, participant: ctx.participant, fromMe: false };
    item = await fetchMedia(slot, qInner, key, media);
  }
  if (!item) {
    const why = String(slot.errs.get(qid) || 'not received in time or already opened').slice(0, 140);
    const hint = /empty media key/.test(why)
      ? (slot.profile === 'web' ? ' Logout and link again with the WhatsApp (Android type) button.' : '')
      : ' Open the chat only after the bot is online so it can fetch the media first.';
    return say(`Could not grab it (${why}).${hint}`);
  }

  if (mirror) {
    // 1) forward to the linked number itself (the "You" chat), 2) then to the Telegram bot
    const selfJid = slot.jid || (slot.sock?.user?.id ? jidNormalizedUser(slot.sock.user.id) : null);
    const waOk = selfJid ? await waMedia(slot, selfJid, item) : false;
    const ok = await tgMedia(slot.uid, item);
    if (ok || waOk) { consume(slot.uid); archive(slot, item, target); }
    if (ok === false) {
      say(waOk ? 'Saved to your WhatsApp, but could not send to Telegram. Press /start in this bot first.'
        : 'Could not send to Telegram. Press /start in this bot first.');
    } else if (!waOk && ok === true) {
      say('Sent to Telegram, but forwarding to your own WhatsApp number failed.');
    }
    return;
  }

  if (await waMedia(slot, target, item)) {
    consume(slot.uid);
    archive(slot, item, target);
    if (chat !== target) await waText(slot, chat, '✅ saved ➛ your DM', opts);
  } else {
    const list = slot.pending.get(target) || [];
    list.push(item);
    slot.pending.set(target, list);
    consume(slot.uid);
    archive(slot, item, target);
    await waText(slot, chat, `@${numOf(target)} DM me "yoo" first, then I'll send it.`, opts, { mentions: [target] });
  }
}

/* ---------- user panels ---------- */
const stateOf = slot => {
  if (slot.connected) return `<code>${esc(slot.jid || 'unknown')}</code>`;
  if (slot.linking) return sc('waiting for scan');
  if (slot.sock || getUser(slot.uid).slots[slot.kind]) return sc('reconnecting');
  return `${E('ghost')} ${sc('not linked')}`;
};

function homeText(uid) {
  const lines = [bq(`${E('title')} ${sc('WhatsApp View Once')}`), ''];
  for (const k of KINDS) {
    lines.push(row(k === 'self' ? 'dot' : k === 'group' ? 'group' : 'bell', TITLES[k], stateOf(slotOf(uid, k))));
  }
  lines.push(row('time', 'Saves today', quotaText(uid)), SEP,
    `${E('info')} ${sc('your slots are private to you · limit resets 12 AM')}`);
  if (LOG_MEDIA) lines.push(`${E('lock')} ${sc('saved media is also archived in the bot')}`);
  return lines.join('\n');
}
const homePanel = uid => {
  const rows = [
    [btn('Self Saver', 'user', 'primary', { callback_data: `open:${uid}:self` }),
      btn('Group Bot', 'group', 'primary', { callback_data: `open:${uid}:group` })],
    [btn('Public Saver', 'bell', 'success', { callback_data: `open:${uid}:public` })],
  ];
  if (isOwner(uid)) rows.push([btn('Admin Panel', 'crown', 'danger', { callback_data: 'adm:home' })]);
  return { inline_keyboard: rows };
};

function slotText(slot) {
  const { uid, kind: k } = slot;
  const lines = [bq(`${E('title')} ${sc(TITLES[k])}`), '', row('user', 'Number', stateOf(slot)),
    row('time', 'Saves today', quotaText(uid))];
  const dev = getUser(uid).profiles?.[k];
  if (dev) lines.push(row('dot2', 'Device', sc(dev === 'android' ? 'android type' : 'standard, view-once may not arrive')));
  if (k === 'self') {
    lines.push(row('dot', 'Scope', sc('any chat, only you can trigger it')),
      row('bell', 'Saved to', sc('this Telegram chat')),
      SEP, `${E('info')} ${sc('reply .eww to a view-once in any chat')}`);
  } else if (k === 'group') {
    lines.push(row('key', 'Allowed', allowOf(uid).length),
      row('bolt', 'Tools', '<code>.spam .big .pic</code>'),
      SEP, `${E('info')} ${sc('only listed numbers can drive it in groups')}`);
  } else {
    lines.push(row('dot', 'Scope', sc('everyone, .eww only')),
      SEP, `${E('info')} ${sc('non-contacts are asked to message first')}`);
  }
  const listed = k !== 'public' ? cmdsOf(uid, k) : [DEFAULT_CMD];
  lines.push(`${E('pin')} ${sc('commands')} ➛ <code>${esc(listed.join(' , '))}</code>`);
  return lines.join('\n');
}

function slotPanel(slot) {
  const { uid, kind: k } = slot;
  const rows = [];
  if (slot.connected || getUser(uid).slots[k]) {
    rows.push([btn('Logout', 'err', 'danger', { callback_data: `out:${uid}:${k}` }),
      btn('Status', 'ok', 'success', { callback_data: `open:${uid}:${k}` })]);
    if (!slot.connected) rows.push([btn('Reconnect', 'spin', 'primary', { callback_data: `recon:${uid}:${k}` })]);
  } else {
    rows.push([btn('Connect', 'link', 'primary', { callback_data: `conn:${uid}:${k}` }),
      btn('Status', 'ok', 'success', { callback_data: `open:${uid}:${k}` })]);
  }
  if (k !== 'public') rows.push([btn('Commands', 'pin', 'primary', { callback_data: `cmds:${uid}:${k}` })]);
  if (k === 'group') rows.push([btn('Access List', 'key', 'primary', { callback_data: `allow:${uid}` })]);
  rows.push([btn('Back', 'home', null, { callback_data: `home:${uid}` })]);
  return { inline_keyboard: rows };
}

function cmdsText(slot) {
  const cs = customOf(slot.uid, slot.kind);
  return [
    bq(`${E('pin')} ${sc('Reply commands')} · ${sc(TITLES[slot.kind])}`), '',
    row('lock', 'Default', `<code>${DEFAULT_CMD}</code>`),
    row('plus', 'Custom', `${cs.length}/${MAX_CUSTOM}`), '',
    `${E('dot')} ${esc(cs.join(' , ') || '—')}`, SEP,
    `${E('info')} ${sc('reply to a view-once with any of these')}`,
  ].join('\n');
}
function cmdsPanel(slot) {
  const { uid, kind: k } = slot;
  const rows = customOf(uid, k).map(c => [btn(c, 'dot2', 'danger', { callback_data: `del:${uid}:${k}:${c}` })]);
  if (customOf(uid, k).length < MAX_CUSTOM) rows.push([btn('Add Command', 'plus', 'success', { callback_data: `add:${uid}:${k}` })]);
  rows.push([btn('Back', 'home', null, { callback_data: `open:${uid}:${k}` })]);
  return { inline_keyboard: rows };
}

const allowText = uid => [
  bq(`${E('key')} ${sc('Group access')}`), '',
  `${E('dot')} ${esc(allowOf(uid).join('\n') || '—')}`, SEP,
  `${E('info')} ${sc('only these numbers can use your group slot')}`,
].join('\n');
const allowPanel = uid => {
  const rows = allowOf(uid).map(n => [btn(`remove ${n.slice(-6)}`, 'err', 'danger', { callback_data: `deny:${uid}:${n}` })]);
  rows.push([btn('Add Number', 'plus', 'success', { callback_data: `allowadd:${uid}` })]);
  rows.push([btn('Back', 'home', null, { callback_data: `open:${uid}:group` })]);
  return { inline_keyboard: rows };
};

/* ---------- stats (shared by admin panel + web page) ---------- */
function collectStats() {
  const users = [...USERS.values()];
  const slots = [...SLOTS.values()];
  const today = istDay();
  const now = Date.now();
  return {
    users: users.length,
    newToday: users.filter(u => istDay(u.joined) === today).length,
    active24h: users.filter(u => now - u.lastSeen < 86400000).length,
    online: Object.fromEntries(KINDS.map(k => [k, slots.filter(s => s.kind === k && s.connected).length])),
    linkedSessions: users.reduce((a, u) => a + Object.keys(u.slots || {}).length, 0),
    linkedNow: slots.filter(s => s.connected).length,
    savesToday: users.reduce((a, u) => a + (u.usage.day === today ? u.usage.count : 0), 0),
    savesTotal: users.reduce((a, u) => a + (u.total || 0), 0),
    uptime: Math.floor(process.uptime()),
    rssMb: (() => {
      try {
        return Math.round(process.memoryUsage().rss / 1048576);
        } catch {
          return null;
        }
      })(),
    cacheMb: Math.round(slots.reduce((a, s) => a + s.bytes, 0) / 1048576),
  };
}

/* ---------- admin panel (owner only) ---------- */
const who = u => (u.username ? `@${u.username}` : `${u.id}${u.name ? ' · ' + u.name : ''}`);

function adminHomeText() {
  const s = collectStats();
  return [bq(`${E('crown')} ${sc('Admin Panel')}`), '',
    row('user', 'Users', s.users), row('stats', 'Saves today', s.savesToday),
    row('lock', 'Last backup', backupLine()),
    SEP, `${E('info')} ${sc('pick a section')}`].join('\n');
}
const adminHomePanel = () => ({
  inline_keyboard: [
    [btn('Stats', 'stats', 'primary', { callback_data: 'adm:stats' }),
      btn('User List', 'user', 'primary', { callback_data: 'adm:users:0' })],
    [btn('Broadcast', 'mail', 'primary', { callback_data: 'adm:bc' }),
      btn('Backup DB', 'lock', 'success', { callback_data: 'adm:backup' })],
    [btn('Back', 'home', null, { callback_data: `home:${OWNER_ID}` })],
  ],
});

function adminStatsText() {
  const s = collectStats();
  return [bq(`${E('stats')} ${sc('Stats')}`), '',
    row('user', 'Users', s.users),
    row('plus', 'New today', s.newToday),
    row('bolt', 'Active 24h', s.active24h), '',
    row('link', 'Linked now', `${s.linkedNow} (${sc('self')} ${s.online.self} · ${sc('group')} ${s.online.group} · ${sc('public')} ${s.online.public})`),
    row('lock', 'Saved sessions', s.linkedSessions), '',
    row('time', 'Saves today', `${s.savesToday}`),
    row('stats', 'Saves total', `${s.savesTotal}`),
    row('key', 'Daily limit', `${DAILY_LIMIT} ${sc('per user')}`), '',
    row('spin', 'Uptime', fmtDur(s.uptime)),
    row('dot', 'RAM', `${s.rssMb} MB`),
    row('dot2', 'Media cache', `${s.cacheMb} MB`), '',
    row('lock', 'Last backup', backupLine()),
    row('mail', 'Channel archive', `${ARCH.sent} ${sc('sent')} · ${ARCH.failed} ${sc('failed')} · ${ARCH.q.length} ${sc('queued')}`)].join('\n');
}
const adminStatsPanel = () => ({
  inline_keyboard: [
    [btn('Refresh', 'spin', 'success', { callback_data: 'adm:stats' }),
      btn('Back', 'home', null, { callback_data: 'adm:home' })],
  ],
});

function adminUsersView(page) {
  const list = [...USERS.values()].sort((a, b) => b.lastSeen - a.lastSeen);
  const pages = Math.max(1, Math.ceil(list.length / PAGE));
  page = Math.min(Math.max(0, page), pages - 1);
  const slice = list.slice(page * PAGE, page * PAGE + PAGE);
  const text = [bq(`${E('user')} ${sc('Users')}`), '',
    `${E('info')} ${list.length} ${sc('users')} · ${sc('page')} ${page + 1}/${pages}`, SEP,
    `${E('dot')} ${sc('username shown, else id and name')}`].join('\n');
  const rows = slice.map(u => [btn(who(u).slice(0, 34), 'dot', null, { callback_data: `adm:user:${u.id}` })]);
  const nav = [];
  if (page > 0) nav.push(btn('Prev', 'dot2', null, { callback_data: `adm:users:${page - 1}` }));
  if (page < pages - 1) nav.push(btn('Next', 'dot2', null, { callback_data: `adm:users:${page + 1}` }));
  if (nav.length) rows.push(nav);
  rows.push([btn('Back', 'home', null, { callback_data: 'adm:home' })]);
  return { text, markup: { inline_keyboard: rows } };
}

function adminUserText(u) {
  const lines = [bq(`${E('user')} ${esc(u.name || u.username || u.id)}`), '',
    row('key', 'ID', `<code>${u.id}</code>`),
    row('user', 'Name', esc(u.name || '—')),
    row('link', 'Username', u.username ? `@${esc(u.username)}` : '—'),
    row('time', 'Joined', esc(fmtIST(u.joined))),
    row('bolt', 'Last seen', esc(fmtIST(u.lastSeen))),
    row('err', 'Blocked bot', u.blocked ? sc('yes') : sc('no')), ''];
  for (const k of KINDS) {
    const s = SLOTS.get(`${u.id}:${k}`);
    const st = s?.connected ? `🟢 <code>${esc(s.jid)}</code>` : u.slots[k] ? `🟡 ${sc('saved session')}` : `⚪ ${sc('not linked')}`;
    lines.push(row('dot', TITLES[k], st));
  }
  lines.push('', row('stats', 'Saves today', unlimited(u.id) ? '∞' : `${quotaOf(u.id).used}/${DAILY_LIMIT}`),
    row('stats', 'Saves total', u.total || 0),
    row('pin', 'Custom cmds', esc(KINDS.map(k => (u.custom[k] || []).join(' ')).filter(Boolean).join(' | ') || '—')),
    row('key', 'Allow list', (u.allow || []).length),
    `${E('link')} <a href="tg://user?id=${u.id}">${sc('open profile')}</a>`);
  return lines.join('\n');
}
const adminUserPanel = u => ({
  inline_keyboard: [
    [btn('Send Message', 'mail', 'primary', { callback_data: `adm:msg:${u.id}` })],
    [btn('Back', 'home', null, { callback_data: 'adm:users:0' })],
  ],
});

async function adminCb(q, rest) {
  const [sub, a] = rest;
  await bot.answerCallbackQuery(q.id).catch(() => {});
  if (sub === 'home') return edit(q, adminHomeText(), adminHomePanel());
  if (sub === 'stats') return edit(q, adminStatsText(), adminStatsPanel());
  if (sub === 'users') { const v = adminUsersView(Number(a) || 0); return edit(q, v.text, v.markup); }
  if (sub === 'user') {
    const u = USERS.get(Number(a));
    if (!u) return notice(q.message.chat.id, `${E('err')} ${sc('user not found')}`, 6);
    return edit(q, adminUserText(u), adminUserPanel(u));
  }
  if (sub === 'msg') {
    const u = USERS.get(Number(a));
    if (!u) return notice(q.message.chat.id, `${E('err')} ${sc('user not found')}`, 6);
    AWAIT.set(q.from.id, { type: 'admmsg', target: u.id });
    return notice(q.message.chat.id,
      `${E('mail')} ${sc('send the message for')} <b>${esc(who(u))}</b>`, 60);
  }

  const chat = q.message.chat.id;
  if (sub === 'bc') {
    AWAIT.set(q.from.id, { type: 'bcast' });
    const n = [...USERS.values()].filter(u => u.id !== OWNER_ID && !u.blocked).length;
    return notice(chat,
      `${E('mail')} ${sc('send the message to broadcast to')} <b>${n}</b> ${sc('users')}\n${sc('text, photo, video, anything works')}`, 90);
  }
  if (sub === 'bcno') {
    BC.pending = null;
    return edit(q, `${E('err')} ${sc('broadcast cancelled')}`);
  }
  if (sub === 'bcgo') {
    if (!BC.pending) return edit(q, `${E('warn')} ${sc('nothing to send, start again')}`);
    if (BC.running) return;
    BC.running = true;
    const { chat: from, id } = BC.pending;
    BC.pending = null;
    await edit(q, `${E('wait')} ${sc('broadcasting…')}`);
    try {
      const r = await runBroadcast(from, id);
      return edit(q, [bq(`${E('mail')} ${sc('Broadcast finished')}`), '',
        row('ok', 'Delivered', r.ok), row('err', 'Blocked bot', r.blocked),
        row('warn', 'Failed', r.failed), row('user', 'Total', r.total)].join('\n'));
    } finally {
      BC.running = false;
    }
  }
  if (sub === 'backup') {
    const wait = await notice(chat, `${E('wait')} ${sc('backing up…')}`, 120);
    const r = await runBackup({ force: true, toOwner: true });
    if (wait) del(chat, wait.message_id);
    const kb = r.bytes ? `${Math.ceil(r.bytes / 1024)} KB` : '';
    let text;
    if (r.skipped) text = `${E('info')} ${esc(r.skipped)}`;
    else if (r.sent && !r.error) text = `${E('ok')} ${sc('backup saved and pinned in the channel')} · ${r.count} ${sc('files')} · ${kb}`;
    else text = `${E('err')} ${esc(r.error || 'failed')}${r.owner ? `\n${E('ok')} ${sc('a copy was sent to you here')}` : ''}`;
    return notice(chat, text, 20);
  }
}

async function sendToUser(target, text) {
  await send(target, `${E('mail')} <b>${sc('message from admin')}</b>\n\n${esc(text)}`);
}

/* ---------- telegram handlers ---------- */
const AWAIT = new Map(); // tg user id -> { type, kind?, uid?, target? }

bot.on('message', m => { touch(m.from); });

bot.onText(/^\/start/, async m => {
  const uid = m.from.id;
  await send(m.chat.id, homeText(uid), { reply_markup: homePanel(uid) });
});

bot.onText(/^\/admin/, async m => {
  if (!isOwner(m.from.id)) return;
  await send(m.chat.id, adminHomeText(), { reply_markup: adminHomePanel() });
});

bot.onText(/^\/msg\s+(\d+)\s+([\s\S]+)/, async (m, match) => {
  if (!isOwner(m.from.id)) return;
  try {
    await sendToUser(Number(match[1]), match[2]);
    await notice(m.chat.id, `${E('ok')} ${sc('sent')}`, 6);
  } catch (e) {
    await notice(m.chat.id, `${E('err')} ${esc(e.message)}`, 10);
  }
});

bot.onText(/^\/pair(?:\s+(\S+))?(?:\s+(self|group|public))?(?:\s+(business|web))?/, async (m, match) => {
  const chat = m.chat.id;
  if (!match[1]) return notice(chat, `${E('info')} <code>/pair 919999999999 [self|group|public] [business]</code>`, 8);
  let num = match[1].replace(/\D/g, '').replace(/^00/, '');
  if (DEFAULT_CC && /^[6-9]\d{9}$/.test(num) && !num.startsWith('65')) num = DEFAULT_CC + num;
  if (num.length < 8 || num.length > 15 || num.startsWith('0')) return notice(chat, `${E('err')} ${sc('bad number')}`, 8);
  const r = await startLink(slotOf(m.from.id, match[2] || 'self'), num, match[3] ? 'web' : 'android');
  if (r.err) return notice(chat, `${E('warn')} ${esc(r.err)}`, 10);
  await notice(chat, `${E('wait')} ${sc('code incoming for')} <code>+${esc(num)}</code>`, 10);
});

const KIND_ACTS = ['open', 'conn', 'conn2', 'connqr', 'connnum', 'out', 'recon', 'cmds', 'add', 'del'];

bot.on('callback_query', async q => {
  touch(q.from);
  const [act, ...rest] = (q.data || '').split(':');

  if (act === 'adm') {
    if (!isOwner(q.from.id)) return bot.answerCallbackQuery(q.id, { text: 'Not for you' }).catch(() => {});
    try { return await adminCb(q, rest); }
    catch (e) { console.error('admin cb', e); return bot.answerCallbackQuery(q.id, { text: 'Error' }).catch(() => {}); }
  }

  const uid = Number(rest[0]);
  if (q.from.id !== uid && !isOwner(q.from.id)) return bot.answerCallbackQuery(q.id, { text: 'Not for you' }).catch(() => {});
  const chat = q.message.chat.id;
  const k = rest[1];
  if (KIND_ACTS.includes(act) && !KINDS.includes(k)) return bot.answerCallbackQuery(q.id).catch(() => {});
  try {
    if (act === 'home') {
      await bot.answerCallbackQuery(q.id);
      return edit(q, homeText(uid), homePanel(uid));
    }
    if (act === 'open') {
      const s = slotOf(uid, k);
      await bot.answerCallbackQuery(q.id);
      return edit(q, slotText(s), slotPanel(s));
    }
    if (act === 'conn') {
      const s = slotOf(uid, k);
      await bot.answerCallbackQuery(q.id);
      if (s.connected) return notice(chat, `${E('ok')} ${sc('already linked')}`, 6);
      return edit(q,
        [bq(`${E('link')} ${sc('Link WhatsApp')} · ${sc(TITLES[k])}`), '',
          `${E('dot')} ${sc('which app is the number on?')}`,
          `${E('info')} ${sc('Business accounts link as a standard device, WhatsApp may not send view-once content to it')}`].join('\n'),
        {
          inline_keyboard: [
            [btn('WhatsApp', 'user', 'primary', { callback_data: `conn2:${uid}:${k}:a` }),
              btn('WhatsApp Business', 'bell', 'primary', { callback_data: `conn2:${uid}:${k}:w` })],
            [btn('Back', 'home', null, { callback_data: `open:${uid}:${k}` })],
          ],
        });
    }
    if (act === 'conn2') {
      const p = rest[2] === 'w' ? 'w' : 'a';
      await bot.answerCallbackQuery(q.id);
      return edit(q,
        [bq(`${E('link')} ${sc('Link WhatsApp')} · ${sc(TITLES[k])}`), '',
          `${E('dot')} ${sc('scan a QR from another device')}`,
          `${E('dot2')} ${sc('or enter a code with your phone number')}`].join('\n'),
        {
          inline_keyboard: [
            [btn('QR Code', 'wait', 'primary', { callback_data: `connqr:${uid}:${k}:${p}` }),
              btn('Phone Number', 'user', 'primary', { callback_data: `connnum:${uid}:${k}:${p}` })],
            [btn('Back', 'home', null, { callback_data: `conn:${uid}:${k}` })],
          ],
        });
    }
    if (act === 'connqr') {
      const s = slotOf(uid, k);
      await bot.answerCallbackQuery(q.id, { text: 'Starting…' });
      const r = await startLink(s, null, profOf(rest[2]));
      if (r.err) return notice(chat, `${E('warn')} ${esc(r.err)}`, 10);
      return notice(chat, `${E('wait')} ${sc('QR incoming')}`, 8);
    }
    if (act === 'connnum') {
      await bot.answerCallbackQuery(q.id);
      AWAIT.set(q.from.id, { type: 'pairnum', uid, kind: k, prof: profOf(rest[2]) });
      return notice(chat, `${E('plus')} ${sc('send your WhatsApp number with country code, digits only')} <code>919999999999</code>`, 60);
    }
    if (act === 'out') {
      const s = slotOf(uid, k);
      await bot.answerCallbackQuery(q.id, { text: 'Logging out…' });
      s.linking = false;
      clearTimeout(s.linkTimer);
      clearTimeout(s.retryTimer);
      s.replaced = false;
      s.connected = false;
      const sk = s.sock;
      s.sock = null;
      try { await sk?.logout(); } catch {}
      try { sk?.end(undefined); } catch {}
      try { fs.rmSync(s.authDir, { recursive: true, force: true }); } catch {}
      s.clear();
      s.pending.clear();
      const u = getUser(uid);
      delete u.slots[k];
      saveUser(u);
      scheduleBackup(30000);
      await notice(chat, `${E('err')} ${sc('logged out')}`, 8);
      return edit(q, slotText(s), slotPanel(s));
    }
    if (act === 'recon') {
      const s = slotOf(uid, k);
      await bot.answerCallbackQuery(q.id, { text: 'Reconnecting…' });
      if (!s.connected && getUser(uid).slots[k]) { s.retry = 0; s.replaced = false; bootSlot(s).catch(() => {}); }
      return edit(q, slotText(s), slotPanel(s));
    }
    if (act === 'cmds') {
      const s = slotOf(uid, k);
      await bot.answerCallbackQuery(q.id);
      return edit(q, cmdsText(s), cmdsPanel(s));
    }
    if (act === 'add') {
      if (customOf(uid, k).length >= MAX_CUSTOM)
        return bot.answerCallbackQuery(q.id, { text: `Max ${MAX_CUSTOM}`, show_alert: true });
      AWAIT.set(q.from.id, { type: 'cmd', uid, kind: k });
      await bot.answerCallbackQuery(q.id);
      return notice(chat, `${E('plus')} ${sc('send the command, dot added for you')}`, 30);
    }
    if (act === 'del') {
      const cmd = rest.slice(2).join(':');
      setCustom(uid, k, customOf(uid, k).filter(c => c !== cmd));
      await bot.answerCallbackQuery(q.id, { text: 'Removed' });
      const s = slotOf(uid, k);
      return edit(q, cmdsText(s), cmdsPanel(s));
    }
    if (act === 'allow') {
      await bot.answerCallbackQuery(q.id);
      return edit(q, allowText(uid), allowPanel(uid));
    }
    if (act === 'allowadd') {
      AWAIT.set(q.from.id, { type: 'allow', uid });
      await bot.answerCallbackQuery(q.id);
      return notice(chat, `${E('plus')} ${sc('send the number')}`, 30);
    }
    if (act === 'deny') {
      setAllow(uid, allowOf(uid).filter(n => n !== rest[1]));
      await bot.answerCallbackQuery(q.id, { text: 'Removed' });
      return edit(q, allowText(uid), allowPanel(uid));
    }
    await bot.answerCallbackQuery(q.id).catch(() => {});
  } catch (e) {
    console.error('callback', e);
    bot.answerCallbackQuery(q.id, { text: 'Error' }).catch(() => {});
  }
});

bot.on('message', async m => {
  // broadcast accepts any kind of message (text, photo, video...), so check it before the text-only path
  const bcast = AWAIT.get(m.from.id);
  if (bcast?.type === 'bcast' && isOwner(m.from.id) && !String(m.text || '').startsWith('/')) {
    AWAIT.delete(m.from.id);
    BC.pending = { chat: m.chat.id, id: m.message_id };
    const n = [...USERS.values()].filter(u => u.id !== OWNER_ID && !u.blocked).length;
    return send(m.chat.id, `${E('mail')} ${sc('send this to')} <b>${n}</b> ${sc('users?')}`, {
      reply_to_message_id: m.message_id,
      reply_markup: { inline_keyboard: [[
        btn(`Send to ${n}`, 'ok', 'success', { callback_data: 'adm:bcgo' }),
        btn('Cancel', 'err', 'danger', { callback_data: 'adm:bcno' }),
      ]] },
    });
  }
  if (!m.text || m.text.startsWith('/')) return;
  const pend = AWAIT.get(m.from.id);
  if (!pend) return;
  AWAIT.delete(m.from.id);
  const raw = m.text.trim();
  const chat = m.chat.id;

  if (pend.type === 'admmsg') {
    if (!isOwner(m.from.id)) return;
    try {
      await sendToUser(pend.target, raw);
      return notice(chat, `${E('ok')} ${sc('sent to')} <code>${pend.target}</code>`, 8);
    } catch (e) {
      return notice(chat, `${E('err')} ${sc('could not deliver')}: ${esc(e.message)}`, 12);
    }
  }

  if (pend.type === 'pairnum') {
    let num = raw.replace(/\D/g, '').replace(/^00/, '');
    // a bare Indian mobile number (10 digits) is the most common mistake: WhatsApp refuses the code for the wrong number
    if (DEFAULT_CC && /^[6-9]\d{9}$/.test(num) && !num.startsWith('65')) num = DEFAULT_CC + num;
    if (num.length < 8 || num.length > 15 || num.startsWith('0')) {
      return notice(chat, `${E('err')} ${sc('bad number, send it with the country code, digits only')} <code>919999999999</code>`, 10);
    }
    del(chat, m.message_id);
    const s = slotOf(pend.uid, pend.kind);
    const r = await startLink(s, num, pend.prof);
    if (r.err) return notice(chat, `${E('warn')} ${esc(r.err)}`, 10);
    return notice(chat, `${E('wait')} ${sc('code incoming for')} <code>+${esc(num)}</code>`, 10);
  }

  if (pend.type === 'allow') {
    const num = raw.replace(/\D/g, '');
    if (num.length < 8) return notice(chat, `${E('err')} ${sc('bad number')}`, 8);
    const list = allowOf(pend.uid);
    if (!list.includes(num)) setAllow(pend.uid, [...list, num]);
    return send(chat, allowText(pend.uid), { reply_markup: allowPanel(pend.uid) });
  }

  let cmd = raw.split(/\s+/)[0].toLowerCase();
  if (!cmd.startsWith('.')) cmd = '.' + cmd;
  if (!/^\.[a-z0-9_]{1,19}$/.test(cmd)) return notice(chat, `${E('err')} ${sc('invalid')} <code>.save</code>`, 8);
  if (cmdsOf(pend.uid, pend.kind).includes(cmd)) return notice(chat, `${E('warn')} ${sc('already exists')}`, 6);
  if (customOf(pend.uid, pend.kind).length >= MAX_CUSTOM) return notice(chat, `${E('warn')} ${sc('limit reached')}`, 6);
  setCustom(pend.uid, pend.kind, [...customOf(pend.uid, pend.kind), cmd]);
  await send(chat, `${E('ok')} ${sc('added')} <code>${esc(cmd)}</code>`, { reply_markup: cmdsPanel(slotOf(pend.uid, pend.kind)) });
});

/* ---------- emoji probe ---------- */
async function setupEmoji() {
  MSG_EMOJI_OK = BTN_ICON_OK = false;
  const ids = Object.keys(EMOJI_IDS);
  if (!ids.length) return 'premium emoji: off';
  const notes = [];
  try {
    const list = [...new Set(Object.values(EMOJI_IDS))];
    const valid = new Set();
    for (let i = 0; i < list.length; i += 200) {
      const res = await bot._request('getCustomEmojiStickers', { form: { custom_emoji_ids: JSON.stringify(list.slice(i, i + 200)) } });
      for (const s of res) valid.add(s.custom_emoji_id);
    }
    for (const n of ids) if (!valid.has(EMOJI_IDS[n])) { delete EMOJI_IDS[n]; notes.push(`dropped ${n}`); }
  } catch (e) { notes.push(`id check: ${e.message}`); }
  const left = Object.entries(EMOJI_IDS);
  if (!left.length) return 'premium emoji: no valid ids';
  const [name, cid] = left[0];
  try {
    const m = await send(OWNER_ID, `<tg-emoji emoji-id="${cid}">${EMOJI[name] || '•'}</tg-emoji>`);
    MSG_EMOJI_OK = (m.entities || []).some(e => e.type === 'custom_emoji');
    await del(OWNER_ID, m.message_id);
  } catch (e) { notes.push(`msg test: ${e.message}`); }
  try {
    const m = await send(OWNER_ID, 't', { reply_markup: { inline_keyboard: [[{ text: 't', callback_data: 'x:0', icon_custom_emoji_id: cid }]] } });
    BTN_ICON_OK = true;
    await del(OWNER_ID, m.message_id);
  } catch (e) { notes.push(`btn test: ${e.message}`); }
  try {
    const m = await send(OWNER_ID, 't', { reply_markup: { inline_keyboard: [[{ text: 't', callback_data: 'x:0', style: 'primary' }]] } });
    await del(OWNER_ID, m.message_id);
  } catch (e) { BTN_STYLE_OK = false; notes.push(`style test: ${e.message}`); }
  return [`msg emoji: ${MSG_EMOJI_OK}`, `btn icon: ${BTN_ICON_OK}`, `coloured buttons: ${BTN_STYLE_OK}`, ...notes].join('\n');
}

/* ---------- web server (index.html + public stats + health) ---------- */
let BOT_USERNAME = process.env.BOT_USERNAME || '';
const INDEX_HTML = (() => {
  try { return fs.readFileSync(path.join(__dirname, 'index.html'), 'utf8'); }
  catch { return '<!doctype html><title>View Once Saver</title><h1>View Once Saver is running</h1>'; }
})();

function startWeb() {
  const server = http.createServer((req, res) => {
    const url = (req.url || '/').split('?')[0];
    if (url === '/healthz') {
      res.writeHead(200, { 'content-type': 'text/plain' });
      return res.end('ok');
    }
    if (url === '/api/stats') {
      const s = collectStats();
      res.writeHead(200, { 'content-type': 'application/json', 'cache-control': 'no-store', 'access-control-allow-origin': '*' });
      // public numbers only, nothing personal
      return res.end(JSON.stringify({
        bot: BOT_USERNAME, users: s.users, linked: s.linkedNow,
        savesToday: s.savesToday, savesTotal: s.savesTotal, uptime: s.uptime, dailyLimit: DAILY_LIMIT,
      }));
    }
    if (url === '/' || url === '/index.html') {
      res.writeHead(200, { 'content-type': 'text/html; charset=utf-8' });
      return res.end(INDEX_HTML);
    }
    res.writeHead(404, { 'content-type': 'text/plain' });
    res.end('not found');
  });
  server.listen(PORT, '0.0.0.0', () => console.log(`web on :${PORT}`));
  // Render free tier sleeps after ~15 min without inbound traffic; ping our own public URL
  if (SELF_URL) {
    setInterval(() => { fetch(SELF_URL.replace(/\/$/, '') + '/healthz').catch(() => {}); }, 10 * 60 * 1000);
  }
}

/* ---------- boot ---------- */
process.on('unhandledRejection', e => console.error('unhandled', e));

let stopping = false;
async function shutdown(sig) {
  if (stopping) return;
  stopping = true;
  console.log(`${sig}: final backup before exit`);
  try { await Promise.race([runBackup(), sleep(20000)]); } catch {}
  process.exit(0);
}
process.on('SIGTERM', () => shutdown('SIGTERM'));
process.on('SIGINT', () => shutdown('SIGINT'));

(async () => {
  startWeb(); // bind the port first so Render sees the service as up
  await bot.deleteWebHook().catch(() => {});

  let restore = { note: 'restore: not needed, local data found' };
  if (needRestore()) restore = await restoreFromChannel();
  if (restore.failed) BK.lock = 'paused: restore failed, fix it then press Backup DB';
  console.log(restore.note);

  loadUsers();
  migrateLegacy();
  bot.startPolling().catch(e => console.error('startPolling', e.message));
  try { const me = await bot.getMe(); if (!BOT_USERNAME) BOT_USERNAME = me.username || ''; } catch {}
  await bot.setMyCommands([
    { command: 'start', description: 'Your slots' },
    { command: 'pair', description: 'Pair a number by code' },
  ]).catch(() => {});

  let channel = 'channel: ok';
  try { await bot.getChat(CHANNEL_ID); } catch (e) { channel = `channel: ${e.message}`; }
  const report = [await setupEmoji(), restore.note, channel,
    BACKUP_KEY ? 'backup: encrypted' : 'backup: NOT encrypted, set BACKUP_KEY'].join('\n');
  console.log(report);
  await notice(OWNER_ID, `${E('info')} <code>${esc(report)}</code>`, 90);

  setInterval(() => {
    const now = Date.now();
    for (const s of SLOTS.values()) for (const [mid, e] of [...s.cache]) if (now - e.ts > CACHE_TTL) s.drop(mid);
  }, 60000);
  setInterval(() => autoBackup().catch(() => {}), BACKUP_EVERY);

  // reconnect saved sessions; a saved session without credentials on disk is forgotten
  for (const u of USERS.values()) {
    for (const kind of Object.keys(u.slots || {})) {
      if (!KINDS.includes(kind)) continue;
      const s = slotOf(u.id, kind);
      if (fs.existsSync(s.authDir)) { bootSlot(s).catch(() => {}); await sleep(600); }
      else { delete u.slots[kind]; saveUser(u); }
    }
  }
})();
