'use strict';
/* ============================================================================
 *  سرور بازی ۸۰٪ — نسخهٔ مقاوم‌شده برای انتشار
 *  - توکن نشست (pid در ack) جدا از شناسهٔ عمومی بازیکن (id در state) است
 *  - محدودیت نرخ برای همهٔ رویدادها، محدودیت اتصال و حدس کد به‌ازای IP
 *  - هدرهای امنیتی + CSP (با هش اسکریپت‌های inline)، چک Origin، بافر کوچک
 *  - فشرده‌سازی و کش استاتیک، healthcheck، لاگ ساختاریافته، خاموشی تمیز
 *  - try/catch روی همهٔ هندلرها و تایمرها + بازیابی اتاق خراب
 * ========================================================================== */
const fs = require('fs');
const path = require('path');
const http = require('http');
const zlib = require('zlib');
const crypto = require('crypto');
const { monitorEventLoopDelay } = require('perf_hooks');
const express = require('express');
const { Server } = require('socket.io');

/* ---------- تنظیمات (همه با متغیر محیطی قابل تغییرند) ---------- */
const envNum = (k, d) => { const v = Number(process.env[k]); return Number.isFinite(v) && v > 0 ? v : d; };
const PORT = envNum('PORT', 3000);
const HOST = process.env.HOST || '0.0.0.0';
const MAX_ROOMS = envNum('MAX_ROOMS', 1500);
const MAX_CONN = envNum('MAX_CONN', 3000);
const MAX_CONN_PER_IP = envNum('MAX_CONN_PER_IP', 25); // پشت NAT موبایل چند نفر یک IP دارند
const TRUST_HOPS = Math.floor(Number(process.env.TRUST_PROXY)) || 0; // تعداد پراکسی‌های مورد اعتماد (nginx/cloudflare = 1)
const ALLOWED_ORIGINS = (process.env.ALLOWED_ORIGINS || '').split(',').map((s) => s.trim().toLowerCase()).filter(Boolean);
const IDLE_ROOM_MS = envNum('IDLE_ROOM_MS', 15 * 60 * 1000); // اتاق لابی/پایان‌بازی بدون هیچ فعالیتی

/* ---------- ثابت‌های بازی (بدون تغییر) ---------- */
const PICK_MS = 120000, COUNT_MS = 3000, REVEAL_MS = 13000, RESULT_MS = 10000;
const RULE_NO_OUT_MS = 3000;
const GRACE_MS = 60000;
const RULE_AFTER_OUT_MS = 3600 + 5000 + 500;
const RULE_BASE_MS = 7000, RULE_EACH_MS = 3000;
const OUT_SCORE = -(Number(process.env.OUT_SCORE) || 10),
  MAX_PLAYERS = 8, MIN_PLAYERS = 3;
const AFK_SOFT = 2;      // بعد از ۲ دور پشت‌سرهم بی‌عددی، بقیه منتظرش نمی‌مانند
const AFK_HARD = 3;      // بعد از ۳ دور پشت‌سرهم، از بازی حذف می‌شود
const AFK_WAIT_MS = 10000; // وقتی همه‌ی غیرغایب‌ها قفل کرده‌اند، به غایب‌ها این‌قدر فرصت می‌دهیم

const rooms = new Map();
let totalConns = 0;
let shuttingDown = false;

/* ---------- لاگ ---------- */
function log(level, msg, err) {
  const line = { t: new Date().toISOString(), l: level, m: msg };
  if (err) line.e = err && err.stack ? String(err.stack).split('\n').slice(0, 4).join(' | ') : String(err);
  (level === 'error' ? console.error : console.log)(JSON.stringify(line));
}

/* ---------- ابزارها ---------- */
const has = (room, k) => room.rules.includes(k);
const rid = () => crypto.randomBytes(6).toString('hex');       // شناسهٔ عمومی بازیکن (در state دیده می‌شود)
const newToken = () => crypto.randomBytes(24).toString('hex'); // توکن مخفی نشست (فقط به خود بازیکن می‌رسد)
const safeEq = (a, b) => {
  if (typeof a !== 'string' || typeof b !== 'string') return false;
  const x = Buffer.from(a), y = Buffer.from(b);
  return x.length === y.length && crypto.timingSafeEqual(x, y);
};
const INVIS = /[\u0000-\u001F\u007F-\u009F\u200B\u200D-\u200F\u202A-\u202E\u2066-\u2069\uFEFF]/g;
const seg = typeof Intl !== 'undefined' && typeof Intl.Segmenter === 'function' ? new Intl.Segmenter(undefined, { granularity: 'grapheme' }) : null;
// برش بر اساس «نویسهٔ دیداری» (ایموجی و حروف ترکیبی نصفه نمی‌شوند)
const clip = (s, n) => {
  const cps = Array.from(s).slice(0, n * 4).join('');
  return seg ? Array.from(seg.segment(cps), (x) => x.segment).slice(0, n).join('') : Array.from(cps).slice(0, n).join('');
};
const cleanName = (n) => clip(String(n == null ? '' : n).slice(0, 200).replace(INVIS, '').replace(/(\p{M}{2})\p{M}+/gu, '$1').replace(/\s+/g, ' ').trim(), 14).trim();
const cleanCode = (v) => String(v == null ? '' : v).slice(0, 16).toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 4);
const faDigits = (n) => String(n).replace(/\d/g, (d) => '۰۱۲۳۴۵۶۷۸۹'[d]);

function newCode() {
  const c = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
  for (let tries = 0; tries < 200; tries++) {
    let s = '';
    for (let i = 0; i < 4; i++) s += c[crypto.randomInt(c.length)];
    if (!rooms.has(s)) return s;
  }
  return null;
}

/* ---------- IP، محدودیت‌ها و ضد سوءاستفاده ---------- */
const ips = new Map();
function ipSt(ip) {
  let s = ips.get(ip);
  if (!s) { s = { conns: 0, hardUntil: 0, guessUntil: 0, fails: [], cn: [], evT: 0, evN: 0 }; ips.set(ip, s); }
  return s;
}
function ipOf(req) {
  let ip = (req.socket && req.socket.remoteAddress) || '';
  if (TRUST_HOPS) {
    const xf = String(req.headers['x-forwarded-for'] || '').split(',').map((s) => s.trim()).filter(Boolean);
    if (xf.length) ip = xf[Math.max(0, xf.length - TRUST_HOPS)];
  }
  return String(ip).replace(/^::ffff:/, '').slice(0, 64) || 'unknown';
}
function hardBlock(ip, ms, why) {
  const s = ipSt(ip);
  s.hardUntil = Date.now() + ms;
  log('warn', 'ip blocked ' + ip + ' for ' + Math.round(ms / 1000) + 's: ' + why);
}
// حدس کد اتاق / توکن: ۱۰ شکست در دقیقه ⇒ ۶۰ ثانیه قفل
function guessWait(ip) {
  const s = ipSt(ip), now = Date.now();
  return s.guessUntil > now ? Math.ceil((s.guessUntil - now) / 1000) : 0;
}
function failGuess(ip) {
  const s = ipSt(ip), now = Date.now();
  s.fails = s.fails.filter((t) => now - t < 60000);
  s.fails.push(now);
  if (s.fails.length >= 10) { s.guessUntil = now + 60000; s.fails = []; }
}
// سقف نرخ هر رویداد برای هر سوکت (پنجرهٔ ثابت)
const LIM = {
  create: [3, 10000], join: [8, 10000], list: [4, 5000], resume: [4, 10000], setpub: [6, 5000],
  chat: [14, 10000], ready: [10, 5000], emblem: [8, 5000], kick: [10, 5000], newcode: [3, 10000],
  lock: [8, 5000], again: [10, 5000], leave: [5, 5000],
};
function allow(sock, ev, max, win) {
  const now = Date.now();
  const b = sock.rl[ev] || (sock.rl[ev] = { t: now, n: 0 });
  if (now - b.t >= win) { b.t = now; b.n = 0; }
  b.n++;
  if (b.n > max) {
    sock.viol++;
    if (sock.viol > 120) { hardBlock(sock.ip, 2 * 60000, 'event flood'); sock.disconnect(true); }
    return false;
  }
  return true;
}
function ipEventOk(sock) {
  const s = ipSt(sock.ip), now = Date.now();
  if (now - s.evT > 10000) { s.evT = now; s.evN = 0; }
  if (++s.evN > 800) { hardBlock(sock.ip, 5 * 60000, 'ip event flood'); sock.disconnect(true); return false; }
  return true;
}
function safeAck(ack, v) { try { ack(v); } catch (e) { log('error', 'ack failed', e); } }

/* ---------- مدل بازی ---------- */
const EMB_N = 46;
const CHAT_EMO_N = 14, CHAT_KEEP = 60, CHAT_MAX = 80;

function addPlayer(room, sid, name, emb, ip) {
  const taken = new Set(room.players.map((x) => x.emb));
  let e = Number.isInteger(emb) && emb >= 0 && emb < EMB_N ? emb : crypto.randomInt(EMB_N);
  for (let k = 0; k < EMB_N && taken.has(e); k++) e = (e + 1) % EMB_N;
  const p = {
    emb: e, id: rid(), tok: newToken(), ip, left: false, afkN: 0,
    sid, name, score: 0, alive: true, pick: null, locked: false, ready: false, again: false,
    delta: null, connected: true, hue: crypto.randomInt(360), rm: null, outRound: null,
  };
  room.players.push(p);
  return p;
}

function later(room, ms, fn) {
  clearTimeout(room.timer);
  room.phaseStart = Date.now();
  room.deadline = room.phaseStart + ms;
  room.timer = setTimeout(() => guard(room, fn), ms);
}
// اجرای تایمر با حفاظ: خطا اتاق را قفل نمی‌کند
function guard(room, fn) {
  if (room.dead) return;
  try { fn(); } catch (e) { log('error', 'timer failure in room ' + room.code, e); recover(room); }
}
function recover(room) {
  if (room.dead) return;
  try { endGame(room); }
  catch (e2) { log('error', 'recover failed in room ' + room.code, e2); destroyRoom(room, 'در بازی خطایی رخ داد و اتاق بسته شد. دوباره یک بازی بساز.'); }
}
function destroyRoom(room, msg) {
  if (room.dead) return;
  room.dead = true;
  clearTimeout(room.timer);
  clearTimeout(room.delTimer);
  for (const p of room.players) {
    clearTimeout(p.rm);
    const s = p.sid && io.sockets.sockets.get(p.sid);
    if (s) { s.data = {}; if (msg) s.emit('roomerr', msg); }
  }
  if (rooms.get(room.code) === room) rooms.delete(room.code);
}

const SHOW_PICKS = ['reveal', 'result', 'over'];

function view(room, me) {
  const showPicks = SHOW_PICKS.includes(room.phase);
  return {
    code: room.code,
    pub: !!room.pub,
    phase: room.phase,
    round: room.round,
    deadline: room.deadline,
    phaseStart: room.phaseStart || 0,
    now: Date.now(),
    host: room.hostId === me.id,
    you: me.id,
    winnerId: room.winnerId,
    drawIds: room.drawIds || [],
    stallEnd: room.phase === 'over' && (room.stallN || 0) >= 3,
    rules: room.rules,
    fresh: room.phase === 'rule' ? room.announce : [],
    reveal: showPicks ? room.reveal : null,
    players: room.players.map((p) => ({
      id: p.id, name: p.name, score: p.score, alive: p.alive, locked: p.locked,
      connected: p.connected, hue: p.hue, emb: p.emb, ready: p.ready, again: p.again,
      pick: showPicks || p.id === me.id ? p.pick : null,
      delta: room.phase === 'result' || room.phase === 'over' ? p.delta : null,
      out: p.outRound,
      sd: room.phase === 'over' && (room.stallN || 0) >= 3 ? Math.round((p.sd || 0) * 100) / 100 : null,
    })),
  };
}

function emit(room) {
  if (room.dead) return;
  for (const p of room.players) {
    if (p.connected && p.sid) io.to(p.sid).emit('state', view(room, p));
  }
}

function resetForRound(room) {
  for (const p of room.players) { p.pick = null; p.locked = false; p.delta = null; }
  room.reveal = null;
}

function nextRound(room) {
  room.round++;
  resetForRound(room);
  room.phase = 'countdown';
  later(room, COUNT_MS, () => startPick(room));
  emit(room);
}

function startPick(room) {
  room.phase = 'pick';
  later(room, PICK_MS, () => resolve(room));
  emit(room);
  checkAllLocked(room); // اگر همه قبلاً غایب/قطع‌اند منتظر نمی‌مانیم
}

function activate(room, id) { room.rules.push(id); }

function queueRules(room, n, aliveNow) {
  if (aliveNow <= 1 || n <= 0) return;
  if (aliveNow === 3 && !has(room, 'exact') && !room.pending.includes('exact')) room.pending.push('exact');
  if (aliveNow === 2 && !has(room, 'duel') && !room.pending.includes('duel')) room.pending.push('duel');
}

function advance(room) {
  if (room.pending.length) startRule(room);
  else nextRound(room);
}

function startRule(room) {
  const ids = room.pending.splice(0, 3);
  for (const id of ids) activate(room, id);
  room.announce = ids;
  room.phase = 'rule';
  later(room, RULE_BASE_MS + ids.length * RULE_EACH_MS, () => endRule(room));
  emit(room);
}

function endRule(room) {
  if (room.phase !== 'rule') return;
  room.announce = [];
  if (room.players.filter((p) => p.alive).length <= 1) return endGame(room);
  nextRound(room);
}

function resolve(room) {
  if (room.phase !== 'pick') return;
  const ps = room.players.filter((p) => p.alive);
  if (!ps.length) return endGame(room);
  for (const p of ps) {
    if (p.pick === null) { p.pick = crypto.randomInt(101); p.locked = true; p.afkN = (p.afkN || 0) + 1; }
  }
  const mult = 0.8;
  const avg = Math.round((ps.reduce((a, p) => a + p.pick, 0) / ps.length) * 100) / 100;
  const target = Math.round(avg * mult * 100) / 100;
  const cnt = new Map();
  for (const p of ps) cnt.set(p.pick, (cnt.get(p.pick) || 0) + 1);
  const dupIds = ps.filter((p) => cnt.get(p.pick) > 1).map((p) => p.id);
  const uniq = ps.filter((p) => !dupIds.includes(p.id));
  let winnerIds = [];
  if (uniq.length) {
    const sorted = uniq
      .map((p) => ({ p, d: Math.abs(p.pick - target), d2: Math.abs(p.pick - Math.round(target)), r: Math.random() }))
      .sort((x, y) => x.d - y.d || x.d2 - y.d2 || x.r - y.r);
    winnerIds = [sorted[0].p.id];
  }
  let exact = has(room, 'exact') && winnerIds.length > 0 && ps.find((p) => p.id === winnerIds[0]).pick === Math.round(target);

  let duel = false;
  if (has(room, 'duel') && ps.length === 2) {
    const hi = ps.find((p) => p.pick === 100), lo = ps.find((p) => p.pick === 0);
    if (hi && lo) { duel = true; exact = false; winnerIds = [hi.id]; }
  }

  for (const p of ps) {
    const win = winnerIds.includes(p.id);
    p.delta = win ? 0 : dupIds.includes(p.id) ? -1 : duel || exact ? -2 : -1;
  }

  const stall = ps.every((p) => p.score + p.delta <= OUT_SCORE);
  if (stall) {
    for (const p of ps) p.delta = 0;
    room.stallN = (room.stallN || 0) + 1;
    for (const p of ps) p.sd = (p.sd || 0) + Math.abs(p.pick - target);
  } else {
    room.stallN = 0;
    for (const p of ps) p.sd = 0;
  }

  room.reveal = { avg, target, winnerIds, exact, mult, duel, dupIds, stall, stallN: room.stallN };
  room.phase = 'reveal';
  const scenes = stall ? 1 : (duel ? 1 : 0) + (exact ? 1 : 0) + (dupIds.length ? 1 : 0);
  later(room, scenes ? 7000 + 300 + scenes * 2900 + 1000 : REVEAL_MS, () => showResult(room));
  emit(room);
}

function showResult(room) {
  let out = 0;
  for (const p of room.players) {
    if (p.alive && p.delta !== null) {
      p.score += p.delta;
      if (p.score <= OUT_SCORE) { p.alive = false; p.outRound = room.round; out++; }
      else if ((p.afkN || 0) >= AFK_HARD) { p.alive = false; p.outRound = room.round; out++; } // غایبِ سه‌دورهٔ پشت‌سرهم
    }
  }
  queueRules(room, out, room.players.filter((p) => p.alive).length);
  room.phase = 'result';
  later(room, room.pending.length ? (out > 0 ? RULE_AFTER_OUT_MS : RULE_NO_OUT_MS) : RESULT_MS, () => afterResult(room));
  emit(room);
}

function afterResult(room) {
  const alive = room.players.filter((p) => p.alive);
  if (alive.length <= 1 || (room.stallN || 0) >= 3) endGame(room);
  else advance(room);
}

function endGame(room) {
  clearTimeout(room.timer);
  room.pending = [];
  room.announce = [];
  room.drawIds = [];
  if ((room.stallN || 0) >= 3) {
    const cs = room.players.filter((p) => p.alive);
    const best = Math.min(...cs.map((p) => p.sd || 0));
    const top = cs.filter((p) => Math.abs((p.sd || 0) - best) < 1e-9);
    if (top.length === 1) room.winnerId = top[0].id;
    else { room.winnerId = null; room.drawIds = top.map((p) => p.id); }
    for (const x of room.players) x.again = false;
    room.phase = 'over';
    room.deadline = 0;
    return emit(room);
  }
  const alive = room.players.filter((p) => p.alive);
  let w = alive[0];
  if (alive.length !== 1) {
    w = room.players.filter((p) => p.pick !== null).sort((a, b) => b.score - a.score)[0] || room.players[0];
  }
  room.winnerId = w ? w.id : null;
  for (const x of room.players) x.again = false;
  room.phase = 'over';
  room.deadline = 0;
  emit(room);
}

function checkAllLocked(room) {
  if (room.phase !== 'pick') return;
  const ps = room.players.filter((p) => p.alive);
  if (!ps.length) return;
  const waiting = ps.filter((p) => !p.locked && p.connected);
  if (!waiting.length) return resolve(room);
  // فقط غایب‌های قدیمی مانده‌اند: به آن‌ها چند ثانیه فرصت می‌دهیم، بعد ادامه
  if (waiting.every((p) => (p.afkN || 0) >= AFK_SOFT) && room.deadline - Date.now() > AFK_WAIT_MS) {
    clearTimeout(room.timer);
    room.deadline = Date.now() + AFK_WAIT_MS;
    room.timer = setTimeout(() => guard(room, () => resolve(room)), AFK_WAIT_MS);
    emit(room);
  }
}

function removePlayer(room, p) {
  clearTimeout(p.rm);
  p.left = true; p.tok = null;
  room.players = room.players.filter((x) => x !== p);
  if (!room.players.length) { destroyRoom(room); return; }
  if (room.hostId === p.id) {
    const h = room.players.find((x) => x.connected) || room.players[0];
    room.hostId = h.id;
  }
  emit(room);
  checkReady(room);
  checkAgain(room);
}

function startGame(room) {
  room.round = 0;
  room.winnerId = null;
  room.drawIds = [];
  room.stallN = 0;
  room.rules = [];
  room.pending = [];
  room.announce = [];
  for (const x of room.players) { x.score = 0; x.alive = true; x.ready = false; x.sd = 0; x.outRound = null; x.afkN = 0; }
  advance(room);
}

function checkAgain(room) {
  if (room.phase !== 'over') return;
  const ps = room.players.filter((x) => x.connected);
  if (!ps.length || !ps.every((x) => x.again)) return;
  clearTimeout(room.timer);
  for (const x of room.players) if (!x.connected) { clearTimeout(x.rm); x.left = true; x.tok = null; }
  room.players = ps;
  if (!room.players.some((x) => x.id === room.hostId)) room.hostId = room.players[0].id;
  for (const x of room.players) { x.score = 0; x.alive = true; x.pick = null; x.locked = false; x.delta = null; x.ready = false; x.again = false; x.outRound = null; x.afkN = 0; }
  room.phase = 'lobby';
  room.chat = [];
  for (const x of room.players) { x.hist = []; x.chatBan = 0; if (x.sid) io.to(x.sid).emit('chatlog', []); }
  room.round = 0;
  room.reveal = null;
  room.rules = [];
  room.pending = [];
  room.announce = [];
  room.winnerId = null;
  room.drawIds = [];
  room.stallN = 0;
  for (const x of room.players) x.sd = 0;
  room.deadline = 0;
  emit(room);
}

function checkReady(room) {
  if (room.phase !== 'lobby') return;
  const ps = room.players;
  if (ps.length >= MIN_PLAYERS && ps.every((x) => x.ready && x.connected)) startGame(room);
}

function ctx(sock) {
  const d = sock.data || {};
  const room = d.code && rooms.get(d.code);
  if (!room || room.dead) return {};
  const p = room.players.find((x) => x.id === d.pid);
  if (!p) return {};
  room.act = Date.now();
  return { room, p };
}

// بازیکن وسط بازی می‌رود. voluntary=true یعنی خودش رفته و دیگر نمی‌تواند با resume برگردد
function dropFromGame(room, p, voluntary) {
  if (!room.players.includes(p)) return;
  clearTimeout(p.rm);
  if (voluntary) { p.left = true; p.tok = null; }
  const wasAlive = p.alive;
  p.alive = false;
  p.connected = false;
  p.sid = null;
  if (wasAlive) { p.outRound = room.round; queueRules(room, 1, room.players.filter((x) => x.alive).length); }
  if (room.hostId === p.id) {
    const h = room.players.find((x) => x.connected);
    if (h) room.hostId = h.id;
  }
  if (!room.players.some((x) => x.connected)) return closeSoon(room);
  emit(room);
  checkAllLocked(room);
  if (room.players.filter((x) => x.alive).length <= 1 && room.phase !== 'over') endGame(room);
}

function leaveCurrent(sock) {
  const { room, p } = ctx(sock);
  sock.data = {};
  if (!room) return;
  if (room.phase === 'lobby' || room.phase === 'over') return removePlayer(room, p);
  dropFromGame(room, p, true);
}

function closeSoon(room) {
  clearTimeout(room.delTimer);
  room.delTimer = setTimeout(() => {
    if (room.dead || room.players.some((x) => x.connected)) return;
    destroyRoom(room);
  }, 60000);
}

/* ---------- لیست اتاق‌های عمومی (کش ۱ ثانیه‌ای) ---------- */
let pubCache = { t: 0, list: [] };
function publicList() {
  const now = Date.now();
  if (now - pubCache.t < 1000) return pubCache.list;
  const out = [];
  for (const r of rooms.values()) {
    if (!r.pub || r.phase !== 'lobby' || r.players.length >= MAX_PLAYERS) continue;
    if (!r.players.some((x) => x.connected)) continue;
    const h = r.players.find((x) => x.id === r.hostId) || r.players[0];
    out.push({ code: r.code, host: h ? h.name : '', emb: h ? h.emb : 0, n: r.players.length, max: MAX_PLAYERS, ready: r.players.filter((x) => x.ready).length });
  }
  out.sort((a, b) => b.n - a.n);
  pubCache = { t: now, list: out.slice(0, 40) };
  return pubCache.list;
}

/* ---------- HTTP: فایل‌های استاتیک، هدرهای امنیتی، فشرده‌سازی ---------- */
const PUBLIC_DIR = path.join(__dirname, 'public');
const app = express();
app.disable('x-powered-by');
if (TRUST_HOPS) app.set('trust proxy', TRUST_HOPS);

let indexAsset = null;
function loadIndex() {
  const file = path.join(PUBLIC_DIR, 'index.html');
  const raw = fs.readFileSync(file);
  const html = raw.toString('utf8');
  // هش SHA-256 همهٔ اسکریپت‌های inline؛ هر چیز دیگری توسط CSP مسدود می‌شود
  const hashes = [];
  const re = /<script(?![^>]*\bsrc\s*=)[^>]*>([\s\S]*?)<\/script>/gi;
  let m;
  while ((m = re.exec(html))) hashes.push("'sha256-" + crypto.createHash('sha256').update(m[1], 'utf8').digest('base64') + "'");
  const csp = [
    "default-src 'self'",
    "script-src 'self' " + hashes.join(' '),
    "style-src 'self' 'unsafe-inline'",
    "img-src 'self' data: blob:",
    "font-src 'self' data:",
    "media-src 'self' data: blob:",
    "connect-src 'self' ws: wss:",
    "worker-src 'self' blob:",
    "object-src 'none'",
    "base-uri 'none'",
    "form-action 'none'",
    "frame-ancestors 'none'",
  ].join('; ');
  indexAsset = {
    raw,
    gz: zlib.gzipSync(raw, { level: 9 }),
    br: zlib.brotliCompressSync(raw, { params: { [zlib.constants.BROTLI_PARAM_QUALITY]: 11 } }),
    etag: '"' + crypto.createHash('sha1').update(raw).digest('hex').slice(0, 20) + '"',
    csp,
  };
  log('info', 'index.html loaded: ' + raw.length + 'B, br ' + indexAsset.br.length + 'B, ' + hashes.length + ' inline script(s)');
}
loadIndex();

app.use((req, res, next) => {
  res.setHeader('X-Content-Type-Options', 'nosniff');
  res.setHeader('X-Frame-Options', 'DENY');
  res.setHeader('Referrer-Policy', 'no-referrer');
  res.setHeader('Cross-Origin-Opener-Policy', 'same-origin');
  res.setHeader('Cross-Origin-Resource-Policy', 'same-origin');
  res.setHeader('Permissions-Policy', 'camera=(), microphone=(), geolocation=(), payment=(), usb=(), interest-cohort=()');
  if (req.secure) res.setHeader('Strict-Transport-Security', 'max-age=31536000; includeSubDomains');
  next();
});

app.get('/healthz', (req, res) => {
  res.setHeader('Cache-Control', 'no-store');
  res.status(shuttingDown ? 503 : 200).json({ ok: !shuttingDown, up: Math.round(process.uptime()), rooms: rooms.size, conns: totalConns });
});

app.get('/favicon.ico', (req, res) => res.status(204).end());

app.get(['/', '/index.html'], (req, res) => {
  const a = indexAsset;
  res.setHeader('Content-Type', 'text/html; charset=utf-8');
  res.setHeader('Content-Security-Policy', a.csp);
  res.setHeader('Cache-Control', 'no-cache');
  res.setHeader('ETag', a.etag);
  res.setHeader('Vary', 'Accept-Encoding');
  if (req.headers['if-none-match'] === a.etag) return res.status(304).end();
  const ae = String(req.headers['accept-encoding'] || '');
  let body = a.raw;
  if (/\bbr\b/.test(ae)) { res.setHeader('Content-Encoding', 'br'); body = a.br; }
  else if (/\bgzip\b/.test(ae)) { res.setHeader('Content-Encoding', 'gzip'); body = a.gz; }
  res.setHeader('Content-Length', body.length);
  res.end(req.method === 'HEAD' ? undefined : body);
});

app.use(express.static(PUBLIC_DIR, {
  index: false, dotfiles: 'ignore', etag: true, maxAge: '7d', fallthrough: true,
  setHeaders: (res, p) => {
    if (/\.(woff2?|ttf)$/i.test(p)) res.setHeader('Cache-Control', 'public, max-age=2592000, immutable');
    else if (/(sw\.js|\.webmanifest)$/i.test(p)) res.setHeader('Cache-Control', 'no-cache');
  },
}));
app.use((req, res) => res.status(404).type('text/plain').send('Not found'));
app.use((err, req, res, next) => { log('error', 'http error', err); if (!res.headersSent) res.status(500).type('text/plain').send('Server error'); });

const server = http.createServer(app);
server.keepAliveTimeout = 65000;
server.headersTimeout = 66000;
server.requestTimeout = 30000;
server.on('clientError', (e, sock) => { try { sock.destroy(); } catch (_) { /* ignore */ } });

function originOk(req) {
  const o = req.headers.origin;
  if (!o) return true; // XHR هم‌مبدأ ممکن است Origin نفرستد؛ وب‌سوکت مرورگر همیشه می‌فرستد
  let host;
  try { host = new URL(o).host.toLowerCase(); } catch (_) { return false; }
  const myHost = String(req.headers.host || '').toLowerCase();
  return host === myHost || ALLOWED_ORIGINS.includes(String(o).toLowerCase());
}

const io = new Server(server, {
  maxHttpBufferSize: 8 * 1024,
  pingInterval: 20000,
  pingTimeout: 25000,
  connectTimeout: 10000,
  perMessageDeflate: false,
  httpCompression: true,
  transports: ['websocket', 'polling'],
  allowRequest: (req, cb) => {
    if (shuttingDown) return cb('shutting down', false);
    if (!originOk(req)) return cb('origin not allowed', false);
    if (ipSt(ipOf(req)).hardUntil > Date.now()) return cb('blocked', false);
    cb(null, true);
  },
});

io.use((sock, next) => {
  const ip = ipOf(sock.request), s = ipSt(ip), now = Date.now();
  sock.ip = ip;
  if (shuttingDown) return next(new Error('shutdown'));
  if (s.hardUntil > now) return next(new Error('blocked'));
  if (s.conns >= MAX_CONN_PER_IP) return next(new Error('too_many_connections'));
  if (totalConns >= MAX_CONN) return next(new Error('server_busy'));
  s.cn = s.cn.filter((t) => now - t < 60000);
  if (s.cn.length >= 90) { hardBlock(ip, 2 * 60000, 'connection flood'); return next(new Error('blocked')); }
  s.cn.push(now);
  next();
});

/* ---------- رویدادهای سوکت ---------- */
function handle(sock, ev, fn) {
  const [max, win] = LIM[ev];
  sock.on(ev, (...args) => {
    const last = args[args.length - 1];
    const ack = typeof last === 'function' ? last : null;
    try {
      if (!ipEventOk(sock) || !allow(sock, ev, max, win)) {
        if (ack) safeAck(ack, { ok: false, error: 'درخواست‌ها خیلی سریع است، کمی صبر کن' });
        return;
      }
      fn(...args);
    } catch (e) {
      log('error', 'handler ' + ev + ' failed', e);
      if (ack) safeAck(ack, { ok: false, error: 'خطای سرور، دوباره امتحان کن' });
      try { const { room } = ctx(sock); if (room && room.phase !== 'lobby' && room.phase !== 'over') recover(room); } catch (e2) { log('error', 'recover after handler failed', e2); }
    }
  });
}

io.on('connection', (sock) => {
  totalConns++;
  ipSt(sock.ip).conns++;
  sock.rl = Object.create(null);
  sock.viol = 0;
  sock.on('error', () => {});

  handle(sock, 'create', (rawName, a2, a3) => {
    const ack = typeof a2 === 'function' ? a2 : a3;
    const emb = typeof a2 === 'function' ? undefined : a2;
    if (typeof ack !== 'function') return;
    const name = cleanName(rawName);
    if (!name) return ack({ ok: false, error: 'نام را وارد کنید' });
    if (shuttingDown) return ack({ ok: false, error: 'سرور در حال راه‌اندازی دوباره است، چند ثانیه بعد امتحان کن' });
    const nowC = Date.now();
    if (nowC - (sock.lastCreate || 0) < 2000) return ack({ ok: false, error: 'کمی صبر کن و دوباره امتحان کن' });
    if (rooms.size >= MAX_ROOMS) return ack({ ok: false, error: 'سرور الان شلوغ است، چند دقیقه بعد امتحان کن' });
    leaveCurrent(sock);
    const code = newCode();
    if (!code) return ack({ ok: false, error: 'سرور الان شلوغ است، چند دقیقه بعد امتحان کن' });
    sock.lastCreate = nowC;
    const room = {
      code, hostId: null, players: [], phase: 'lobby', round: 0,
      deadline: 0, timer: null, reveal: null, winnerId: null, delTimer: null,
      rules: [], pending: [], announce: [], chat: [], pub: false, phaseStart: 0,
      banned: new Map(), act: nowC, dead: false,
    };
    rooms.set(code, room);
    const p = addPlayer(room, sock.id, name, emb, sock.ip);
    room.hostId = p.id;
    sock.data = { code, pid: p.id };
    ack({ ok: true, code, pid: p.tok });
    emit(room);
    sock.emit('chatlog', room.chat);
  });

  handle(sock, 'join', (data, ack) => {
    if (typeof ack !== 'function') return;
    const wait = guessWait(sock.ip);
    if (wait) return ack({ ok: false, error: 'تلاش‌های ناموفق زیاد بود؛ ' + faDigits(wait) + ' ثانیه صبر کن' });
    const d = data && typeof data === 'object' ? data : {};
    const code = cleanCode(d.code);
    const name = cleanName(d.name);
    if (!name) return ack({ ok: false, error: 'نام را وارد کنید' });
    const room = code.length === 4 ? rooms.get(code) : null;
    if (!room || room.dead) { failGuess(sock.ip); return ack({ ok: false, error: 'اتاق پیدا نشد' }); }
    const cur = ctx(sock);
    if (cur.room === room) return ack({ ok: true, code: room.code, pid: cur.p.tok });
    const until = room.banned.get(sock.ip);
    if (until && until > Date.now()) return ack({ ok: false, error: 'از این اتاق حذف شده‌ای و فعلاً نمی‌توانی برگردی' });
    if (room.phase !== 'lobby') return ack({ ok: false, error: 'بازی شروع شده و دیگر نمی‌شود وارد شد' });
    if (room.players.length >= MAX_PLAYERS) return ack({ ok: false, error: 'اتاق پر است' });
    leaveCurrent(sock);
    let uname = name, k = 2;
    while (room.players.some((x) => x.name === uname)) uname = clip(name, 11) + ' ' + faDigits(k++);
    const p = addPlayer(room, sock.id, uname, d.emb, sock.ip);
    sock.data = { code: room.code, pid: p.id };
    ack({ ok: true, code: room.code, pid: p.tok });
    emit(room);
    sock.emit('chatlog', room.chat);
  });

  handle(sock, 'list', (ack) => {
    if (typeof ack !== 'function') return;
    const now = Date.now();
    if (now - (sock.lastList || 0) < 800) return ack({ ok: true, rooms: [], slow: true });
    sock.lastList = now;
    ack({ ok: true, rooms: publicList() });
  });

  handle(sock, 'setpub', (v) => {
    const { room, p } = ctx(sock);
    if (!room || room.hostId !== p.id || room.phase !== 'lobby') return;
    room.pub = v === true;
    emit(room);
  });

  handle(sock, 'resume', (data, ack) => {
    if (typeof ack !== 'function') return;
    const wait = guessWait(sock.ip);
    if (wait) return ack({ ok: false, error: 'wait' });
    const d = data && typeof data === 'object' ? data : {};
    const room = rooms.get(cleanCode(d.code));
    const tok = typeof d.pid === 'string' ? d.pid.slice(0, 80) : '';
    const p = room && !room.dead && tok.length >= 32 ? room.players.find((x) => !x.left && x.tok && safeEq(x.tok, tok)) : null;
    if (!p) { failGuess(sock.ip); return ack({ ok: false }); }
    // سوکتی که الان بازیکن دیگری است نباید بازیکن شبح بسازد
    const cur = ctx(sock);
    if (cur.p && cur.p !== p) leaveCurrent(sock);
    clearTimeout(p.rm);
    clearTimeout(room.delTimer);
    const old = p.sid && p.sid !== sock.id && io.sockets.sockets.get(p.sid);
    if (old) { old.data = {}; old.emit('replaced'); }
    p.sid = sock.id;
    p.ip = sock.ip;
    p.connected = true;
    sock.data = { code: room.code, pid: p.id };
    room.act = Date.now();
    ack({ ok: true });
    emit(room);
    sock.emit('chatlog', room.chat);
    checkReady(room);
  });

  handle(sock, 'chat', (m) => {
    const { room, p } = ctx(sock);
    if (!room || !m || typeof m !== 'object') return;
    const now = Date.now();
    const warn = (t) => sock.emit('chatnote', t);
    if (p.chatBan && now < p.chatBan) return warn('چتت به‌خاطر اسپم بسته است (' + faDigits(Math.ceil((p.chatBan - now) / 1000)) + ' ثانیه)');
    if (now - (p.lastChat || 0) < 1200) return warn('کمی آهسته‌تر!');
    p.hist = (p.hist || []).filter((x) => now - x.ts < 10000);
    if (p.hist.length >= 5) { p.chatBan = now + 30000; p.hist = []; return warn('اسپم نکن! ۳۰ ثانیه چتت بسته شد'); }
    const msg = { id: p.id, ts: now };
    if (Number.isInteger(m.e) && m.e >= 0 && m.e < CHAT_EMO_N) msg.e = m.e;
    else {
      if (typeof m.t !== 'string') return;
      const t = clip(m.t.slice(0, 400).replace(INVIS, '').replace(/(\p{M}{2})\p{M}+/gu, '$1').replace(/\s+/g, ' ').trim().replace(/(.)\1{5,}/gu, '$1$1$1'), CHAT_MAX);
      if (!t) return;
      if (p.hist.some((x) => x.t === t)) return warn('پیام تکراری است');
      msg.t = t;
    }
    p.lastChat = now;
    p.hist.push({ ts: now, t: msg.t });
    room.chat.push(msg);
    if (room.chat.length > CHAT_KEEP) room.chat.shift();
    for (const x of room.players) if (x.connected && x.sid) io.to(x.sid).emit('chat', msg);
  });

  handle(sock, 'ready', () => {
    const { room, p } = ctx(sock);
    if (!room || room.phase !== 'lobby') return;
    p.ready = !p.ready;
    emit(room);
    checkReady(room);
  });

  handle(sock, 'emblem', (e) => {
    const { room, p } = ctx(sock);
    if (!room || room.phase !== 'lobby' || !Number.isInteger(e) || e < 0 || e >= EMB_N) return;
    if (room.players.some((x) => x !== p && x.emb === e)) return;
    p.emb = e;
    emit(room);
  });

  handle(sock, 'kick', (id) => {
    const { room, p } = ctx(sock);
    if (!room || room.hostId !== p.id || room.phase !== 'lobby' || typeof id !== 'string') return;
    const t = room.players.find((x) => x.id === id);
    if (!t || t === p) return;
    if (t.ip) room.banned.set(t.ip, Date.now() + 10 * 60000); // ۱۰ دقیقه نمی‌تواند با کد برگردد
    const ts = t.sid && io.sockets.sockets.get(t.sid);
    if (ts) { ts.data = {}; ts.emit('kicked'); }
    removePlayer(room, t);
  });

  handle(sock, 'newcode', () => {
    const { room, p } = ctx(sock);
    if (!room || room.hostId !== p.id || room.phase !== 'lobby') return;
    const nc = newCode();
    if (!nc) return;
    rooms.delete(room.code);
    room.code = nc;
    rooms.set(nc, room);
    for (const x of room.players) {
      const xs = x.sid && io.sockets.sockets.get(x.sid);
      if (xs) xs.data = { code: nc, pid: x.id };
    }
    emit(room);
  });

  handle(sock, 'lock', (n) => {
    const { room, p } = ctx(sock);
    if (!room || room.phase !== 'pick' || !p.alive || p.locked) return;
    if (typeof n !== 'number' || !Number.isInteger(n) || n < 0 || n > 100) return;
    p.pick = n;
    p.locked = true;
    p.afkN = 0;
    emit(room);
    checkAllLocked(room);
  });

  handle(sock, 'again', () => {
    const { room, p } = ctx(sock);
    if (!room || room.phase !== 'over') return;
    p.again = !p.again;
    emit(room);
    checkAgain(room);
  });

  handle(sock, 'leave', () => leaveCurrent(sock));

  sock.on('disconnect', () => {
    totalConns = Math.max(0, totalConns - 1);
    const st = ipSt(sock.ip);
    st.conns = Math.max(0, st.conns - 1);
    try {
      const { room, p } = ctx(sock);
      if (!room) return;
      if (p.sid !== sock.id) return;
      p.connected = false;
      p.sid = null;
      if (room.phase === 'lobby' || room.phase === 'over') {
        p.rm = setTimeout(() => { try { if (!p.connected && !room.dead) removePlayer(room, p); } catch (e) { log('error', 'rm timer', e); } }, 15000);
      } else if (p.alive) {
        p.rm = setTimeout(() => { try { if (!p.connected && !room.dead) dropFromGame(room, p, false); } catch (e) { log('error', 'grace timer', e); recover(room); } }, GRACE_MS);
      }
      if (!room.players.some((x) => x.connected)) return closeSoon(room);
      emit(room);
      checkAllLocked(room);
      checkAgain(room);
    } catch (e) {
      log('error', 'disconnect handler failed', e);
    }
  });
});

/* ---------- نگهبان دوره‌ای: اتاق‌های رهاشده و حافظهٔ IP ---------- */
setInterval(() => {
  const now = Date.now();
  for (const room of [...rooms.values()]) {
    try {
      if (room.dead) { rooms.delete(room.code); continue; }
      if (!room.players.some((x) => x.connected) && !room.delTimer) closeSoon(room);
      if ((room.phase === 'lobby' || room.phase === 'over') && now - (room.act || 0) > IDLE_ROOM_MS) destroyRoom(room, 'چون مدت زیادی فعالیتی نبود، اتاق بسته شد.');
    } catch (e) { log('error', 'janitor room', e); }
  }
  for (const [ip, s] of ips) {
    if (s.conns <= 0 && s.hardUntil < now && s.guessUntil < now && now - s.evT > 60000) ips.delete(ip);
  }
}, 30000).unref();

const lag = monitorEventLoopDelay({ resolution: 20 });
lag.enable();
setInterval(() => {
  const mu = process.memoryUsage();
  log('info', 'stats conns=' + totalConns + ' rooms=' + rooms.size + ' rssMB=' + Math.round(mu.rss / 1048576) + ' lagP99ms=' + Math.round(lag.percentile(99) / 1e6));
  lag.reset();
}, 60000).unref();

/* ---------- خطاهای پیش‌بینی‌نشده و خاموشی تمیز ---------- */
let crashes = [];
function onFatal(kind, e) {
  log('error', kind, e);
  const now = Date.now();
  crashes = crashes.filter((t) => now - t < 60000);
  crashes.push(now);
  if (crashes.length > 20) { log('error', 'too many errors, exiting for supervisor restart'); process.exit(1); }
}
process.on('uncaughtException', (e) => onFatal('uncaughtException', e));
process.on('unhandledRejection', (e) => onFatal('unhandledRejection', e));

function shutdown(sig) {
  if (shuttingDown) return;
  shuttingDown = true;
  log('info', 'received ' + sig + ', shutting down');
  try { io.emit('shutdown'); } catch (_) { /* ignore */ }
  server.close();
  setTimeout(() => { io.close(() => process.exit(0)); }, 2500);
  setTimeout(() => process.exit(0), 10000).unref();
}
process.on('SIGTERM', () => shutdown('SIGTERM'));
process.on('SIGINT', () => shutdown('SIGINT'));

server.on('error', (e) => { log('error', 'server error', e); process.exit(1); });
server.listen(PORT, HOST, () => log('info', 'listening on http://' + (HOST === '0.0.0.0' ? 'localhost' : HOST) + ':' + PORT));
