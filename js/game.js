
(() => {
'use strict';

/* =====================================================================
   CONFIG — todos los números de balance en un solo sitio
   ===================================================================== */
const CFG = {
  playerHp: 100, walk: 80, runMul: 1.3, runThreshold: 0.92, deadzone: 0.12,
  atkCd: 0.4, slashT: 0.22, dmg: 6, critChance: 0.05, critMul: 2, backMul: 3,
  dashSpeed: 300, dashT: 0.16, dashCd: 1.0, backWindow: 0.4,
  boarHp: 60, boarDmg: 15, boarWalk: 24, boarCharge: 200, chargeMax: 240,
  windup: 0.4, confused: 3, recover: 1, stagger: 1, sight: 150, fov: 100,
  maxBoars: 4, spawnEvery: [5, 9], comboTime: 2.5, grace: 1, healCd: 5,
  xpMin: 10, xpMax: 20, vitHp: 15, bloodPct: .05, dashDmg: 10, shockDmg: 15, fireDur: 6, burnTicks: 3, burnDmg: 2
};

/* =====================================================================
   Utilidades
   ===================================================================== */
const $ = id => document.getElementById(id);
const TAU = Math.PI * 2;
const clamp = (v, a, b) => v < a ? a : v > b ? b : v;
const angDiff = (a, b) => { let d = (b - a) % TAU; if (d > Math.PI) d -= TAU; if (d < -Math.PI) d += TAU; return d; };
const rand = (a, b) => a + Math.random() * (b - a);
function mulberry32(a){return function(){a|=0;a=a+0x6D2B79F5|0;let t=Math.imul(a^a>>>15,1|a);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}

/* =====================================================================
   v1.1 · Estado global nuevo (Alquimista, runas, monturas, mascotas, Hechicero)
   ===================================================================== */
let alchStage = 0, alchWalking = false, wizDead = false, libOpen = false, wolfUnlocked = false, petType = null;
const ALCH = { x: 858, y: 792, face: 1, anim: 0, sw: 12, col: null, draw: o => drawAlchNPC(o.x, o.y, o.face < 0, alchStage === 1 && !alchWalking) };
const RUNES = { forest: { zone: 'forest', x: 722, y: 806, name: 'Runa del Bosque', on: false }, swamp: { zone: 'swamp', x: 800, y: 800, name: 'Runa del Pantano', on: false } };
const POT_IDS = ['antidote', 'fireproof', 'strength', 'luck'];
const potCd = { antidote: 0, fireproof: 0, strength: 0, luck: 0 }, potBuff = { antidote: 0, fireproof: 0, strength: 0, luck: 0 };
let mountEnt = null, pet = null, wizWarn = [];
const MOUNT_NO = ['dungeon', 'volcano', 'library', 'cabin', 'house'];
let lastPress = 0, unpausedAt = 0, thornBurned = false, thornFire = null, thornMsgT = 0, fisherFreed = false, krakenDead = false, inkT = 0, whirls = [], mountLock = 0, fishing = null, fishPick = false, wasPaused = false;
const THORNS = [], LIBGAP = [], NOINP = { x: 0, y: 0, mag: 0, run: false };
RUNES.beach = { zone: 'beach', x: 350, y: 372, name: 'Runa de la Playa', on: false };
const RIDE = { x: 0, y: 0, sw: 26, draw: () => drawMountSprite(P.mount, P.x, P.y, Math.cos(P.ang) >= 0 ? 1 : -1, gt, P.speed > 8 && P.dashT <= 0) };
const MOUNT_INT = { id: 'mount', x: 0, y: 0, r: 24, fn: () => mountUp() };
let dunNext = null, dunTitle = '¿Seguro que quieres bajar a la mazmorra?', dunMsg = '';
const PETS = {
  dog: { name: 'Perro', price: 1000, desc: 'Leal y juguetón.' },
  cat: { name: 'Gato', price: 1000, desc: 'Ágil y curioso.' },
  crow: { name: 'Cuervo', price: 1500, desc: 'Vuela sobre los obstáculos.', fly: true },
  golem: { name: 'Mini Gólem de Obsidiana', price: 2000, desc: 'Pequeño y duro.' },
  slimeg: { name: 'Slime Verde', price: 1500, desc: 'Blando y simpático.' },
  slimek: { name: 'Slime Negro', price: 2000, desc: 'Misterioso y viscoso.' },
  wolf: { name: 'Lobo (Exclusivo)', price: 0, desc: 'Solo con el código secreto.', secret: true }
};

/* =====================================================================
   Canvas (240x240 "píxeles de juego", escalado por CSS)
   ===================================================================== */
/* ---- v1.2: estado y tablas (La Rasgadura, ritual, mazmorras del Desierto y la Nieve) ---- */
const RIT = { forest: { x: 1010, y: 230 }, ras: { x: 600, y: 400 } };
const RAS = {
  W: 1200, H: 800, A0: 520, A1: 680, BY0: 355, BY1: 445, TY0: 64, TY1: 104,
  lakes: [{ x: 170, y: 190, rx: 52, ry: 32 }, { x: 360, y: 560, rx: 64, ry: 38 }, { x: 110, y: 470, rx: 40, ry: 26 }, { x: 400, y: 130, rx: 44, ry: 26 }, { x: 240, y: 690, rx: 46, ry: 28 }],
  oasis: { x: 930, y: 590, rx: 58, ry: 34 }, igloo: { x: 250, y: 290 }, ruins: { x: 1010, y: 480 }
};
let ritualOn = false, ritualGlow = 0, ritualPick = false, sphinxDead = false, yetiDead = false;
let icePuds = [], sandWhirls = [], sandPits = [], iceBolts = [], fxRings = [], sphBeams = null, rasT = 4;
const ICE_WEAK = { izombie: 1, ielem: 1, igolem: 1, yeti: 1 }; // débiles al fuego (Filo Ardiente +50%); el Lobo de Nieve no
const V12ARMOR = { sgolem: 1, igolem: 1, yeti: 1, sphinx: 1 }; // sin retroceso (super armadura)
const V12OFF = { scorp: 0, illus: 0, swolf: 0, mummy: 2, selem: 4, sgolem: 12, sphinx: 22, izombie: 2, ielem: 4, igolem: 12, yeti: 16 };
const V = 240;
let WW = 1600, WH = 1600;
const cv = $('cv');
// Render supersampleado: 3x la resolución lógica para suavizar la ampliación en móviles.
const RENDER_SCALE = 4;
cv.width = V * RENDER_SCALE;
cv.height = V * RENDER_SCALE;
cv.style.imageRendering = 'auto';
let ctx = cv.getContext('2d', { alpha: false });
const SPRITE_BASE = 'assets/sprites/';
const boarSprites = {
  runRight: new Image(), runUp: new Image(), runDiagonal: new Image(),
  idleRight: new Image(), idleUp: new Image()
};
boarSprites.runRight.src = SPRITE_BASE + 'boar-run-right.png';
boarSprites.runUp.src = SPRITE_BASE + 'boar-run-up.png';
boarSprites.runDiagonal.src = SPRITE_BASE + 'boar-run-diagonal.png';
boarSprites.idleRight.src = SPRITE_BASE + 'boar-idle-right.png';
boarSprites.idleUp.src = SPRITE_BASE + 'boar-idle-up.png';
const spriteSheets = { crab:new Image(), crow:new Image(), golem:new Image(), spider:new Image(), spiderBoss:new Image() };
spriteSheets.crab.src = SPRITE_BASE + 'crab-8-directions.png';
spriteSheets.crow.src = SPRITE_BASE + 'crow-8-directions.png';
spriteSheets.golem.src = SPRITE_BASE + 'golem-stone-8-directions.png';
spriteSheets.spider.src = SPRITE_BASE + 'spider-8-directions.png';
spriteSheets.spiderBoss.src = SPRITE_BASE + 'spider-boss-red-8-directions.png';
const spiderSheet = spriteSheets.spider;

function drawBoarDirectionSprite(img, b, frame, width, height, flipX, flipY, strip) {
  if (!img || !img.complete || !img.naturalWidth || !img.naturalHeight) return false;
  const stripFrames = 12;
  const fw = strip ? img.naturalWidth / stripFrames : img.naturalWidth;
  const fh = img.naturalHeight;
  // Canvas drawImage admite coordenadas fraccionarias: algunas tiras PNG (p. ej. 640 px / 12 cuadros) no dividen en píxeles enteros. Rechazarlas hacía caer al jabalí al dibujo de reserva y desalineaba la animación.
  if (!fw || !fh) return false;
  const cx = Math.round(b.x), cy = Math.round(b.y - height / 2);
  ctx.save();
  ctx.translate(cx, cy);
  ctx.scale(flipX ? -1 : 1, flipY ? -1 : 1);
  ctx.imageSmoothingEnabled = false;
  ctx.drawImage(img, strip ? (((frame % stripFrames) + stripFrames) % stripFrames) * fw : 0, 0, fw, fh, -width / 2, -height / 2, width, height);
  ctx.restore();
  return true;
}
function drawBoarPixor(b) {
  const moving = b.walking !== false && (b.speed > 1 || b.moving || b.state === 'wander' && b.walking || b.state === 'charge');
  const a = Number.isFinite(b.face) ? b.face : 0;
  const dx = Math.cos(a), dy = Math.sin(a);
  const ax = Math.abs(dx), ay = Math.abs(dy);
  const frame = ((Math.floor((Number(b.anim) || 0) * 1.5) % 12) + 12) % 12;
  if (!moving) {
    if (ay > ax * 1.15) return drawBoarDirectionSprite(boarSprites.idleUp, b, 0, 28, 28, false, dy > 0, false);
    return drawBoarDirectionSprite(boarSprites.idleRight, b, 0, 26, 28, dx < 0, false, false);
  }
  if (ay < ax * .55) return drawBoarDirectionSprite(boarSprites.runRight, b, frame, 36, 28, dx < 0, false, true);
  if (ax < ay * .55) return drawBoarDirectionSprite(boarSprites.runUp, b, frame, 36, 28, false, dy > 0, true);
  return drawBoarDirectionSprite(boarSprites.runDiagonal, b, frame, 36, 28, dx < 0, dy > 0, true);
}
function getSpriteFrameSize(img, columns = 8, rows = 16) {
  if (!img || !img.complete || !img.naturalWidth || !img.naturalHeight) return null;
  const fw = img.naturalWidth / columns, fh = img.naturalHeight / rows;
  if (!Number.isInteger(fw) || !Number.isInteger(fh) || fw < 1 || fh < 1) return null;
  return { fw, fh, columns, rows };
}
function drawPixorSheet(img, b, width, height) {
  const grid = getSpriteFrameSize(img, 8, 16);
  if (!grid) return false;
  const { fw, fh } = grid;
  const angle = Number.isFinite(b.face) ? b.face : 0;
  const dir = ((Math.round(angle / (Math.PI / 4)) % 8) + 8) % 8;
  const moving = b.walking !== false && (b.speed > 1 || b.moving || b.state === 'walk' || b.state === 'charge');
  const frame = ((Math.floor((Number(b.anim) || 0) * (moving ? 8 : 3)) % 16) + 16) % 16;
  ctx.save(); ctx.imageSmoothingEnabled = false;
  ctx.drawImage(img, dir * fw, frame * fh, fw, fh, Math.round(b.x - width / 2), Math.round(b.y - height), width, height);
  ctx.restore(); return true;
}

const mainCtx = ctx;
ctx.imageSmoothingEnabled = true;

let TINT = null;
function rect(x, y, w, h, c) { ctx.fillStyle = TINT || c; ctx.fillRect(Math.round(x), Math.round(y), w, h); }

/* ---- Fuente bitmap 3x5 ---- */
const GLYPH = {
  '0':'111101101101111','1':'010110010010111','2':'111001111100111','3':'111001111001111',
  '4':'101101111001001','5':'111100111001111','6':'111100111101111','7':'111001010010010',
  '8':'111101111101111','9':'111101111001111','x':'000101010101000','!':'010010010000010',
  '-':'000000111000000','B':'110101110101110','A':'010101111101101','C':'011100100100011',
  'K':'101101110101101','S':'011100010001110','T':'111010010010010','+':'000010111010000','X':'101101010101101','P':'110101110100100','L':'100100100100111','V':'101101101101010','U':'101101101101111','G':'011100101101011','D':'110101101101110','E':'111100110100111','H':'101101111101101','R':'110101110101101','O':'111101101101111','I':'111010010010111','N':'101111111101101'
};
function drawText(str, cx, cy, sc, color) {
  const w = str.length * 4 * sc - sc;
  const x0 = Math.round(cx - w / 2), y0 = Math.round(cy - 5 * sc / 2);
  const pass = (ox, oy, col) => {
    ctx.fillStyle = col;
    for (let i = 0; i < str.length; i++) {
      const g = GLYPH[str[i]]; if (!g) continue;
      for (let k = 0; k < 15; k++) if (g[k] === '1') {
        ctx.fillRect(x0 + i * 4 * sc + (k % 3) * sc + ox, y0 + ((k / 3) | 0) * sc + oy, sc, sc);
      }
    }
  };
  pass(-1, 0, '#0e0a08'); pass(1, 0, '#0e0a08'); pass(0, -1, '#0e0a08'); pass(0, 1, '#0e0a08');
  pass(0, 0, color);
}

/* =====================================================================
   Sprites pre-renderizados: suelo y árboles
   ===================================================================== */
function makeTile(seed) {
  const c = document.createElement('canvas'); c.width = c.height = 32;
  const g = c.getContext('2d'), r = mulberry32(seed);
  g.fillStyle = '#4e8f3f'; g.fillRect(0, 0, 32, 32);
  const pal = ['#478738', '#58a047', '#4a8a3b'];
  for (let i = 0; i < 14; i++) { g.fillStyle = pal[(r() * 3) | 0]; g.fillRect((r() * 30) | 0, (r() * 30) | 0, 2 + ((r() * 4) | 0), 2 + ((r() * 3) | 0)); }
  for (let i = 0; i < 9; i++) {
    const x = (r() * 28) | 0, y = (r() * 28) | 0; g.fillStyle = '#3b7632';
    g.fillRect(x, y + 1, 1, 2); g.fillRect(x + 2, y, 1, 3); g.fillRect(x + 4, y + 1, 1, 2);
  }
  return c;
}
const tiles = [makeTile(1001), makeTile(1002), makeTile(1003)];

function circ(g, cx, cy, r, c) {
  g.fillStyle = c;
  for (let y = -r; y <= r; y++) { const w = Math.floor(Math.sqrt(r * r - y * y) + 0.5); g.fillRect(cx - w, cy + y, w * 2 + 1, 1); }
}
function tri(g, cx, top, h, hb, c) {
  g.fillStyle = c;
  for (let y = 0; y < h; y++) { const hw = Math.round((y + 1) / h * hb); g.fillRect(cx - hw, top + y, hw * 2 + 1, 1); }
}
function makeTree(v) {
  const c = document.createElement('canvas'); c.width = 40; c.height = 48;
  const g = c.getContext('2d');
  g.fillStyle = '#4a2f1c'; g.fillRect(17, 32, 7, 14);
  g.fillStyle = '#6b4527'; g.fillRect(17, 32, 4, 14);
  g.fillStyle = '#3a2415'; g.fillRect(15, 44, 11, 2);
  if (v < 2 || v === 3) {
    const r = v === 0 ? 14 : 16;
    circ(g, 20, 21, r, '#1f4a2a'); circ(g, 19, 19, r - 2, '#2d6a38');
    circ(g, 16, 15, r - 6, '#3f8a47'); circ(g, 13, 11, 3, '#6dbb62');
    if (v === 1) { g.fillStyle = '#d94b3d'; [[25, 23], [13, 26], [23, 13]].forEach(p => g.fillRect(p[0], p[1], 2, 2)); }
  } else {
    tri(g, 20, 3, 14, 9, '#1b4a3a');  tri(g, 18, 4, 12, 5, '#348457');
    tri(g, 20, 12, 14, 12, '#1b4a3a'); tri(g, 17, 13, 12, 7, '#348457');
    tri(g, 20, 21, 15, 15, '#1b4a3a'); tri(g, 16, 22, 13, 9, '#348457');
  }
  return c;
}
const treeSprites = [makeTree(0), makeTree(1), makeTree(2), makeTree(3)];

/* ---- Sprites de estructuras, muebles, rocas y fondos ---- */
function mk(w, h, fn) { const c = document.createElement('canvas'); c.width = w; c.height = h; fn(c.getContext('2d')); return c; }
function px(g, x, y, w, h, c) { g.fillStyle = c; g.fillRect(x, y, w, h); }
const SPR = {};
SPR.cabinExt = mk(72, 60, g => {
  px(g, 4, 24, 64, 34, '#9a6a3a');
  for (let y = 26; y < 58; y += 4) px(g, 4, y, 64, 1, '#6e4521');
  px(g, 4, 24, 2, 34, '#6e4521'); px(g, 66, 24, 2, 34, '#6e4521');
  px(g, 52, 0, 8, 14, '#6b6b6b'); px(g, 52, 0, 8, 2, '#4a4a4a');
  for (let i = 0; i < 22; i++) { const half = Math.round(8 + i * 1.3); px(g, 36 - half, 4 + i, half * 2, 1, i % 4 === 3 ? '#7d2f20' : '#a8412e'); }
  px(g, 3, 26, 66, 2, '#5a2418');
  px(g, 30, 40, 12, 18, '#4a2f1c'); px(g, 31, 41, 10, 16, '#5c3b22'); px(g, 36, 41, 1, 16, '#3a2415'); px(g, 38, 49, 2, 2, '#ffd23f');
  px(g, 9, 32, 14, 12, '#3a2415'); px(g, 10, 33, 12, 10, '#ffe9a8'); px(g, 15, 33, 2, 10, '#3a2415'); px(g, 10, 37, 12, 2, '#3a2415');
  px(g, 49, 32, 14, 12, '#3a2415'); px(g, 50, 33, 12, 10, '#ffe9a8'); px(g, 55, 33, 2, 10, '#3a2415'); px(g, 50, 37, 12, 2, '#3a2415');
  px(g, 4, 56, 64, 3, '#5a3a22');
});
SPR.caveEnt = mk(60, 46, g => {
  px(g, 6, 28, 48, 16, '#4b4e55'); px(g, 8, 28, 44, 14, '#5d6169');
  circ(g, 30, 28, 24, '#4b4e55'); circ(g, 28, 26, 20, '#5d6169'); circ(g, 23, 20, 10, '#757a83');
  px(g, 21, 22, 18, 22, '#0b0d12'); circ(g, 30, 24, 9, '#0b0d12'); px(g, 24, 26, 12, 18, '#000000');
  px(g, 27, 40, 6, 4, '#1a2a3a');
  px(g, 8, 40, 6, 4, '#3a3f49'); px(g, 46, 41, 7, 3, '#3a3f49'); px(g, 16, 42, 4, 2, '#7a8190');
});
SPR.rock = [
  mk(18, 15, g => { circ(g, 9, 9, 6, '#3a3f49'); circ(g, 8, 8, 5, '#565c68'); circ(g, 6, 6, 2, '#7a8190'); }),
  mk(28, 24, g => { circ(g, 14, 14, 10, '#3a3f49'); circ(g, 13, 13, 9, '#565c68'); circ(g, 10, 9, 4, '#7a8190'); px(g, 16, 18, 6, 2, '#2f333c'); }),
  mk(22, 32, g => { tri(g, 11, 2, 28, 8, '#3a3f49'); tri(g, 10, 4, 24, 5, '#565c68'); tri(g, 5, 14, 16, 5, '#4a4f5a'); tri(g, 17, 16, 14, 4, '#4a4f5a'); })
];
const ROCK_R = [6, 9, 6], ROCK_OX = [9, 14, 11], ROCK_OY = [13, 22, 30];
SPR.bed = mk(28, 38, g => {
  px(g, 0, 0, 28, 38, '#6e4521'); px(g, 2, 2, 24, 32, '#efe6cf');
  px(g, 4, 3, 20, 8, '#ffffff'); px(g, 4, 10, 20, 1, '#d8d2c0');
  px(g, 2, 14, 24, 20, '#b5493a'); px(g, 2, 14, 24, 3, '#d96a56'); px(g, 2, 25, 24, 2, '#8f372b'); px(g, 2, 29, 24, 1, '#8f372b');
  px(g, 0, 34, 28, 4, '#5a3a22'); px(g, 0, 0, 28, 2, '#8b5a2b');
});
SPR.chest = mk(20, 18, g => {
  px(g, 0, 4, 20, 14, '#2f1c10'); px(g, 1, 8, 18, 9, '#8b5a2b'); px(g, 1, 3, 18, 6, '#a8703a'); px(g, 2, 2, 16, 2, '#b98046');
  px(g, 0, 8, 20, 1, '#2f1c10'); px(g, 8, 6, 4, 9, '#c9a227'); px(g, 9, 9, 2, 3, '#ffd23f'); px(g, 1, 15, 18, 2, '#6e4521');
});
function makeCaveTile(seed) {
  const r = mulberry32(seed);
  return mk(32, 32, g => {
    px(g, 0, 0, 32, 32, '#2a2e39');
    const pal = ['#262a34', '#303544', '#2d3140'];
    for (let i = 0; i < 12; i++) px(g, (r() * 30) | 0, (r() * 30) | 0, 2 + ((r() * 5) | 0), 2 + ((r() * 3) | 0), pal[(r() * 3) | 0]);
    for (let i = 0; i < 3; i++) { const x = (r() * 26) | 0, y = (r() * 26) | 0; px(g, x, y, 5, 1, '#1d2029'); px(g, x + 4, y + 1, 1, 3, '#1d2029'); }
  });
}
const caveTiles = [makeCaveTile(31), makeCaveTile(32), makeCaveTile(33)];
/* ---- v0.0.5: Gran Roble, aldea y casas ---- */
SPR.oak = mk(96, 112, g => {
  px(g, 36, 60, 24, 48, '#5b3a22'); px(g, 36, 60, 8, 48, '#7a4f2e'); px(g, 54, 60, 6, 48, '#3f2816');
  for (let y = 62; y < 106; y += 6) px(g, 40 + ((y / 6) % 2) * 6, y, 2, 4, '#3f2816');
  px(g, 28, 100, 10, 8, '#4a2f1c'); px(g, 58, 100, 10, 8, '#4a2f1c'); px(g, 24, 106, 8, 4, '#3f2816'); px(g, 64, 106, 8, 4, '#3f2816');
  px(g, 43, 86, 10, 22, '#140b06'); px(g, 44, 84, 8, 2, '#140b06'); px(g, 45, 96, 6, 10, '#2a1a0e'); px(g, 47, 100, 2, 6, '#ffcf6b');
  circ(g, 30, 52, 22, '#1f4a2a'); circ(g, 66, 52, 22, '#1f4a2a'); circ(g, 48, 34, 32, '#1f4a2a');
  circ(g, 30, 48, 19, '#2d6a38'); circ(g, 66, 48, 19, '#2d6a38'); circ(g, 48, 30, 28, '#2d6a38');
  circ(g, 38, 24, 16, '#3f8a47'); circ(g, 62, 34, 10, '#3f8a47'); circ(g, 22, 44, 8, '#3f8a47'); circ(g, 74, 50, 8, '#3f8a47');
  circ(g, 34, 18, 6, '#6dbb62');
  const r = mulberry32(555);
  for (let i = 0; i < 26; i++) { const a = r() * TAU, d = r() * 30; px(g, Math.round(48 + Math.cos(a) * d), Math.round(38 + Math.sin(a) * d * .8), 2, 2, i % 3 ? '#d9b45a' : '#e8c860'); }
});
SPR.house = mk(48, 46, g => {
  px(g, 3, 18, 42, 26, '#9a6a3a');
  for (let y = 20; y < 44; y += 4) px(g, 3, y, 42, 1, '#6e4521');
  for (let i = 0; i < 16; i++) { const half = Math.round(4 + i * 1.3); px(g, 24 - half, 2 + i, half * 2, 1, i % 4 === 3 ? '#a37f30' : '#c9a24a'); }
  px(g, 1, 18, 46, 2, '#8a6a20');
  px(g, 19, 28, 10, 16, '#4a2f1c'); px(g, 20, 29, 8, 14, '#5c3b22'); px(g, 25, 36, 2, 2, '#ffd23f');
  px(g, 6, 26, 9, 8, '#3a2415'); px(g, 7, 27, 7, 6, '#ffe9a8'); px(g, 10, 27, 1, 6, '#3a2415');
  px(g, 33, 26, 9, 8, '#3a2415'); px(g, 34, 27, 7, 6, '#ffe9a8'); px(g, 37, 27, 1, 6, '#3a2415');
  px(g, 3, 42, 42, 3, '#5a3a22');
});
SPR.stall = mk(80, 60, g => {
  px(g, 6, 18, 4, 40, '#6e4521'); px(g, 70, 18, 4, 40, '#6e4521');
  px(g, 4, 0, 72, 6, '#8f2a20');
  for (let x = 0; x < 80; x += 8) { const c = (x / 8) % 2 ? '#f2f0e4' : '#c23a2e'; px(g, x, 4, 8, 14, c); px(g, x + 1, 18, 6, 3, c); }
  px(g, 2, 38, 76, 18, '#8b5a2b'); px(g, 0, 36, 80, 4, '#b98046');
  for (let x = 8; x < 78; x += 10) px(g, x, 42, 1, 14, '#6e4521');
  px(g, 2, 54, 76, 2, '#5a3a22');
  px(g, 14, 32, 5, 4, '#e24a3b'); px(g, 21, 32, 5, 4, '#e24a3b'); px(g, 17, 29, 5, 4, '#e24a3b');
  px(g, 40, 30, 4, 6, '#e8463b'); px(g, 41, 28, 2, 2, '#cfe8ff');
  px(g, 56, 24, 2, 12, '#c9a36a'); px(g, 54, 34, 6, 2, '#8b5a2b'); px(g, 62, 31, 9, 5, '#8b5a2b'); px(g, 62, 33, 9, 1, '#5a3a22');
});
SPR.straw = mk(28, 16, g => {
  px(g, 0, 2, 28, 12, '#d9b45a'); px(g, 0, 12, 28, 4, '#6e4521'); px(g, 0, 2, 28, 2, '#f0d27a');
  const r = mulberry32(31); for (let i = 0; i < 16; i++) px(g, (r() * 26) | 0, 4 + ((r() * 8) | 0), 3, 1, i % 2 ? '#f0d27a' : '#b8933a');
  px(g, 2, 3, 8, 6, '#e8e0c0'); px(g, 2, 8, 8, 1, '#c9c0a0');
});
SPR.vgnd = mk(360, 400, g => {
  const c1 = '#a07c4c', c2 = '#8a6a3c', r = mulberry32(808);
  for (let dy = -44; dy <= 44; dy++) { const w = Math.floor(Math.sqrt(48 * 48 - dy * dy)); px(g, 180 - w, 196 + dy, w * 2, 1, c1); }
  px(g, 40, 197, 280, 14, c1); px(g, 170, 150, 20, 200, c1);
  px(g, 78, 144, 102, 12, c1); px(g, 272, 120, 16, 78, c1); px(g, 54, 212, 16, 70, c1); px(g, 290, 212, 16, 70, c1);
  for (let i = 0; i < 160; i++) { const x = (r() * 350) | 0, y = (r() * 395) | 0; px(g, x, y, 2, 1, c2); }
});
const houseBG = mk(240, 240, g => {
  const r = mulberry32(91);
  px(g, 0, 0, 240, 240, '#0a0a0e');
  px(g, 50, 68, 140, 122, '#6e4521'); px(g, 56, 86, 128, 90, '#c9a36a');
  for (let y = 86, k = 0; y < 176; y += 10, k++) { px(g, 56, y, 128, 1, '#a07f4a'); for (let x = 56 + (k % 2) * 18 + ((r() * 8) | 0); x < 184; x += 36) px(g, x, y, 1, 10, '#a07f4a'); }
  px(g, 50, 68, 140, 18, '#8b5a2b'); for (let y = 72; y < 84; y += 6) px(g, 50, y, 140, 1, '#6e4521'); px(g, 50, 84, 140, 3, '#4a2f1c');
  px(g, 50, 86, 6, 90, '#7a4f26'); px(g, 184, 86, 6, 90, '#7a4f26');
  px(g, 50, 176, 140, 14, '#6e4521'); px(g, 50, 176, 140, 2, '#4a2f1c');
  px(g, 106, 174, 28, 16, '#3a2415'); px(g, 108, 176, 24, 14, '#5c3b22'); px(g, 119, 176, 1, 14, '#3a2415'); px(g, 126, 183, 2, 2, '#ffd23f'); px(g, 108, 188, 24, 2, '#cfe8a8');
  px(g, 112, 72, 16, 12, '#3a2415'); px(g, 114, 74, 12, 8, '#8ecbff'); px(g, 119, 74, 2, 8, '#3a2415');
  g.globalAlpha = .12; px(g, 56, 86, 128, 6, '#000'); g.globalAlpha = 1;
});
/* ---- v0.0.7: mazmorra, herrería, telarañas ---- */
SPR.dDoor = mk(40, 44, g => {
  px(g, 0, 12, 40, 32, '#4b4e55'); circ(g, 20, 16, 18, '#4b4e55'); px(g, 2, 14, 36, 4, '#5d6169');
  px(g, 8, 20, 24, 24, '#0b0d12'); circ(g, 20, 22, 12, '#0b0d12');
  px(g, 10, 34, 20, 3, '#3a3f49'); px(g, 12, 38, 16, 3, '#2f333c'); px(g, 14, 41, 12, 3, '#262a31');
  px(g, 17, 26, 6, 2, '#8a2a2a'); px(g, 19, 24, 2, 6, '#8a2a2a');
  px(g, 4, 18, 3, 3, '#7a7e86'); px(g, 33, 18, 3, 3, '#7a7e86'); px(g, 1, 38, 6, 4, '#3a3f49'); px(g, 33, 38, 6, 4, '#3a3f49');
});
SPR.anvil = mk(24, 16, g => {
  px(g, 6, 10, 12, 6, '#3a3f49'); px(g, 2, 4, 20, 6, '#565c68'); px(g, 0, 5, 4, 3, '#565c68'); px(g, 3, 4, 16, 1, '#8a93a3'); px(g, 8, 8, 8, 2, '#2f333c');
});
function makeWeb(sz) {
  return mk(sz, sz, g => {
    for (const a of [0, .39, .78, 1.18, 1.57]) for (let r = 0; r < sz; r++) px(g, Math.round(Math.cos(a) * r), Math.round(Math.sin(a) * r), 1, 1, '#e6e6f0');
    for (let r = sz * .25; r < sz; r += sz * .22) for (let i = 0; i <= 24; i++) {
      const a = i / 24 * 1.57, rr = r * (1 - .1 * Math.sin(i / 24 * Math.PI));
      px(g, Math.round(Math.cos(a) * rr), Math.round(Math.sin(a) * rr), 1, 1, '#cfcfe0');
    }
  });
}
SPR.web = makeWeb(34); SPR.web2 = makeWeb(56);
/* ---- v1.1: sprites nuevos (carpa, estantería, suelo de biblioteca, casa del Alquimista) ---- */
SPR.tent = mk(56, 44, g => {
  for (let y = 4; y <= 38; y++) { const half = Math.round((y - 4) / 34 * 26); for (let x = 28 - half; x < 28 + half; x++) px(g, x, y, 1, 1, (Math.floor((x - 28 + 40) / 6) & 1) ? '#c23a2e' : '#eadfc4'); }
  px(g, 28, 4, 1, 34, '#7a2a20'); px(g, 22, 22, 12, 16, '#2a1a14'); px(g, 24, 24, 8, 14, '#3a2415'); px(g, 27, 22, 2, 16, '#14100e');
  px(g, 2, 38, 52, 3, '#5a3a22'); px(g, 27, 0, 1, 6, '#5a3a22'); px(g, 28, 0, 7, 3, '#e8b84a'); px(g, 28, 3, 5, 1, '#c9a227');
  px(g, 8, 34, 3, 4, '#d9a56a'); px(g, 45, 34, 3, 4, '#8a5a2b');
});
SPR.shelf = mk(24, 40, g => {
  const r = mulberry32(777), C = ['#8a1e32', '#2a4a8a', '#2f6a3a', '#c9a227', '#5b2d8a', '#8a5a2b', '#3a7a8a'];
  px(g, 0, 0, 24, 40, '#3a2415'); px(g, 2, 3, 20, 35, '#22140c'); px(g, 0, 0, 24, 3, '#6e4521'); px(g, 0, 0, 24, 1, '#8b5a2b');
  for (let row = 0; row < 3; row++) {
    const y0 = 4 + row * 12;
    for (let x = 3; x < 21;) { const w = 2 + ((r() * 2) | 0), h = 7 + ((r() * 4) | 0); px(g, x, y0 + 11 - h, w, h, C[(r() * C.length) | 0]); px(g, x, y0 + 11 - h, 1, h, 'rgba(255,255,255,.18)'); x += w; }
    px(g, 2, y0 + 11, 20, 1, '#5a3a22');
  }
  px(g, 0, 38, 24, 2, '#2a1a10');
});
function makeLibTile(seed) {
  const r = mulberry32(seed);
  return mk(32, 32, g => { px(g, 0, 0, 32, 32, '#2b1d20'); for (let y = 0; y < 32; y += 8) { px(g, 0, y, 32, 1, '#1c1215'); for (let x = ((y / 8) % 2) * 14 + ((r() * 6) | 0); x < 32; x += 24) px(g, x, y, 1, 8, '#1c1215'); } for (let i = 0; i < 10; i++) px(g, (r() * 32) | 0, (r() * 32) | 0, 2, 1, '#35252a'); });
}
const libTiles = [makeLibTile(121), makeLibTile(122), makeLibTile(123)];
const alchBG = mk(240, 240, g => {
  g.drawImage(houseBG, 0, 0);
  px(g, 58, 79, 124, 3, '#4a2f1c');
  const C = ['#d6202a', '#3a7fc9', '#4fcf4f', '#9b59d6', '#e8b84a'];
  for (let i = 0; i < 13; i++) { const x = 62 + i * 9; if (x > 106 && x < 130) continue; px(g, x, 70, 5, 9, C[i % 5]); px(g, x + 1, 68, 3, 2, '#cfe8ff'); px(g, x + 1, 71, 1, 4, 'rgba(255,255,255,.5)'); }
  px(g, 60, 86, 2, 8, '#3f8a47'); px(g, 64, 86, 2, 6, '#5aa85a'); px(g, 170, 86, 2, 8, '#8a5a2b'); px(g, 174, 86, 2, 6, '#c23a2e');
  px(g, 98, 140, 44, 22, '#5b2d8a'); px(g, 100, 142, 40, 18, '#7a3fb0'); px(g, 98, 140, 44, 1, '#d9a63a'); px(g, 98, 161, 44, 1, '#d9a63a');
  px(g, 150, 150, 18, 14, '#6e4521'); px(g, 152, 144, 4, 8, '#2a4a8a'); px(g, 158, 146, 4, 6, '#8a1e32');
});
/* ---- v1.1 (2): losetas de la playa y del fondo marino ---- */
function makeSandTile(seed) {
  const r = mulberry32(seed);
  return mk(32, 32, g => { px(g, 0, 0, 32, 32, '#e3cf94'); for (let i = 0; i < 26; i++) px(g, (r() * 32) | 0, (r() * 32) | 0, 1, 1, r() < .5 ? '#d3bd80' : '#efe0aa'); for (let i = 0; i < 3; i++) px(g, (r() * 30) | 0, (r() * 30) | 0, 2, 1, '#cdb676'); });
}
const beachTiles = [makeSandTile(31), makeSandTile(32), makeSandTile(33)];
function makeSubTile(seed) {
  const r = mulberry32(seed);
  return mk(32, 32, g => { px(g, 0, 0, 32, 32, '#24444c'); for (let i = 0; i < 22; i++) px(g, (r() * 32) | 0, (r() * 32) | 0, 1, 1, r() < .5 ? '#2f5660' : '#1b363d'); for (let i = 0; i < 3; i++) px(g, (r() * 28) | 0, (r() * 30) | 0, 4, 1, '#3a6a74'); px(g, 0, 0, 32, 1, '#1b363d'); px(g, 0, 0, 1, 32, '#1b363d'); });
}
const subTiles = [makeSubTile(41), makeSubTile(42), makeSubTile(43)];
const smithBG = mk(240, 240, g => {
  g.drawImage(houseBG, 0, 0);
  px(g, 72, 74, 76, 3, '#4a2f1c');                                        // estante de herramientas
  px(g, 76, 66, 2, 10, '#8a93a3'); px(g, 74, 64, 6, 3, '#6b6b6b');        // martillo
  px(g, 92, 66, 2, 10, '#8a93a3'); px(g, 90, 64, 2, 4, '#8a93a3'); px(g, 94, 64, 2, 4, '#8a93a3'); // tenazas
  px(g, 108, 67, 8, 3, '#8a93a3'); px(g, 108, 70, 2, 6, '#8b5a2b');       // pala
  px(g, 126, 66, 2, 10, '#8a93a3'); px(g, 124, 64, 6, 3, '#6b6b6b');
  px(g, 142, 68, 4, 8, '#8b5a2b');                                        // cubo
  px(g, 156, 70, 24, 16, '#5d6169'); px(g, 158, 72, 20, 12, '#3a3f49'); px(g, 162, 76, 12, 8, '#ff7a1a'); px(g, 166, 78, 4, 4, '#ffd23f'); // fragua
  px(g, 164, 96, 10, 12, '#6e4521'); px(g, 164, 96, 10, 2, '#8b5a2b'); px(g, 166, 90, 1, 8, '#c9c9d4'); px(g, 169, 88, 1, 10, '#c9c9d4'); // barril con espadas
});
const dungeonBG = mk(240, 240, g => {
  const r = mulberry32(612);
  px(g, 0, 0, 240, 240, '#17161d');
  px(g, 20, 40, 200, 180, '#2b2a35');
  for (let y = 40, k = 0; y < 220; y += 20, k++) { px(g, 20, y, 200, 1, '#1f1e27'); for (let x = 20 + (k % 2) * 20; x < 220; x += 40) px(g, x, y, 1, 20, '#1f1e27'); }
  for (let i = 0; i < 46; i++) px(g, 22 + ((r() * 194) | 0), 42 + ((r() * 176) | 0), 2, 1, '#35343f');
  px(g, 0, 0, 240, 40, '#3a3946'); px(g, 0, 40, 20, 200, '#33323e'); px(g, 220, 40, 20, 200, '#33323e'); px(g, 0, 220, 240, 20, '#3a3946');
  for (let y = 6, k = 0; y < 40; y += 8, k++) { px(g, 0, y, 240, 1, '#2a2933'); for (let x = (k % 2) * 12; x < 240; x += 24) px(g, x, y, 1, 8, '#2a2933'); }
  for (let y = 226, k = 0; y < 240; y += 8, k++) { px(g, 0, y, 240, 1, '#2a2933'); for (let x = (k % 2) * 12; x < 240; x += 24) px(g, x, y, 1, 8, '#2a2933'); }
  for (let x = 4; x < 20; x += 8) { px(g, x, 40, 1, 180, '#2a2933'); px(g, 220 + x - 0, 40, 1, 180, '#2a2933'); }
  px(g, 0, 40, 240, 3, '#1f1e27'); px(g, 20, 218, 200, 2, '#1f1e27');  px(g, 104, 10, 32, 32, '#0e0d12'); px(g, 106, 12, 28, 30, '#17161d'); px(g, 104, 8, 32, 3, '#4a4958');   // hueco de la puerta de bajada
  px(g, 104, 220, 32, 20, '#0e0d12'); px(g, 106, 222, 28, 18, '#17161d'); px(g, 104, 218, 32, 3, '#4a4958'); // entrada
  g.globalAlpha = .18; px(g, 20, 43, 200, 8, '#000'); px(g, 20, 43, 8, 175, '#000'); px(g, 212, 43, 8, 175, '#000'); px(g, 20, 210, 200, 8, '#000'); g.globalAlpha = 1;
});
const cabinBG = mk(240, 240, g => {
  const r = mulberry32(77);
  px(g, 0, 56, 240, 184, '#b88a55');
  for (let y = 56, k = 0; y < 224; y += 12, k++) {
    px(g, 0, y + 1, 240, 11, k % 2 ? '#c0925c' : '#b88a55'); px(g, 0, y, 240, 1, '#8a6234');
    for (let x = (k % 2) * 22 + 8 + ((r() * 6) | 0); x < 240; x += 44) px(g, x, y, 1, 12, '#8a6234');
  }
  // alfombra
  for (let dy = -22; dy <= 22; dy++) {
    const w1 = Math.floor(54 * Math.sqrt(1 - (dy / 22) * (dy / 22))), w2 = Math.floor(46 * Math.sqrt(Math.max(0, 1 - (dy / 17) * (dy / 17))));
    px(g, 120 - w1, 150 + dy, w1 * 2, 1, '#c9a24a'); px(g, 120 - w1 + 2, 150 + dy, Math.max(0, w1 * 2 - 4), 1, '#7a3b3b');
    if (Math.abs(dy) <= 17) px(g, 120 - w2, 150 + dy, w2 * 2, 1, '#a14e4e');
  }
  px(g, 100, 146, 40, 8, '#c9a24a'); px(g, 102, 148, 36, 4, '#7a3b3b');
  // paredes
  px(g, 0, 0, 240, 56, '#8b5a2b');
  for (let y = 6; y < 52; y += 7) px(g, 0, y, 240, 1, '#6e4521');
  px(g, 0, 52, 240, 6, '#4a2f1c');
  px(g, 0, 56, 16, 184, '#7a4f26'); px(g, 224, 56, 16, 184, '#7a4f26');
  for (const x of [4, 10, 228, 234]) px(g, x, 56, 1, 184, '#5f3d1d');
  px(g, 14, 56, 2, 168, '#4a2f1c'); px(g, 224, 56, 2, 168, '#4a2f1c');
  px(g, 0, 224, 240, 16, '#6e4521');
  for (let x = 6; x < 240; x += 10) px(g, x, 226, 1, 14, '#5a3a22');
  px(g, 0, 224, 240, 2, '#4a2f1c');
  // puerta
  px(g, 106, 222, 28, 18, '#3a2415'); px(g, 108, 224, 24, 16, '#5c3b22'); px(g, 119, 224, 1, 16, '#3a2415');
  px(g, 126, 232, 2, 2, '#ffd23f'); px(g, 108, 238, 24, 2, '#cfe8a8');
  // ventana
  px(g, 98, 12, 36, 30, '#3a2415'); px(g, 101, 15, 30, 24, '#8ecbff'); px(g, 114, 15, 4, 24, '#3a2415'); px(g, 101, 25, 30, 3, '#3a2415');
  px(g, 104, 18, 8, 6, '#e8f6ff');
  g.globalAlpha = .14; g.fillStyle = '#fff3b0'; g.beginPath(); g.moveTo(100, 58); g.lineTo(132, 58); g.lineTo(168, 134); g.lineTo(118, 134); g.fill(); g.globalAlpha = 1;
  // estantes con objetos
  px(g, 20, 30, 60, 4, '#4a2f1c'); px(g, 26, 22, 8, 8, '#b5493a'); px(g, 40, 24, 6, 6, '#6aa0c9'); px(g, 56, 21, 10, 9, '#d9b45a'); px(g, 70, 25, 6, 5, '#7fb069');
  px(g, 150, 30, 60, 4, '#4a2f1c'); px(g, 156, 24, 7, 6, '#f2f0e4'); px(g, 168, 20, 9, 10, '#8f5fa8'); px(g, 184, 25, 6, 5, '#b5493a'); px(g, 196, 22, 9, 8, '#d9b45a');
  // sombras en bordes del suelo
  g.globalAlpha = .12; px(g, 0, 58, 240, 6, '#000'); px(g, 16, 58, 6, 166, '#000'); px(g, 218, 58, 6, 166, '#000'); px(g, 16, 216, 208, 8, '#000'); g.globalAlpha = 1;
});


/* =====================================================================
   Mundo: árboles (con rejilla espacial) y decoración
   ===================================================================== */
const GS = 64, TREE_R = 6.5;
let decor = [], trees = [], GW = 0, GH = 0, grid = [], curTiles = tiles, MINX = 18, MAXX = 1582, MINY = 46, MAXY = 1588, curMap = null;
const MAPS = {}, OAK = { x: 350, y: 1150 };
const TOAD = { x0: 64, y0: 120, ax: 130, ay: 78, open: false, pos: 0, eyes: 0, hop: 0, flash: 0, blk: null, asd: null, vis: null };
function newMap(W, H, b, tilesSet) {
  const gw = Math.ceil(W / GS), gh = Math.ceil(H / GS);
  return { W, H, GW: gw, GH: gh, trees: [], grid: Array.from({ length: gw * gh }, () => []), decor: [], b, tiles: tilesSet || tiles, inter: [], touch: [], floor: [] };
}
function useMap(m) {
  curMap = m; WW = m.W; WH = m.H; trees = m.trees; grid = m.grid; GW = m.GW; GH = m.GH; decor = m.decor;
  MINX = m.b[0]; MAXX = m.b[1]; MINY = m.b[2]; MAXY = m.b[3]; curTiles = m.tiles;
}
function addObs(x, y, props) {
  const t = Object.assign({ x, y, v: 0, v0: 0, wob: 0, wdir: 1 }, props); trees.push(t);
  grid[clamp(Math.floor(y / GS), 0, GH - 1) * GW + clamp(Math.floor(x / GS), 0, GW - 1)].push(t); return t;
}
function addTree(x, y, v) { return addObs(x, y, { v, v0: v }); }
function treeNear(x, y, d) {
  const gx = Math.floor(x / GS), gy = Math.floor(y / GS);
  for (let j = gy - 1; j <= gy + 1; j++) for (let i = gx - 1; i <= gx + 1; i++) {
    if (i < 0 || j < 0 || i >= GW || j >= GH) continue;
    const a = grid[j * GW + i];
    for (let k = 0; k < a.length; k++) if (Math.hypot(a[k].x - x, a[k].y - 2 - y) < d) return true;
  }
  return false;
}
MAPS.forest = newMap(1600, 1600, [18, 1582, 46, 1588]); useMap(MAPS.forest);
(function buildWorld() {
  const r = mulberry32(20261108);
  const RES = [{ x: 800, y: 770, r: 100 }, { x: 1320, y: 520, r: 80 }];
  const inRes = (x, y, pad) => RES.some(q => Math.hypot(x - q.x, y - q.y) < q.r + pad);
  // bordes: muro de árboles
  for (let x = 8; x < WW; x += 18) { addTree(x + r() * 6, 30 + r() * 10, (r() * 3) | 0); addTree(x + r() * 6, WH - 4 - r() * 5, (r() * 3) | 0); }
  for (let y = 56; y < WH - 10; y += 20) { addTree(6 + r() * 6, y, (r() * 3) | 0); addTree(WW - 6 - r() * 6, y, (r() * 3) | 0); }
  // bosquecillos
  for (let c = 0; c < 7; c++) {
    const cx = 160 + r() * (WW - 320), cy = 200 + r() * (WH - 400);
    if (inRes(cx, cy, 60)) continue;
    for (let n = 0, tries = 0; n < 11 && tries < 80; tries++) {
      const a = r() * TAU, d = r() * 55, x = cx + Math.cos(a) * d, y = cy + Math.sin(a) * d;
      if (inRes(x, y, 0) || treeNear(x, y, 20)) continue; addTree(x, y, (r() * 3) | 0); n++;
    }
  }
  // árboles sueltos
  for (let n = 0, tries = 0; n < 130 && tries < 5000; tries++) {
    const x = 60 + r() * (WW - 120), y = 90 + r() * (WH - 150);
    if (inRes(x, y, 0)) continue;
    if (treeNear(x, y, 28)) continue;
    addTree(x, y, (r() * 3) | 0); n++;
  }
  // árboles del borde: sin manzanas (serían inalcanzables)
  for (const t of trees) if (t.v === 1 && (t.y < 60 || t.y > WH - 30 || t.x < 30 || t.x > WW - 30)) { t.v = 0; t.v0 = 0; }
  // estructuras: cabaña y entrada de la cueva (al final para no alterar los índices de los árboles)
  const FC = { x: 800, y: 760 }, CE = { x: 1320, y: 520 };
  addObs(FC.x, FC.y, { spr: SPR.cabinExt, ox: 36, oy: 58, r: 10, struct: true, sw: 60 });
  addObs(FC.x - 18, FC.y, { r: 10, struct: true, noDraw: true }); addObs(FC.x + 18, FC.y, { r: 10, struct: true, noDraw: true });
  addObs(CE.x, CE.y, { spr: SPR.caveEnt, ox: 30, oy: 44, r: 10, struct: true, sw: 50 });
  addObs(CE.x - 17, CE.y, { r: 10, struct: true, noDraw: true }); addObs(CE.x + 17, CE.y, { r: 10, struct: true, noDraw: true });
  curMap.touch.push({ id: 'cabinDoor', x: FC.x, y: FC.y + 8, r: 13, armed: true, fn: () => enterCabin() });
  curMap.inter.push({ id: 'caveEnt', x: CE.x, y: CE.y + 14, r: 26, fn: () => enterCave() });
  // el Gran Roble (entrada a la aldea)
  addObs(OAK.x, OAK.y, { spr: SPR.oak, ox: 48, oy: 108, r: 12, struct: true, sw: 56, fade: 40 });
  addObs(OAK.x - 15, OAK.y, { r: 11, struct: true, noDraw: true }); addObs(OAK.x + 15, OAK.y, { r: 11, struct: true, noDraw: true });
  curMap.inter.push({ id: 'oak', x: OAK.x, y: OAK.y + 16, r: 30, fn: () => enterVillage() });
  for (const t of trees) if (!t.struct && Math.hypot(t.x - OAK.x, t.y - OAK.y) < 70) t.gone = true; // despeja el claro (sin alterar índices)
  // Apertura del Sapo (arriba a la izquierda): hueco sin árboles en el borde que lleva al pantano; el sapo duerme delante
  for (const t of trees) if (!t.struct && t.y > 50 && t.y < 210 && ((t.x >= 30 && t.x < 215) || (t.x < 30 && t.y > 88 && t.y < 150))) t.gone = true;
  for (const arr of grid) for (let i = arr.length - 1; i >= 0; i--) if (arr[i].gone) arr.splice(i, 1);
  {
    const rr = mulberry32(98127), put = (x, y) => addTree(x + rr() * 2 - 1, y + rr() * 2 - 1, rr() < .5 ? 0 : 2);
    for (let x = 18; x <= 96; x += 13) { put(x, 92); put(x, 150); }                         // árboles a ambos lados de la apertura
    TOAD.blk = addObs(TOAD.x0, TOAD.y0, { r: 22, struct: true, noDraw: true });
    TOAD.asd = addObs(TOAD.ax, TOAD.ay, { r: 22, struct: true, noDraw: true });
    TOAD.vis = { x: TOAD.x0, y: TOAD.y0, v: 0, v0: 0, wob: 0, wdir: 1, struct: true, sw: 58, draw: drawToad }; trees.push(TOAD.vis);
    curMap.floor.push({ x: 0, y: 0, draw: drawToadLane });
    curMap.touch.push({ id: 'swampGate', x: 26, y: 118, r: 26, armed: true, fn: () => enterSwamp() });
    toadSet(false);
  }
  for (const t of trees) if (!t.struct && t.x > 1340 && t.y > 1340 && t.x < 1572 && t.y < 1572) t.gone = true; // zona de roca y ceniza del Volcán
  for (const arr of grid) for (let i = arr.length - 1; i >= 0; i--) if (arr[i].gone) arr.splice(i, 1);
  addObs(1490, 1478, { draw: t => ctx.drawImage(SPR.volcano, Math.round(t.x - 56), Math.round(t.y - 96)), r: 30, struct: true, sw: 90 });
  curMap.floor.push({ x: 0, y: 0, draw: drawVolcanoGround });
  curMap.inter.push({ id: 'volcano', x: 1490, y: 1512, r: 28, fn: () => askVolcano() });
  { const R = RUNES.forest; // v1.1: runa del bosque y sitio del Alquimista
    addObs(R.x, R.y, { draw: t => drawRune(t, 'forest'), r: 9, struct: true, sw: 20 });
    curMap.inter.push({ id: 'runeF', x: R.x, y: R.y + 16, r: 28, cond: () => R.on, fn: () => openRuneMenu('forest') });
    ALCH.col = addObs(ALCH.x, ALCH.y, { r: .5, struct: true, noDraw: true });
    curMap.inter.push({ id: 'alchF', x: ALCH.x, y: ALCH.y + 16, r: 28, cond: () => alchStage === 1 && !alchWalking, fn: () => talkAlchForest() }); }
  { // v1.1(2): corredor a la playa (derecha, un poco arriba del centro) cerrado por un muro de espinas
    for (const t of trees) if (!t.struct && ((t.x > 1494 && t.x < 1620 && t.y > 590 && t.y < 700) || (t.x > 1040 && t.x <= 1494 && t.y > 600 && t.y < 684))) t.gone = true;
    for (const arr of grid) for (let i = arr.length - 1; i >= 0; i--) if (arr[i].gone) arr.splice(i, 1);
    const rr = mulberry32(4242), put = (x, y) => addTree(x + rr() * 2 - 1, y + rr() * 2 - 1, rr() < .5 ? 0 : 2);
    for (let x = 1500; x <= 1578; x += 13) { addObs(x, 596, { r: 7, struct: true, noDraw: true }); addObs(x, 692, { r: 7, struct: true, noDraw: true }); if (x >= 1514) { put(x, 594); put(x, 698); } }
    for (let y = 604; y <= 688; y += 12) THORNS.push(addObs(1520, y, { draw: drawThorn, r: 8, struct: true, sw: 18 }));
    curMap.floor.push({ x: 0, y: 0, draw: drawBeachLane });
    curMap.touch.push({ id: 'beachGate', x: 1574, y: 640, r: 20, armed: true, fn: () => enterBeach() });
  }
  for (const t of trees) if (!t.struct && Math.hypot(t.x - 1010, t.y - 230) < 80) t.gone = true;
  curMap.floor.push({ x: 0, y: 0, draw: () => drawRitualAt(RIT.forest.x, RIT.forest.y, 1.7) });
  curMap.touch.push({ id: 'ritualF', x: 1010, y: 230, r: 22, armed: true, noDash: true, fn: () => stepRitual('forest') });
  decor.length = 0;
  for (let i = 0; i < 480; i++) decor.push({ x: (r() * WW) | 0, y: (r() * WH) | 0, t: (r() * 7) | 0 });



})();

const FLOWER = ['#ffffff', '#ffe14d', '#ff8fc2', '#b7a3ff'];
function drawDecor(d) {
  if (d.t === 12) { rect(d.x, d.y, 3, 1, '#23212c'); rect(d.x + 2, d.y + 1, 2, 1, '#23212c'); rect(d.x + 3, d.y + 2, 1, 2, '#23212c'); return; }
  if (d.t === 13) { rect(d.x, d.y, 4, 1, '#cfc9b5'); rect(d.x, d.y - 1, 1, 1, '#cfc9b5'); rect(d.x + 3, d.y + 1, 1, 1, '#cfc9b5'); return; }
  if (d.t === 14) { rect(d.x, d.y, 5, 2, '#4a0f1a'); rect(d.x + 1, d.y - 1, 3, 1, '#5e1422'); rect(d.x + 1, d.y + 2, 2, 1, '#4a0f1a'); return; }
  if (d.t === 15) { rect(d.x, d.y, 5, 2, '#46613a'); rect(d.x + 1, d.y - 1, 3, 1, '#5a7a48'); return; }
  if (d.t === 9) { rect(d.x, d.y - 3, 1, 4, '#6b7a3c'); rect(d.x + 2, d.y - 4, 1, 5, '#59673a'); rect(d.x + 1, d.y - 2, 1, 3, '#7d8c47'); return; }
  if (d.t === 10) { rect(d.x, d.y, 4, 2, '#59673a'); rect(d.x + 1, d.y - 1, 2, 1, '#6b7a3c'); return; }
  if (d.t === 11) { rect(d.x, d.y, 3, 1, '#c9c2a8'); rect(d.x + 1, d.y + 1, 1, 2, '#8f8872'); return; }
  if (d.t === 7) { rect(d.x, d.y, 2, 3, '#4fd8ff'); rect(d.x, d.y, 1, 1, '#bff3ff'); return; }
  if (d.t === 8) { rect(d.x, d.y, 3, 2, '#3a4252'); return; }
  if (d.t < 4) { rect(d.x, d.y, 2, 2, FLOWER[d.t]); rect(d.x, d.y + 2, 1, 1, '#2f6a2b'); }
  else if (d.t === 4) { rect(d.x, d.y, 4, 2, '#8e9aa0'); rect(d.x, d.y, 2, 1, '#bcc7cb'); }
  else if (d.t === 5) { rect(d.x, d.y, 3, 1, '#d94b3d'); rect(d.x + 1, d.y + 1, 1, 2, '#f2e9d0'); }
  else { rect(d.x, d.y, 1, 3, '#3b7632'); rect(d.x + 2, d.y + 1, 1, 2, '#3b7632'); }
}

/* =====================================================================
   Colisiones
   ===================================================================== */
function resolve(e, r) {
  let hit = false;
  const gx = Math.floor(e.x / GS), gy = Math.floor(e.y / GS);
  if (!e.fly) for (let j = gy - 1; j <= gy + 1; j++) for (let i = gx - 1; i <= gx + 1; i++) {
    if (i < 0 || j < 0 || i >= GW || j >= GH) continue;
    const a = grid[j * GW + i];
    for (let k = 0; k < a.length; k++) {
      const t = a[k], cx = t.x, cy = t.y - 2;
      let dx = e.x - cx, dy = e.y - cy, d = Math.hypot(dx, dy); const m = r + (t.r || TREE_R);
      if (d < m) { if (d < 0.001) { dx = 1; dy = 0; d = 1; } e.x = cx + dx / d * m; e.y = cy + dy / d * m; hit = true; }
    }
  }
  const ox = e.x, oy = e.y;
  e.x = clamp(e.x, MINX, MAXX); e.y = clamp(e.y, MINY, MAXY);
  if (e.x !== ox || e.y !== oy) hit = true;
  return hit;
}
function moveEnt(e, dx, dy, r) {
  const len = Math.hypot(dx, dy); if (len < 1e-6) return false;
  const n = Math.max(1, Math.ceil(len / 4)); let hit = false;
  for (let i = 0; i < n; i++) {
    e.x += dx / n; if (resolve(e, r)) hit = true;
    e.y += dy / n; if (resolve(e, r)) hit = true;
  }
  return hit;
}
function blocked(x0, y0, x1, y1) {
  const d = Math.hypot(x1 - x0, y1 - y0), n = Math.ceil(d / 10);
  for (let i = 1; i < n; i++) { const t = i / n; if (treeNear(x0 + (x1 - x0) * t, y0 + (y1 - y0) * t, 8)) return true; }
  return false;
}

/* =====================================================================
   Estado del juego
   ===================================================================== */
const P = {};
let boars = [], parts = [], texts = [], ghosts = [];
const cam = { x: 0, y: 0 };
const combo = { n: 0, t: 0, ent: null, x: 0, y: 0, pop: 0, max: 0 };
let gt = 0, hitstop = 0, shake = 0, redFlash = 0, spawnT = 3, kills = 0;
let atkBuf = 0, dashBuf = 0, heldA = false, paused = false, dead = false, last = performance.now();
let hpGhost = 1;
let items = [], wobbling = [];
const inv = new Array(10).fill(null);
let quickId = null;
let sk = {}, slotH = [null, null, null], cds = {}, fireT = 0, smashes = [], shocks = [], xpLblTxt = '';
let blackWaves = [], projs = [], puddles = [], thornT = 0, markState = null, upg = { heart: 0, core: 0, spell: 0, lung: 0, fur: 0, wis: 0 }, smithFreed = false, bossDefeated = false, elderReward = false, fangSeen = false, smithFangDone = false, stats = { kills: {}, dashes: 0, backstabs: 0, spiderDun: 0, fangs: 0, gold: 0 }, qClaimed = {}, lastGold = -1, dayT = 0, dayCount = 0;
const hReady = [true, true, true];
let curZone = 'cabin', graceUntil = 1, nearInter = null, aTap = false, quakes = [];
let healCd = 0, chestOpened = false, potionTxt = '', poisonTxt = '', cine = null;
let gold = 0, elderMet = false, elderIdx = 0, curHouse = 0, dlg = null;
const equip = new Array(6).fill(null);
const shopHas = { sword: true, armor: true };
const store = { forest: { boars: [], items: [], spawnT: 3, init: false } };
const fx = { phase: 0, t: 0, fn: null, hold: 0, dur: .35 };
const chestInv = new Array(10).fill(null);

function resetGame() {
  resetV12();
  Object.assign(P, {
    x: 120, y: 170, r: 4.5, hp: CFG.playerHp, max: CFG.playerHp,
    ang: Math.PI / 2, vx: 0, vy: 0, kx: 0, ky: 0, speed: 0, anim: 0, running: false,
    atkT: -1, atkCd: 0, atkDir: 0, atkSide: 1, atkBack: false, hitSet: new Set(),
    dashT: 0, dashCd: 0, dashDir: 0, dashEndAt: -99, inv: 0, hurtT: 0, ghostT: 0, dustT: 0, dead: false
  });
  curZone = 'cabin'; useMap(MAPS.cabin); chestInv.fill(null); chestInv[0] = { id: 'map', n: 1 }; chestOpened = false; healCd = 0;
  gold = 0; equip.fill(null); shopHas.sword = true; shopHas.armor = true; elderMet = false; elderIdx = 0; curHouse = 0; dlg = null; P.drinkT = 0;
  upg = { heart: 0, core: 0, spell: 0, lung: 0, fur: 0, wis: 0 }; vol = { floor: 1, seed: 1, cleared: false, doorOn: false, spawned: false, corpse: null }; titanDead = false; fireFx = []; fireWaves = []; flashWhite = 0; P.burnT = 0; P.burnN = 0; smithFreed = false; bossDefeated = false; elderReward = false; fangSeen = false; smithFangDone = false; stats = { kills: {}, dashes: 0, backstabs: 0, spiderDun: 0, fangs: 0, gold: 0 }; qClaimed = {}; lastGold = -1; dayT = 0; dayCount = 0; P.lockT = 0; P.slowT = 0; P.poisonT = 0; P.poisonN = 0; dun.cleared = false;
  store.forest = { boars: [], items: [], spawnT: 3, init: false };
  MAPS.forest.trees.forEach(t => { t.v = t.v0; t.wob = 0; });
  cine = null; toadSet(false); P.poisonDmg = 8;
  alchStage = 0; alchWalking = false; wizDead = false; libOpen = false; wolfUnlocked = false; petType = null; pet = null; mountEnt = null; P.mount = null; P.bleedT = 0; P.bleedN = 0; wizWarn = [];
  thornBurned = false; thornFire = null; fisherFreed = false; krakenDead = false; inkT = 0; whirls = []; fishing = null; P.air = 10; P.pullT = 0; syncThorns(); syncLibDoor(); hideFishUi();
  for (const k in RUNES) RUNES[k].on = false; for (const k of POT_IDS) { potCd[k] = 0; potBuff[k] = 0; } syncAlchHouse();
  boars = []; parts = []; texts = []; ghosts = []; items = []; wobbling = []; quakes = []; graceUntil = 1; fx.phase = 0; nearInter = null;
  inv.fill(null); quickId = null; refreshQuick();
  sk = {}; slotH = [null, null, null]; cds = {}; fireT = 0; smashes = []; shocks = []; projs = []; blackWaves = []; puddles = []; thornT = 0; markState = null;
  P.lvl = 1; P.xp = 0; P.sp = 0; P.dashOff = false; P.dashHit = new Set(); recalcMax(); P.hp = P.max; refreshHSlots();
  combo.n = 0; combo.ent = null; combo.max = 0;
  gt = 0; hitstop = 0; shake = 0; redFlash = 0; kills = 0; atkBuf = 0; dashBuf = 0; spawnT = 3; dead = false; hpGhost = 1;
  snapCam();
}

/* =====================================================================
   Entrada
   ===================================================================== */
const J = { x: 0, y: 0, mag: 0, run: false };
const keys = new Set();
const zone = $('joyZone'), jbase = $('joyBase'), jstick = $('joyStick'), jarrow = $('joyArrow'), jhint = $('joyHint');
const JR = 46; let joyId = null, jbx = 0, jby = 0;

function moveJoy(e) {
  const r = zone.getBoundingClientRect();
  let dx = e.clientX - r.left - jbx, dy = e.clientY - r.top - jby;
  const d = Math.hypot(dx, dy), m = Math.min(1, d / JR);
  if (d > JR) { dx *= JR / d; dy *= JR / d; }
  jstick.style.transform = `translate(${dx}px,${dy}px)`;
  const a = Math.atan2(dy, dx);
  J.x = Math.cos(a); J.y = Math.sin(a); J.mag = m; J.run = m >= CFG.runThreshold;
  jbase.classList.toggle('run', J.run);
  jarrow.style.transform = `rotate(${a}rad)`;
}
function clearJoy() {
  joyId = null; J.x = J.y = J.mag = 0; J.run = false;
  jbase.classList.remove('on', 'run'); jstick.style.transform = 'translate(0,0)';
}
zone.addEventListener('pointerdown', e => {
  if (joyId !== null || paused) return;
  e.preventDefault(); joyId = e.pointerId;
  try { zone.setPointerCapture(e.pointerId); } catch (_) {}
  const r = zone.getBoundingClientRect();
  jbx = e.clientX - r.left; jby = e.clientY - r.top;
  jbase.style.transform = `translate(${jbx - 60}px,${jby - 60}px)`;
  jbase.classList.add('on'); jhint.style.opacity = 0;
  moveJoy(e);
});
zone.addEventListener('pointermove', e => { if (e.pointerId === joyId) { e.preventDefault(); moveJoy(e); } });
const endJoy = e => { if (e.pointerId === joyId) clearJoy(); };
zone.addEventListener('pointerup', endJoy);
zone.addEventListener('pointercancel', endJoy);


/* Grovebound 1.4.0 — panel de seis direcciones */
const moveModeButton = $('moveMode');
const directionPad = $('directionPad');
const directionHeld = new Set();
const directionVectors = {
  'up-left':[-1,-1],up:[0,-1],'up-right':[1,-1],
  'down-left':[-1,1],down:[0,1],'down-right':[1,1]
};

const runningDirections = new Set();
const lastDirectionTap = new Map();
const DOUBLE_TAP_MS = 330;
function refreshDirectionInput(){
  let x=0,y=0,run=false;
  for(const key of directionHeld){
    const v=directionVectors[key];
    if(v){x+=v[0];y+=v[1];}
    if(runningDirections.has(key))run=true;
  }
  const mag=Math.hypot(x,y);
  if(mag){J.x=x/mag;J.y=y/mag;J.mag=1;J.run=run;}
  else if(!joyId){J.x=J.y=J.mag=0;J.run=false;}
}
function setMoveMode(mode){
  const arrows=mode==='arrows';
  $('controls').classList.toggle('dpad-active',arrows);
  moveModeButton.textContent=arrows?'Joystick':'Flechas';
  moveModeButton.setAttribute('aria-label',arrows?'Usar joystick':'Usar flechas');
  try{localStorage.setItem('grovebound_move_mode',arrows?'arrows':'joystick');}catch(_){}
  directionHeld.clear();runningDirections.clear();lastDirectionTap.clear();directionPad.querySelectorAll('button').forEach(b=>b.classList.remove('down'));
  if(arrows)clearJoy();else refreshDirectionInput();
}
moveModeButton.addEventListener('click',()=>setMoveMode($('controls').classList.contains('dpad-active')?'joystick':'arrows'));
directionPad.querySelectorAll('button[data-dir]').forEach(button=>{
  const key=button.dataset.dir;
  const release=()=>{directionHeld.delete(key);runningDirections.delete(key);button.classList.remove('down');refreshDirectionInput();};
  button.addEventListener('pointerdown',e=>{
    e.preventDefault();e.stopPropagation();
    try{button.setPointerCapture(e.pointerId);}catch(_){}
    const now=performance.now();
    const previous=lastDirectionTap.get(key)||0;
    if(previous && now-previous<=DOUBLE_TAP_MS) runningDirections.add(key);
    lastDirectionTap.set(key,now);
    directionHeld.add(key);button.classList.add('down');refreshDirectionInput();
  });
  button.addEventListener('pointerup',release);
  button.addEventListener('pointercancel',release);
  button.addEventListener('lostpointercapture',release);
});
try{setMoveMode(localStorage.getItem('grovebound_move_mode')==='arrows'?'arrows':'joystick');}catch(_){setMoveMode('joystick');}

function bindBtn(el, down, up) {
  const end = () => { if (el.classList.contains('down')) { el.classList.remove('down'); up && up(); } };
  el.addEventListener('pointerdown', e => {
    e.preventDefault(); e.stopPropagation();
    try { el.setPointerCapture(e.pointerId); } catch (_) {}
    el.classList.add('down'); down && down();
  });
  el.addEventListener('pointerup', end);
  el.addEventListener('pointercancel', end);
  el.addEventListener('lostpointercapture', end);
}
bindBtn($('bA'), () => { heldA = true; atkBuf = 0.2; aTap = true; lastPress = performance.now(); }, () => { heldA = false; });
bindBtn($('bD'), () => { dashBuf = 0.2; lastPress = performance.now(); });
bindBtn($('bH1'), () => useSkill(0));
bindBtn($('bH2'), () => useSkill(1));
bindBtn($('bH3'), () => useSkill(2));
bindBtn($('bInv'), () => openInventory());
bindBtn($('bQ'), () => {
  if (paused || P.dead) return;
  if (!quickId) { toast('Slot vacío: asigna un objeto desde el inventario'); return; }
  const r = useItem(quickId);
  if (r === 'full') toast('Vida completa'); else if (r === 'cd') toast(cdMsg(quickId)); else if (r === 'none') toast('No te quedan'); else if (r === 'rod') { if (nearInter && nearInter.id === 'fishSpot') startFishing(quickId); else toast('La caña se usa en el muelle'); } else if (r === 'norestrict') toast('No puedes usar el silbato aquí'); else if (r === 'mounted') toast('Ya estás montado');
});
bindBtn($('pauseBtn'), () => openPause());

let toastTimer = 0;
function toast(msg) {
  const t = $('toast'); t.textContent = msg; t.classList.add('on');
  clearTimeout(toastTimer); toastTimer = setTimeout(() => t.classList.remove('on'), 1100);
}

/* Teclado (para probar en ordenador) */
addEventListener('keydown', e => {
  const k = e.key.toLowerCase();
  if (inMenu) return;
  if (dlg) return;
  if ($('shop').classList.contains('on')) { if (k === 'escape') closeShop(); return; }
  if ($('mapView').classList.contains('on')) { if (k === 'escape') closeMap(); return; }
  if ($('chest').classList.contains('on')) { if (k === 'escape') closeChest(); return; }
  const invOpen = $('inv').classList.contains('on');
  if (k === 'i') { invOpen ? closeInv() : openInventory(); return; }
  if (k === 'escape' || k === 'p') { if (invOpen) closeInv(); else paused ? $('ovBtn').click() : openPause(); return; }
  if (e.repeat) return;
  keys.add(k);
  if (k === 'j') { heldA = true; atkBuf = 0.2; aTap = true; lastPress = performance.now(); }
  if (k === 'k' || k === ' ') { dashBuf = 0.2; lastPress = performance.now(); e.preventDefault(); }
  if (k === 'q') useSkill(0);
  if (k === 'e') useSkill(1);
  if (k === 'r' && upg.spell === 2) useSkill(2);
});
addEventListener('keyup', e => { const k = e.key.toLowerCase(); keys.delete(k); if (k === 'j') heldA = false; });
function getInput() {
  if (J.mag > 0) return J;
  let x = 0, y = 0;
  if (keys.has('a') || keys.has('arrowleft')) x--; if (keys.has('d') || keys.has('arrowright')) x++;
  if (keys.has('w') || keys.has('arrowup')) y--; if (keys.has('s') || keys.has('arrowdown')) y++;
  if (!x && !y) return J;
  const a = Math.atan2(y, x), run = keys.has('shift');
  return { x: Math.cos(a), y: Math.sin(a), mag: run ? 1 : 0.8, run };
}
addEventListener('contextmenu', e => e.preventDefault());
['gesturestart', 'gesturechange'].forEach(n => addEventListener(n, e => e.preventDefault()));

/* ---- Pausa / overlay ---- */
let ovAction = null;
function openOverlay(title, msg, btn, action) {
  paused = true; clearJoy(); heldA = false;
  $('ovTitle').textContent = title; $('ovMsg').textContent = msg; $('ovBtn').textContent = btn;
  ovAction = action || null; $('overlay').classList.add('on');
  $('ovExtra').style.display = 'none'; $('slotsView').style.display = 'none'; $('optView').style.display = 'none'; $('confView').style.display = 'none'; $('lconfView').style.display = 'none'; $('deathView').style.display = 'none'; $('dunView').style.display = 'none'; $('exitView').style.display = 'none'; $('descView').style.display = 'none'; $('ovTitle').classList.remove('big'); $('ovBtn').style.display = '';
}
$('ovBtn').addEventListener('click', () => {
  $('overlay').classList.remove('on'); paused = false; last = performance.now();
  if (ovAction) { const f = ovAction; ovAction = null; f(); }
});
document.addEventListener('visibilitychange', () => {
  if (document.hidden && !paused && !dead) openPause();
  if (AC) { if (document.hidden) AC.suspend(); else AC.resume(); }
});

/* =====================================================================
   Efectos: partículas, textos flotantes, combo
   ===================================================================== */
function spark(x, y, n, col, spd, ang0, spread) {
  for (let i = 0; i < n; i++) {
    const a = ang0 + (Math.random() - .5) * spread, s = spd * (.4 + Math.random() * .8);
    parts.push({ x, y, vx: Math.cos(a) * s, vy: Math.sin(a) * s, life: .3 + Math.random() * .25, max: .5, c: col, s: Math.random() < .4 ? 2 : 1, g: 0 });
  }
}
function dust(x, y, n, col) {
  for (let i = 0; i < n; i++) parts.push({ x: x + rand(-3, 3), y: y + rand(-1, 1), vx: rand(-14, 14), vy: rand(-16, -4), life: .35, max: .35, c: col || '#c9d6a0', s: 2, g: 0 });
}
function addText(x, y, str, color, sc, o) {
  o = o || {};
  texts.push({ x, y, vx: o.vx || 0, vy: o.vy === undefined ? -38 : o.vy, g: o.g || 0, life: o.life || .75, max: o.life || .75, str, color, sc });
}
function hitCombo(b) {
  combo.n++; combo.t = CFG.comboTime; combo.ent = b; combo.x = b.x; combo.y = b.y; combo.pop = .12;
  if (combo.n > combo.max) combo.max = combo.n;
}
function breakCombo() {
  if (combo.n >= 2) {
    const sc = combo.n >= 10 ? 3 : 2;
    addText(combo.x, combo.y - 40, 'x' + combo.n, '#8d9189', sc, { vx: rand(-30, 30), vy: -12, g: 170, life: .6 });
  }
  combo.n = 0; combo.ent = null;
}
function comboColor(n) { return n >= 20 ? '#ff3b30' : n >= 10 ? '#ff8a1f' : n >= 5 ? '#ffd23f' : '#ffffff'; }

/* =====================================================================
   Jugador
   ===================================================================== */
function tryDash(inp) {
  if (fishing) { cancelFishing(); dashBuf = 0; return false; }
  if (P.mount && !P.dead) { if (mountLock > 0 || lastPress < unpausedAt + 150) { dashBuf = 0; atkBuf = 0; heldA = false; return false; } dismount(); dashBuf = 0; return false; }
  if (P.dead || P.dashT > 0 || P.dashCd > 0 || P.lockT > 0 || P.freezeT > 0) return false;
  const dir = inp.mag > CFG.deadzone ? Math.atan2(inp.y, inp.x) : P.ang;
  P.dashDir = dir; P.ang = dir; P.dashT = CFG.dashT; P.dashCd = P.dashCdMax = CFG.dashCd * dashCdMul(); P.dashOff = false;
  P.atkT = -1; P.inv = Math.max(P.inv, CFG.dashT + .06);
  dust(P.x, P.y, 5, '#e8f4c4'); sfx('dash');
  dashBuf = 0; wearItem(3); stats.dashes++; return true; // la capa pierde 1 por cada Dash
}
function skillDash() {
  if (P.dead || P.dashT > 0) return false;
  const inp = getInput(), dir = inp.mag > CFG.deadzone ? Math.atan2(inp.y, inp.x) : P.ang;
  P.dashDir = dir; P.ang = dir; P.dashT = CFG.dashT; P.atkT = -1; P.inv = Math.max(P.inv, CFG.dashT + .06);
  P.dashOff = true; P.dashHit = new Set();
  dust(P.x, P.y, 6, '#9fe9ff'); sfx('dashOff'); return true;
}
function tryAttack(inp) {
  if (fishing) { fishingPress(); atkBuf = 0; heldA = false; return false; }
  if (P.mount && !P.dead) { if (mountLock > 0 || lastPress < unpausedAt + 150) { atkBuf = 0; dashBuf = 0; heldA = false; return false; } dismount(); atkBuf = 0; return false; }
  if (P.dead || P.dashT > 0 || P.atkT >= 0 || P.atkCd > 0 || P.lockT > 0) return false;
  const base = inp.mag > .2 ? Math.atan2(inp.y, inp.x) : P.ang;
  let best = null, bs = 1e9;
  for (const b of boars) {
    if (b.dying) continue;
    const d = Math.hypot(b.x - P.x, b.y - P.y); if (d > 70) continue;
    const a = Math.atan2(b.y - P.y, b.x - P.x), df = Math.abs(angDiff(base, a));
    if (df > (inp.mag > .2 ? 1.2 : 1.7) && d > 16) continue;
    const s = d + df * 28; if (s < bs) { bs = s; best = b; }
  }
  let dir = base;
  if (best) dir = base + angDiff(base, Math.atan2(best.y - P.y, best.x - P.x)) * 0.7; // auto-aim suave
  P.atkDir = dir; P.ang = dir; P.atkT = 0; P.atkCd = CFG.atkCd; P.atkSide *= -1;
  P.hitSet = new Set(); P.atkBack = (gt - P.dashEndAt) <= CFG.backWindow;
  P.kx += Math.cos(dir) * 70; P.ky += Math.sin(dir) * 70; // pequeño lunge
  sfx('swing');
  atkBuf = 0; return true;
}
function backstabValid(b) {
  if (b.dying) return false;
  if (b.state === 'wander' || b.state === 'confused' || b.state === 'recover' || b.state === 'stagger' || b.state === 'hover') return true; // distraído
  return Math.abs(angDiff(b.face, Math.atan2(P.y - b.y, P.x - b.x))) >= Math.PI * 2 / 3; // por la espalda (±60°)
}
function xpNeed(l) { let n = 50, d = 80; for (let i = 2; i <= l; i++) { n += d; d += 30 + 10 * (i - 1); } return n; }
function spFor(l) { return 1 + Math.floor((l - 1) / 5); }
function recalcMax() { P.max = CFG.playerHp + 10 * (P.lvl - 1) + VIT_HP[skLv('vit')] + equipHp() + (upg.heart === 2 ? 20 : 0); }
function levelUp(quiet) {
  P.lvl++; P.sp += spFor(P.lvl); recalcMax(); P.hp = Math.min(P.max, P.hp + 10);
  if (quiet) return;
  addText(P.x, P.y - 42, 'LV UP!', '#ffd23f', 2, { life: 1.4 });
  spark(P.x, P.y - 8, 18, '#ffd23f', 110, 0, TAU); sfx('levelup');
}
function gainXp(n) {
  P.xp += n; addText(P.x, P.y - 32, '+' + n + ' XP', '#6fd3ff', 1, { life: 1 });
  const before = P.lvl;
  // la XP se acumula (no vuelve a cero): xpNeed(n) es la XP total para pasar del nivel n al n+1; puedes subir varios niveles de golpe
  while (P.xp >= xpNeed(P.lvl)) levelUp(P.lvl > before);
  if (P.lvl > before + 1) addText(P.x, P.y - 52, '+' + (P.lvl - before) + ' LV', '#ffd23f', 1, { life: 1.4 });
  if (P.lvl === before) sfx('xp');
}
function checkDeath(b) {
  if (b.hp > 0 || b.dying) return;
  if (b.type === 'mummy' && !b.revived) { mummyCrumble(b); return; }
  b.hp = 0; b.dying = true; b.dyingT = .55; b.flash = .15; kills++;
  if (b.type === 'meteor' && !b.suicide) meteorBlast(b); // si lo matas, también explota
  if (!b.suicide) { const ty = b.type || 'boar'; stats.kills[ty] = (stats.kills[ty] || 0) + 1; if (curZone === 'dungeon' && (ty === 'spider' || ty === 'elite' || ty === 'boss')) stats.spiderDun++; }
  spark(b.x, b.y - 8, 14, '#d9c7a0', 90, 0, TAU); dust(b.x, b.y, 8, '#cdbf9a');
  shake = Math.max(shake, 2); sfxAt('boarDie', b.x, b.y);
  if (!b.noXp) {
  { let xpv = Math.floor(rand(ET[b.type || 'boar'].xp[0], ET[b.type || 'boar'].xp[1] + 1)); if (curZone === 'volcano' && vol.floor <= 4) xpv *= 2; if (potBuff.luck > 0) xpv = Math.round(xpv * 1.2); if (upg.wis === 2) xpv = Math.round(xpv * 1.1); gainXp(xpv); }
  { const gr = ET[b.type || 'boar'].gold, gd = Math.round(Math.floor(rand(gr[0], gr[1] + 1)) * (1 + GREED[skLv('greed')])); gold += gd; addText(b.x, b.y - 34, '+' + gd + ' GC', '#ffd23f', 1, { life: 1.2 }); sfx('coin'); }
    { const rh = ringHeal(); if (rh > 0 && !P.dead) { P.hp = Math.min(P.max, P.hp + rh); addText(P.x + 8, P.y - 16, '+' + rh, '#ff6b6b', 1, { life: .9 }); } }
  }
  if (b.type === 'vamp') dropFang(b);
  if (b.type === 'boss') onBossDead(b);
  if (b.type === 'titan') onTitanDead(b);
  if (b.type === 'wizard') onWizardDead(b);
  if (b.type === 'kraken') onKrakenDead(b);
  if (b.type === 'sphinx' || b.type === 'yeti') onKindBossDead(b);
  if (b.type === 'izombie') iceDrop(b);
  if (b.type === 'illus') illusPuff(b);
  if (sk.sed && !P.dead && !b.noXp && Math.random() < .2) { // Sed de Sangre: 20% de probabilidad
    const h = Math.max(1, Math.round(P.max * CFG.bloodPct));
    P.hp = Math.min(P.max, P.hp + h); addText(P.x, P.y - 22, '+' + h, '#ff6b6b', 2);
  }
}
function igniteBoar(b) { if (b.dying) return; b.burn = CFG.burnTicks; b.burnTick = 1; }
function hurtBoar(b, dmg, ang, kb, color) { // daño de habilidades (respeta la super armor)
  if (b.dying) return;
  if (boarAsleep(b)) { wakeBoar(b); return; }
  if (b.immune) { addText(b.x, b.y - 24, '0', '#cfd6e6', 2); return; }
  if (b.markT > 0) dmg = Math.round(dmg * (1 + b.markMult));
  if (b.type === 'obsgolem') dmg = Math.max(1, dmg - 5);
  b.hp -= dmg; b.flash = .12; b.alertT = 4;
  addText(b.x, b.y - 24, String(dmg), color || '#ffffff', 2);
  spark(b.x, b.y - 8, 6, color || '#ffffff', 100, ang, 1.8);
  sfxAt('hit', b.x, b.y);
  const armor = b.state === 'windup' || b.state === 'charge' || V12ARMOR[b.type] || b.type === 'golem' || b.type === 'boss' || b.type === 'obsgolem' || b.type === 'titan' || b.type === 'wizard' || b.type === 'kraken' || b.type === 'crystal';
  if (b.type === 'bat' && (b.state === 'dive' || b.state === 'windup')) { b.state = 'recover'; b.timer = 1.2; }
  if (!armor) interruptSwamp(b);
  if (!armor && kb) {
    b.kx = Math.cos(ang) * kb; b.ky = Math.sin(ang) * kb;
    if (b.state === 'wander') { b.state = 'recover'; b.timer = .25; }
  }
  checkDeath(b);
}
function hitBoar(b) {
  if (boarAsleep(b)) { wakeBoar(b); addText(b.x, b.y - 24, '0', '#cfd6e6', 2); sfxAt('block', b.x, b.y); return; } // dormido: invulnerable, pero el golpe lo despierta
  if (b.immune) { addText(b.x, b.y - 24, '0', '#cfd6e6', 2); sfxAt('block', b.x, b.y); return; } // envuelta en telarañas: inmune
  let dmg = CFG.dmg + atkBonus(), kind = 'normal';
  if (P.atkBack && backstabValid(b)) { dmg *= CFG.backMul; kind = 'back'; }
  else if (Math.random() < CFG.critChance) { dmg *= CFG.critMul; kind = 'crit'; }
  const a = Math.atan2(b.y - P.y, b.x - P.x);
  if (b.type === 'golem' && kind !== 'back') dmg = Math.max(1, Math.round(dmg / 2)); // armadura natural: mitad de daño físico
  if (b.type === 'obsgolem') dmg = Math.max(1, dmg - 5); // +5 DEF: reduce todo el daño físico
  if (b.markT > 0) dmg = Math.round(dmg * (1 + b.markMult)); // Marca del Cazador
  b.hp -= dmg; b.flash = .12; b.showBar = 1; b.alertT = 4;
  sfxAt(kind === 'back' ? 'backstab' : kind === 'crit' ? 'crit' : 'hit', b.x, b.y);
  // Super Armor: en Alert/Charge no hay retroceso ni se reinicia la embestida (el backstab la ignora)
  const armor = V12ARMOR[b.type] || b.type === 'golem' || b.type === 'boss' || b.type === 'obsgolem' || b.type === 'titan' || b.type === 'wizard' || b.type === 'kraken' || b.type === 'crystal' || ((b.state === 'windup' || b.state === 'charge') && kind !== 'back');
  if (!armor) {
    const kb = kind === 'crit' ? 200 : kind === 'back' ? 80 : 140;
    b.kx = Math.cos(a) * kb; b.ky = Math.sin(a) * kb;
    if (b.state === 'wander' || b.state === 'charge' || b.state === 'windup') { b.timer = b.state === 'charge' ? .6 : .25; b.state = 'recover'; }
    if (b.type === 'bat' && (b.state === 'dive' || b.state === 'recover' && b.timer < 1.2)) { b.state = 'recover'; b.timer = 1.2; b.kx *= 1.6; b.ky *= 1.6; } // su embestida se cancela
    if ((b.type === 'spider' || b.type === 'elite') && (b.state === 'biteWind' || b.state === 'shootWind' || b.state === 'leapwind')) { b.state = 'recover'; b.timer = .35; }
    interruptSwamp(b);
  }
  if (kind === 'back') { b.state = 'stagger'; b.timer = CFG.stagger; stats.backstabs++; }
  if (fireOn()) igniteBoar(b);
  // feedback
  if (kind === 'normal') { hitstop = Math.max(hitstop, .045); shake = Math.max(shake, 1); spark(b.x, b.y - 8, 5, '#ffffff', 90, a, 1.6); addText(b.x, b.y - 24, String(dmg), '#ffffff', 2); }
  else if (kind === 'crit') { hitstop = Math.max(hitstop, .09); shake = Math.max(shake, 2); spark(b.x, b.y - 8, 10, '#ffd23f', 130, a, 2.6); addText(b.x, b.y - 26, dmg + '!', '#ffd23f', 3, { life: .9 }); }
  else { hitstop = Math.max(hitstop, .17); shake = Math.max(shake, 6); spark(b.x, b.y - 8, 16, '#ffb347', 150, a, TAU); addText(b.x, b.y - 36, 'BACKSTAB', '#ff8a1f', 1, { life: .9 }); addText(b.x, b.y - 26, dmg + '!', '#ffb347', 3, { life: .9 }); }
  { const w = equip[0]; if (w) { const wd = ITEMS[w.id]; if (wd.bleedSword && Math.random() < wd.bleedSword) applyBleed(b); wearItem(0); } }
  hitCombo(b);
  checkDeath(b);
}
function hurtPlayer(dmg, fx, fy, kb, opt) {
  { const ad = equip[2] ? ITEMS[equip[2].id] : null; // Armadura Gótica: 20% de hacer sangrar a quien te ataca
    if (ad && ad.bleedArmor && Math.random() < ad.bleedArmor) { let best = null, bd = 44; for (const b of boars) if (!b.dying) { const d = Math.hypot(b.x - fx, b.y - fy); if (d < bd) { bd = d; best = b; } } if (best) applyBleed(best); } }
  dmg = opt && opt.ignoreDef ? Math.max(1, dmg) : Math.max(1, dmg - defBonus());
  const bl = blockChance();
  if (bl > 0 && Math.random() < bl) { dmg = Math.max(1, Math.round(dmg / 2)); addText(P.x, P.y - 32, 'BLOCK', '#cfd6e6', 1, { life: .8 }); sfx('block'); }
  P.hp = Math.max(0, P.hp - dmg); P.inv = .9; P.hurtT = .9;
  const a = Math.atan2(P.y - fy, P.x - fx), k = kb === undefined ? 380 : kb;
  P.kx = Math.cos(a) * k; P.ky = Math.sin(a) * k; P.atkT = -1; P.dashT = 0;
  shake = Math.max(shake, 3.5); hitstop = Math.max(hitstop, .07); redFlash = .25; sfx('hurt');
  spark(P.x, P.y - 8, 8, '#ff5a4d', 110, a, 2.2);
  addText(P.x, P.y - 22, '-' + dmg, '#ff5a4d', 2);
  if (thornT > 0) reflectThorns(dmg, fx, fy);
  wearItem(2); wearItem(1); // armadura y escudo pierden 1 de durabilidad por golpe recibido
  breakCombo();
  checkPlayerDeath();
}

function dropApple(t) {
  sfx('appleDrop');
  const e = { x: t.x + rand(-9, 9), y: t.y + rand(5, 11) };
  resolve(e, 4); // fuera de troncos y dentro de la zona caminable
  items.push({ id: 'apple', x: e.x, y: e.y, z: 34, vz: 0, landed: false, bounce: 0, t: 0 });
}
function hitTree(t, a) {
  if (t.struct) return;
  if (curZone === 'forest') wakeBoarsNear(t.x, t.y, 150); // el ruido despierta a los jabalíes cercanos
  t.wob = .5; t.wdir = Math.cos(a) >= 0 ? 1 : -1;
  if (wobbling.indexOf(t) < 0) wobbling.push(t);
  hitstop = Math.max(hitstop, .03); sfx('tree');
  spark(t.x, t.y - 30, 5, '#5aa95a', 45, a, TAU);
  if (t.v === 1) { t.v = 3; dropApple(t); spark(t.x, t.y - 24, 4, '#e24a3b', 40, Math.PI / 2, 1.5); }
}
function hitTrees() {
  const gx = Math.floor(P.x / GS), gy = Math.floor(P.y / GS);
  for (let j = gy - 1; j <= gy + 1; j++) for (let i = gx - 1; i <= gx + 1; i++) {
    if (i < 0 || j < 0 || i >= GW || j >= GH) continue;
    const arr = grid[j * GW + i];
    for (let k = 0; k < arr.length; k++) {
      const t = arr[k]; if (P.hitSet.has(t) || t.struct) continue;
      const dx = t.x - P.x, dy = t.y - 2 - P.y, d = Math.hypot(dx, dy); if (d > 30) continue;
      const a = Math.atan2(dy, dx);
      if (d < 16 || Math.abs(angDiff(P.atkDir, a)) <= 1.1) { P.hitSet.add(t); hitTree(t, a); }
    }
  }
}
function updateItems(dt) {
  for (const it of items) {
    it.t += dt;
    if (!it.landed) {
      it.vz -= 260 * dt; it.z += it.vz * dt;
      if (it.z <= 0) { it.z = 0; if (it.bounce < 1) { it.vz = -it.vz * .4; it.bounce++; } else { it.vz = 0; it.landed = true; } }
    } else if (!P.dead && Math.hypot(P.x - it.x, P.y - it.y) < 14 && addItem(it.id, 1)) {
      it.got = true; addText(it.x, it.y - 12, '+1', it.id === 'fang' ? '#f2eee0' : '#ff5a4d', 2); sfx('pickup');
    }
  }
  items = items.filter(it => !it.got);
  for (const t of wobbling) t.wob = Math.max(0, t.wob - dt);
  wobbling = wobbling.filter(t => t.wob > 0);
}
function drawItem(it) {
  const x = Math.round(it.x), y = Math.round(it.y - it.z);
  if (it.id === 'fang') { rect(x - 3, y - 8, 6, 2, '#f2eee0'); rect(x - 2, y - 6, 4, 3, '#f2eee0'); rect(x - 1, y - 3, 2, 3, '#d8d3bd'); if (it.landed && (Math.floor(gt * 3) & 1)) rect(x + 3, y - 9, 1, 1, '#ffffff'); return; }
  rect(x - 4, y - 6, 8, 7, '#3a0e0a'); rect(x - 3, y - 5, 6, 5, '#e24a3b'); rect(x - 2, y - 5, 1, 2, '#ff9a8f');
  rect(x, y - 8, 1, 2, '#5a3a22'); rect(x + 1, y - 8, 2, 1, '#3fae4a');
  if (it.landed && (Math.floor(gt * 3) & 1)) rect(x + 3, y - 8, 1, 1, '#ffffff');
}
function updatePlayer(dt, inp) {
  let dashing = P.dashT > 0;
  if (dashing) {
    P.dashT -= dt;
    moveEnt(P, Math.cos(P.dashDir) * CFG.dashSpeed * dt, Math.sin(P.dashDir) * CFG.dashSpeed * dt, P.r);
    if (P.dashOff) for (const b of boars) {
      if (b.dying || P.dashHit.has(b)) continue;
      if (Math.hypot(b.x - P.x, b.y - P.y) < b.r + P.r + 7) {
        P.dashHit.add(b); hurtBoar(b, DASH_DMG[Math.max(1, skLv('dsh'))], P.dashDir, 150, '#4fd8ff'); hitCombo(b);
        hitstop = Math.max(hitstop, .05); shake = Math.max(shake, 1.5);
      }
    }
    if (P.dashOff && curZone === 'forest' && !cine && !P.dashHit.has('toad') && toadReach(P.x, P.y).d < 7) { P.dashHit.add('toad'); pokeToad(); }
    P.ghostT -= dt; if (P.ghostT <= 0) { P.ghostT = .025; ghosts.push({ x: P.x, y: P.y, ang: P.dashDir, life: .2 }); }
    if (P.dashT <= 0) { P.dashT = 0; P.dashEndAt = gt; }
    P.speed = CFG.dashSpeed;
  } else if (!P.dead) {
    let target = 0, a = P.ang;
    if (inp.mag > CFG.deadzone) {
      a = Math.atan2(inp.y, inp.x);
      const m = inp.mag;
      target = CFG.walk * (m >= CFG.runThreshold ? 1 : m / CFG.runThreshold) * (inp.run ? CFG.runMul : 1) * (1 + FEET[skLv('feet')]) * (P.mount ? 1.6 : 1) * (inWater() ? SWIM : 1);
      if (P.atkT < 0) P.ang = a;
    }
    P.running = inp.mag > CFG.deadzone && inp.run;
    if (P.atkT >= 0) target *= .35;
    if (P.slowT > 0 || (curMap.mud && inMud(P.x, P.y))) target *= .5; // telarañas o lodo: mitad de velocidad
    if (P.freezeT > 0) target *= .1; if (inSandPit(P.x, P.y)) target *= .5;
    if (P.lockT > 0) target = 0;
    const tx = Math.cos(a) * target, ty = Math.sin(a) * target, f = 1 - Math.exp(-16 * dt);
    if (P.slipT > 0) { const sf = Math.exp(-.5 * dt); P.vx *= sf; P.vy *= sf; } else { P.vx += (tx - P.vx) * f; P.vy += (ty - P.vy) * f; }
    moveEnt(P, P.vx * dt, P.vy * dt, P.r);
    P.speed = Math.hypot(P.vx, P.vy);
    if (curMap.mud && P.speed > 8 && Math.random() < dt * 9 && inMud(P.x, P.y)) parts.push({ x: P.x + rand(-3, 3), y: P.y - rand(0, 2), vx: rand(-8, 8), vy: -rand(8, 20), life: .35, max: .35, c: '#5a432a', s: 2, g: 60 });
    if (P.speed > 8) P.anim += dt * (P.running ? 13 : 9);
    if (P.running && P.speed > 40) { P.dustT -= dt; if (P.dustT <= 0) { P.dustT = .08; dust(P.x - Math.cos(a) * 4, P.y, 1); } }
  }
  if (P.kx || P.ky) {
    moveEnt(P, P.kx * dt, P.ky * dt, P.r);
    const f = Math.exp(-7 * dt); P.kx *= f; P.ky *= f;
    if (Math.abs(P.kx) + Math.abs(P.ky) < 2) P.kx = P.ky = 0;
  }
  // slash
  if (P.atkT >= 0) {
    P.atkT += dt;
    if (P.atkT >= .05 && P.atkT <= .16) {
      hitTrees(); hitRunes(); hitThorns();
      if (curZone === 'forest' && !cine && !P.hitSet.has('toad')) { const tr = toadReach(P.x, P.y); if (tr.d < 26 && (tr.d < 10 || Math.abs(angDiff(P.atkDir, tr.a)) <= 1.3)) { P.hitSet.add('toad'); pokeToad(); } }
      for (const b of boars) {
        if (b.dying || P.hitSet.has(b)) continue;
        const d = Math.hypot(b.x - P.x, b.y - P.y); if (d > 40) continue;
        const a = Math.atan2(b.y - P.y, b.x - P.x);
        if (d < 14 || Math.abs(angDiff(P.atkDir, a)) <= 1.2) { P.hitSet.add(b); hitBoar(b); }
      }
    }
    if (P.atkT >= CFG.slashT) P.atkT = -1;
  }
}

/* =====================================================================
   Jabalíes
   ===================================================================== */
function newBoar(x, y, type) {
  type = type || 'boar'; const E = ET[type];
  return { type, x, y, r: E.r, hp: E.hp, max: E.hp, fly: type === 'bat' || type === 'spectre' || type === 'darkspectre', face: Math.random() * TAU, state: type === 'bat' ? 'hover' : (type === 'spider' || type === 'elite' || type === 'boss') ? 'chase' : 'wander', timer: rand(.3, 1.5), walking: false, wAng: 0, wait: rand(1.5, 3), orbit: Math.random() * TAU, dAng: 0, dT: 0, atkCd: rand(.8, 1.8), shotCd: rand(1.5, 3.5), leapCd: rand(2, 4), sumT: 6, ph: 1, z: 0, lungeCd: rand(2, 4), atkCount: 0, c1: false, c2: false, minions: null, immune: false,
    kx: 0, ky: 0, flash: 0, ghost: 1, cAng: 0, cDist: 0, dying: false, dyingT: 0, showBar: 0, alertT: 0, anim: Math.random() * 6, t: 0, dustT: 0 };
}
function canSee(b) {
  if (P.dead || gt < graceUntil) return false;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), alert = b.alertT > 0;
  if (d > (alert ? 230 : CFG.sight)) return false;
  if (!alert && Math.abs(angDiff(b.face, Math.atan2(dy, dx))) > CFG.fov * Math.PI / 360) return false;
  return !blocked(b.x, b.y - 4, P.x, P.y - 4);
}
function enterWindup(b) { b.state = 'windup'; b.timer = CFG.windup; b.alertT = 4; b.face = Math.atan2(P.y - b.y, P.x - b.x); sfxAt('alert', b.x, b.y); }
function afterIdle(b) {
  b.state = 'wander'; b.timer = .3; b.walking = false;
  if (canSee(b)) enterWindup(b);
}
function pickWander(b) {
  let a = Math.random() * TAU;
  if (b.x < 160 || b.x > WW - 160 || b.y < 190 || b.y > WH - 160) a = Math.atan2(WH / 2 - b.y, WW / 2 - b.x) + rand(-1, 1);
  return a;
}
function updateBoar(b, dt) {
  b.t += dt; b.flash = Math.max(0, b.flash - dt); b.alertT = Math.max(0, b.alertT - dt); b.markT = Math.max(0, (b.markT || 0) - dt);
  b.ghost += (b.hp / b.max - b.ghost) * (1 - Math.exp(-4 * dt)); if (b.ghost < b.hp / b.max) b.ghost = b.hp / b.max;
  if (b.dying) { b.dyingT -= dt; return; }
  if (boarAsleep(b)) { if (!P.dead && Math.hypot(P.x - b.x, P.y - b.y) < 46) wakeBoar(b); else { b.state = 'sleep'; b.kx = b.ky = 0; return; } } else if (b.state === 'sleep') { b.state = 'recover'; b.timer = .6; } // de noche duermen; al amanecer despiertan
  if (b.burn > 0 && !b.immune) {
    b.burnTick -= dt;
    if (Math.random() < dt * 22) parts.push({ x: b.x + rand(-4, 4), y: b.y - 8, vx: rand(-8, 8), vy: rand(-34, -16), life: .35, max: .35, c: Math.random() < .5 ? '#ff7a1a' : '#ffd23f', s: 2, g: 0 });
    if (b.burnTick <= 0) {
      b.burnTick += 1; b.burn--; let bd = BURN_DMG[Math.max(1, skLv('fil'))]; if (ICE_WEAK[b.type]) bd = Math.round(bd * 1.5);
      if (FIRE_TYPES[b.type]) { b.hp = Math.min(b.max, b.hp + bd); addText(b.x, b.y - 24, '+' + bd, '#7bff9a', 2); } // inmunes al fuego: se curan
      else { b.hp -= bd; b.flash = .06; addText(b.x, b.y - 24, String(bd), '#ff8a1f', 2); }
      sfxAt('burn', b.x, b.y);
      checkDeath(b); if (b.dying) return;
    }
  }
  if (b.bleedN > 0) { // Sangrado: 3 de daño por segundo
    b.bleedTick -= dt;
    if (Math.random() < dt * 14) parts.push({ x: b.x + rand(-4, 4), y: b.y - 8, vx: rand(-6, 6), vy: rand(10, 30), life: .4, max: .4, c: '#b3121d', s: 2, g: 80 });
    if (b.bleedTick <= 0) { b.bleedTick += 1; b.bleedN--; b.hp -= 3; b.flash = .06; addText(b.x, b.y - 24, '3', '#d0202e', 2); checkDeath(b); if (b.dying) return; }
  }
  if (b.kx || b.ky) {
    moveEnt(b, b.kx * dt, b.ky * dt, b.r);
    const f = Math.exp(-9 * dt); b.kx *= f; b.ky *= f; if (Math.abs(b.kx) + Math.abs(b.ky) < 2) b.kx = b.ky = 0;
  }
  if (b.type === 'bat') { updateBat(b, dt); return; }
  if (b.type === 'golem') { updateGolem(b, dt); return; }
  if (b.type === 'frog') { updateFrog(b, dt); return; }
  if (b.type === 'snake') { updateSnake(b, dt); return; }
  if (b.type === 'bandit') { updateBandit(b, dt); return; }
  if (b.type === 'rat') { updateRat(b, dt); return; }
  if (b.type === 'wolf') { updateWolf(b, dt); return; }
  if (V12UP[b.type]) { V12UP[b.type](b, dt); return; }
  if (b.type === 'meteor') { updateMeteor(b, dt); return; }
  if (b.type === 'fireel') { updateFireEl(b, dt); return; }
  if (b.type === 'obsgolem') { updateObsGolem(b, dt); return; }
  if (b.type === 'titan') { updateTitan(b, dt); return; }
  if (b.type === 'crystal') return;
  if (b.type === 'vamp') { updateVamp(b, dt); return; }
  if (b.type === 'wizard') { updateWizard(b, dt); return; }
  if (b.type === 'crab') { updateCrab(b, dt); return; }
  if (b.type === 'puffer') { updatePuffer(b, dt); return; }
  if (b.type === 'squid') { updateSquid(b, dt); return; }
  if (b.type === 'shark') { updateShark(b, dt); return; }
  if (b.type === 'kraken') { updateKraken(b, dt); return; }
  if (b.type === 'spectre' || b.type === 'darkspectre') { updateSpectre(b, dt); return; }
  if (b.type === 'spider' || b.type === 'elite') { updateSpider(b, dt); return; }
  if (b.type === 'boss') { updateBoss(b, dt); return; }
  switch (b.state) {
    case 'wander':
      b.timer -= dt;
      if (b.timer <= 0) {
        if (b.walking) { b.walking = false; b.timer = rand(.8, 2.2); }
        else { b.walking = true; b.timer = rand(1.5, 3.5); b.wAng = pickWander(b); }
      }
      if (b.walking) {
        b.face = b.wAng; b.anim += dt * 7;
        if (moveEnt(b, Math.cos(b.wAng) * CFG.boarWalk * dt, Math.sin(b.wAng) * CFG.boarWalk * dt, b.r)) b.wAng += (Math.PI * rand(.5, 1.3)) * (Math.random() < .5 ? 1 : -1);
      }
      if (canSee(b)) enterWindup(b);
      break;
    case 'windup':
      b.timer -= dt; b.face = Math.atan2(P.y - b.y, P.x - b.x);
      if (b.timer <= 0) { b.cAng = b.face; b.state = 'charge'; b.cDist = 0; sfxAt('charge', b.x, b.y); }
      break;
    case 'charge': {
      const step = CFG.boarCharge * dt; b.face = b.cAng; b.anim += dt * 16;
      const hitWall = moveEnt(b, Math.cos(b.cAng) * step, Math.sin(b.cAng) * step, b.r);
      b.cDist += step; b.dustT -= dt; if (b.dustT <= 0) { b.dustT = .05; dust(b.x - Math.cos(b.cAng) * 10, b.y, 1, '#b9a67a'); }
      if (!P.dead && P.inv <= 0 && Math.hypot(P.x - b.x, P.y - b.y) < b.r + P.r + 3) {
        hurtPlayer(CFG.boarDmg, b.x, b.y); b.state = 'recover'; b.timer = CFG.recover; break;
      }
      if (hitWall) {
        b.state = 'confused'; b.timer = CFG.confused; shake = Math.max(shake, 2);
        spark(b.x + Math.cos(b.cAng) * 10, b.y - 8, 8, '#d9c7a0', 80, b.cAng + Math.PI, 2.4);
      } else if (b.cDist >= CFG.chargeMax) { b.state = 'recover'; b.timer = CFG.recover; }
      break;
    }
    case 'confused': case 'recover': case 'stagger':
      b.timer -= dt; if (b.timer <= 0) afterIdle(b);
      break;
  }
}

/* =====================================================================
   Zonas (cabaña · bosque · cueva), transiciones y enemigos nuevos
   ===================================================================== */
const ET = { boar: { hp: 60, r: 8, xp: [10, 20], gold: [5, 10], dmg: 15 }, bat: { hp: 25, r: 6, xp: [5, 15], gold: [3, 6], dmg: 10 }, golem: { hp: 120, r: 11, xp: [40, 60], gold: [20, 30], dmg: 30 },
  spider: { hp: 40, r: 7, xp: [5, 15], gold: [4, 8], dmg: 12 }, elite: { hp: 80, r: 8, xp: [30, 50], gold: [15, 25], dmg: 20 }, boss: { hp: 500, r: 16, xp: [500, 500], gold: [150, 200], dmg: 20 },
  frog: { hp: 40, r: 6, xp: [15, 20], gold: [4, 8], dmg: 0 }, snake: { hp: 40, r: 5, xp: [20, 25], gold: [5, 10], dmg: 15 }, bandit: { hp: 60, r: 7, xp: [40, 50], gold: [15, 25], dmg: 12 },
  rat: { hp: 30, r: 5, xp: [10, 15], gold: [2, 5], dmg: 12 },
  meteor: { hp: 5, r: 5, xp: [6, 10], gold: [2, 5], dmg: 25 }, fireel: { hp: 60, r: 7, xp: [50, 60], gold: [20, 30], dmg: 20 }, obsgolem: { hp: 220, r: 11, xp: [100, 150], gold: [40, 60], dmg: 50 }, titan: { hp: 1200, r: 16, xp: [2000, 2500], gold: [750, 1000], dmg: 29 }, crystal: { hp: 5, r: 7, xp: [0, 0], gold: [0, 0], dmg: 0 }, wolf: { hp: 35, r: 6, xp: [15, 25], gold: [10, 15], dmg: 14 }, vamp: { hp: 150, r: 8, xp: [100, 150], gold: [50, 100], dmg: 20 },
  wizard: { hp: 1200, r: 9, xp: [500, 500], gold: [300, 300], dmg: 50 }, spectre: { hp: 30, r: 6, xp: [25, 30], gold: [15, 20], dmg: 40 }, darkspectre: { hp: 60, r: 6, xp: [50, 60], gold: [30, 40], dmg: 80 },
  crab: { hp: 5, r: 3, xp: [0, 0], gold: [0, 0], dmg: 0 }, puffer: { hp: 30, r: 6, xp: [10, 15], gold: [10, 15], dmg: 20 }, squid: { hp: 50, r: 6, xp: [20, 30], gold: [20, 30], dmg: 30 }, shark: { hp: 100, r: 9, xp: [35, 40], gold: [30, 35], dmg: 40 }, kraken: { hp: 1000, r: 16, xp: [600, 600], gold: [350, 350], dmg: 40 } };
const ZN = { cabin: 'Cabaña', forest: 'Bosque', cave: 'Cueva', village: 'Aldea', house: 'Casa', dungeon: 'Mazmorra', swamp: 'Pantano', ruins: 'Ruinas Vampíricas', volcano: 'Volcán', library: 'Biblioteca Oscura', beach: 'La Playa' };

function buildCabin() {
  const m = newMap(240, 240, [22, 218, 72, 222]); MAPS.cabin = m; useMap(m);
  addObs(36, 100, { spr: SPR.bed, ox: 14, oy: 36, r: 10, struct: true, sw: 26 });
  addObs(36, 82, { r: 10, struct: true, noDraw: true });
  addObs(196, 92, { spr: SPR.chest, ox: 10, oy: 16, r: 8, struct: true, sw: 18 });
  m.inter.push({ id: 'bed', x: 36, y: 114, r: 26, fn: () => sleep() });
  m.inter.push({ id: 'chest', x: 196, y: 104, r: 24, fn: () => openChest() });
  m.inter.push({ id: 'door', x: 120, y: 224, r: 22, fn: () => leaveCabin() });
}
buildCabin();

function drawStairs(x, y) {
  rect(x - 14, y - 14, 28, 24, '#1d2029');
  rect(x - 12, y - 14, 24, 4, '#0b0d12');
  for (let i = 0; i < 4; i++) rect(x - 12, y + 6 - i * 5, 24, 4, ['#565c68', '#6a7180', '#7f8798', '#9aa3b5'][i]);
  rect(x - 14, y - 12, 2, 20, '#3a3f49'); rect(x + 12, y - 12, 2, 20, '#3a3f49');
  rect(x - 6, y - 16, 12, 2, '#bff3ff');
}
let caveSeed = 0;
function buildCave(seed) {
  caveSeed = seed; const r = mulberry32(seed);
  const m = newMap(640, 640, [20, 620, 46, 622], caveTiles); MAPS.cave = m; useMap(m);
  const rk = () => { const k = r(); return k < .5 ? 0 : k < .82 ? 1 : 2; };
  const putRock = (x, y, k) => addObs(x, y, { spr: SPR.rock[k], ox: ROCK_OX[k], oy: ROCK_OY[k], r: ROCK_R[k], struct: true, sw: ROCK_R[k] * 2 + 4 });
  for (let x = 10; x < 640; x += 22) { putRock(x + r() * 6, 36 + r() * 8, 1); putRock(x + r() * 6, 636 - r() * 6, 1); }
  for (let y = 60; y < 626; y += 22) { putRock(8 + r() * 6, y, 1); putRock(632 - r() * 6, y, 1); }
  addObs(320, 76, { spr: SPR.dDoor, ox: 20, oy: 42, r: 12, struct: true, sw: 36 });
  addObs(306, 76, { r: 10, struct: true, noDraw: true }); addObs(334, 76, { r: 10, struct: true, noDraw: true });
  const S = { x: 320, y: 592 };
  for (let n = 0, tries = 0; n < 58 && tries < 3000; tries++) { // pocas rocas, separadas y lejos de la escalera
    const x = 56 + r() * 528, y = 84 + r() * 500;
    if (Math.hypot(x - S.x, y - S.y) < 90 || Math.hypot(x - 320, y - 94) < 70 || treeNear(x, y, 42)) continue;
    putRock(x, y, rk()); n++;
  }
  for (let i = 0; i < 300; i++) m.decor.push({ x: (r() * 640) | 0, y: (r() * 640) | 0, t: [4, 7, 8, 8, 7][(r() * 5) | 0] });
  m.floor.push({ x: S.x, y: S.y, draw: drawStairs });
  m.inter.push({ id: 'stairs', x: S.x, y: S.y - 2, r: 34, fn: () => exitCave() });
  m.inter.push({ id: 'dunDoor', x: 320, y: 94, r: 28, fn: () => askDungeon() });
  return m;
}

/* =====================================================================
   El sapo gigante del Pasaje (bosque, arriba a la derecha) y su cinemática
   ===================================================================== */
function toadSet(open) { // coloca al sapo (y su colisión): bloqueando la puerta o apartado en la sala
  const m = MAPS.forest, cell = t => m.grid[clamp(Math.floor(t.y / GS), 0, m.GH - 1) * m.GW + clamp(Math.floor(t.x / GS), 0, m.GW - 1)];
  const del = t => { const a = cell(t), i = a.indexOf(t); if (i >= 0) a.splice(i, 1); };
  const add = t => { const a = cell(t); if (a.indexOf(t) < 0) a.push(t); };
  TOAD.open = open; TOAD.pos = open ? 1 : 0; TOAD.eyes = 0; TOAD.flash = 0;
  if (open) { del(TOAD.blk); add(TOAD.asd); } else { del(TOAD.asd); add(TOAD.blk); }
  syncToadVis();
}
function syncToadVis() {
  const p = clamp(TOAD.pos, 0, 1), e = p < .5 ? 2 * p * p : 1 - 2 * (1 - p) * (1 - p);
  TOAD.vis.x = TOAD.x0 + (TOAD.ax - TOAD.x0) * e; TOAD.vis.y = TOAD.y0 + (TOAD.ay - TOAD.y0) * e;
  TOAD.hop = p > 0 && p < 1 ? Math.abs(Math.sin(p * Math.PI * 3)) * 9 : 0;
}
function toadReach(x, y) { // distancia al borde del sapo y ángulo hacia él
  const c = TOAD.open ? TOAD.asd : TOAD.blk, cx = c.x, cy = c.y - 2;
  return { d: Math.hypot(cx - x, cy - y) - c.r, a: Math.atan2(cy - y, cx - x) };
}
function pokeToad() { // el jugador golpea al sapo (espada, dash o habilidad): arranca la cinemática
  if (cine || curZone !== 'forest' || P.dead || fx.phase) return;
  let lines, move = false;
  if (TOAD.open) lines = ['¿Necesitas algo?'];
  else if (bossDefeated) { lines = ['Hueles a araña, puedes pasar.']; move = true; }
  else lines = ['Sólo dejo pasar a mi amiga araña'];
  cine = { ph: 'wake', t: 0, lines, move, bars: 0, sh: false, hops: 0 };
  P.vx = P.vy = P.kx = P.ky = 0; P.atkT = -1; P.dashT = 0; P.speed = 0; atkBuf = 0; dashBuf = 0; heldA = false; aTap = false; clearJoy();
  TOAD.flash = .15; sfx('hit'); spark(TOAD.vis.x, TOAD.vis.y - 18, 8, '#bcd68a', 90, 0, TAU);
}
function updateCine(dt) {
  const c = cine; c.t += dt; TOAD.flash = Math.max(0, TOAD.flash - dt);
  if (c.ph === 'wake') {
    c.bars = Math.min(1, c.t / .35); TOAD.eyes = clamp((c.t - .3) / .5, 0, 1);
    if (!c.sh && c.t >= .4) { c.sh = true; shake = Math.max(shake, 3); sfx('toad'); }
    if (c.t >= 1.15) { c.ph = 'talk'; c.t = 0; openDialog('Sapo gigante', c.lines, () => { c.ph = 'after'; c.t = 0; }); }
  } else if (c.ph === 'after') {
    if (c.move) {
      TOAD.pos = clamp(c.t / 1.3, 0, 1); syncToadVis();
      while (c.hops < 3 && c.t >= .15 + c.hops * .43) { c.hops++; sfx('slam', .45); shake = Math.max(shake, 1.5); dust(TOAD.vis.x, TOAD.vis.y, 6, '#a89c78'); }
      if (c.t >= 1.35) { toadSet(true); TOAD.eyes = 1; c.move = false; c.ph = 'sleep'; c.t = 0; }
    } else { c.ph = 'sleep'; c.t = 0; }
  } else if (c.ph === 'sleep') {
    TOAD.eyes = clamp(1 - c.t / .5, 0, 1);
    if (c.t > .5) c.bars = Math.max(0, 1 - (c.t - .5) / .3);
    if (c.t >= .8) { cine = null; TOAD.eyes = 0; graceUntil = Math.max(graceUntil, gt + .4); }
  }
}
function drawToad() {
  const v = TOAD.vis, ox = Math.round(v.x), oy = Math.round(v.y) - Math.round(TOAD.hop), e = TOAD.eyes;
  const br = e < .2 ? Math.round(Math.sin(gt * 1.7) * .5 + .5) : 0; // respira mientras duerme
  const G = '#4c7a35', GL = '#6a9a48', GD = '#335524', BE = '#b4bf86', WT = '#2f4a22', WH = '#86ad62';
  if (TOAD.flash > 0) TINT = '#ffffff';
  rect(ox - 26, oy - 12, 52, 12, GD);
  rect(ox - 28, oy - 16, 56, 8, G);
  rect(ox - 26, oy - 22 - br, 52, 8, G);
  rect(ox - 22, oy - 28 - br, 44, 8, G);
  rect(ox - 16, oy - 32 - br, 32, 6, G);
  rect(ox - 12, oy - 33 - br, 24, 2, GL); rect(ox - 24, oy - 24 - br, 6, 2, GL);
  rect(ox - 28, oy - 10, 4, 6, GD); rect(ox + 24, oy - 10, 4, 6, GD);
  rect(ox - 14, oy - 10, 28, 8, BE); rect(ox - 14, oy - 4, 28, 2, '#98a46c');
  rect(ox - 20, oy - 15, 40, 1, '#1f3317');
  if (cine && cine.ph === 'talk') { rect(ox - 12, oy - 15, 24, 3, '#4a1a1a'); rect(ox - 6, oy - 14, 12, 2, '#d0585a'); }
  [[-18, -20], [-8, -27], [10, -26], [18, -19], [2, -21], [-22, -13], [22, -12]].forEach(w => { rect(ox + w[0], oy + w[1] - br, 3, 2, WT); rect(ox + w[0], oy + w[1] - br, 1, 1, WH); });
  rect(ox - 26, oy - 4, 10, 4, G); rect(ox - 29, oy - 2, 5, 2, GD); rect(ox + 16, oy - 4, 10, 4, G); rect(ox + 24, oy - 2, 5, 2, GD);
  for (const sx of [-14, 6]) { // ojos saltones
    rect(ox + sx - 1, oy - 38 - br, 10, 8, G); rect(ox + sx, oy - 39 - br, 8, 1, GL);
    if (e < .15) rect(ox + sx + 1, oy - 33 - br, 6, 1, '#1a2a12');
    else {
      const h = Math.max(1, Math.round(5 * e));
      rect(ox + sx + 1, oy - 36 - br, 6, h, '#ffe14d');
      if (e > .5) { rect(ox + sx + 3, oy - 36 - br, 2, h, '#111111'); rect(ox + sx + 1, oy - 36 - br, 1, 1, '#ffffff'); }
      rect(ox + sx + 1, oy - 37 - br, 6, 1, GD);
    }
  }
  TINT = null;
  if (e < .1 && !cine) for (let i = 0; i < 3; i++) { // Zzz
    const ph = (gt * .45 + i / 3) % 1, zx = Math.round(ox + 20 + ph * 14 + i * 3), zy = Math.round(oy - 44 - ph * 22), s = 3 + i;
    ctx.globalAlpha = Math.min(1, (1 - ph) * 1.6) * .9;
    rect(zx, zy, s, 1, '#e8f4ff'); for (let k = 1; k < s - 1; k++) rect(zx + s - 1 - k, zy + k, 1, 1, '#e8f4ff'); rect(zx, zy + s - 1, s, 1, '#e8f4ff');
  }
  ctx.globalAlpha = 1;
}
function drawToadLane() { // senda de tierra de la apertura y la niebla de la salida al pantano
  const cx = Math.round(cam.x), cy = Math.round(cam.y);
  if (cx > 220 || cy > 200) return;
  const pal = ['#6a5a3c', '#62523a', '#705f40'], hs = (x, y) => pal[(((x * 73856093) ^ (y * 19349663)) >>> 0) % 3];
  for (let y = 96; y < 144; y += 8) for (let x = 16; x < 168 - (y > 128 || y < 104 ? 24 : 0); x += 8) rect(x, y, 8, 8, hs(x, y));
  ctx.globalAlpha = .5 + .12 * Math.sin(gt * 2); rect(8, 90, 24, 58, '#1b2a1c');
  ctx.globalAlpha = .26; rect(14, 98, 16, 42, '#a9c4a0'); ctx.globalAlpha = 1;
}

/* =====================================================================
   Las Ruinas Vampíricas · recursos gráficos (la entrada está en el Pantano)
   ===================================================================== */
const RU = { x: 240, y: 1300 }; // entrada a las ruinas dentro del pantano
function makeRuinTile(seed) {
  const r = mulberry32(seed);
  return mk(32, 32, g => {
    px(g, 0, 0, 32, 32, '#3b3947');
    for (let i = 0; i < 2; i++) for (let j = 0; j < 2; j++) px(g, i * 16 + 1, j * 16 + 1, 14, 14, ['#403e4d', '#373543', '#3c3a49'][(r() * 3) | 0]);
    px(g, 0, 15, 32, 2, '#26242f'); px(g, 15, 0, 2, 32, '#26242f');
    for (const [a, b] of [[1, 1], [17, 1], [1, 17], [17, 17]]) px(g, a, b, 14, 1, '#4a4859');
    for (let i = 0; i < 2; i++) { let x = (r() * 28) | 0, y = (r() * 26) | 0; for (let k = 0; k < 6; k++) { px(g, x, y, 1, 1, '#1f1d28'); if (r() < .5) x++; y++; if (x > 31 || y > 31) break; } }
    for (let i = 0; i < 3; i++) { const x = (r() * 26) | 0, y = 1 + ((r() * 26) | 0), w = 3 + ((r() * 5) | 0); px(g, x, y, w, 2, '#45603a'); px(g, x + 1, y - 1, w - 2, 1, '#5a7a48'); px(g, x, y + 2, w - 1, 1, '#34502e'); }
  });
}
const ruinTiles = [makeRuinTile(81), makeRuinTile(82), makeRuinTile(83)];
function makeRuinCol(kind) { // columnas rotas: 0 alta, 1 media, 2 muñón
  const H = [46, 34, 18][kind];
  return mk(24, 56, g => {
    px(g, 4, 50, 16, 4, '#2c2a37'); px(g, 5, 48, 14, 2, '#4a4859'); px(g, 5, 54, 14, 1, '#1d1b25');
    for (let y = 48 - H; y < 48; y++) { px(g, 7, y, 10, 1, '#5b5970'); px(g, 7, y, 2, 1, '#74728c'); px(g, 15, y, 2, 1, '#43415a'); if ((y & 7) === 0) px(g, 7, y, 10, 1, '#3e3c4f'); }
    px(g, 11, 48 - H, 1, H, '#4b495f');
    const top = 48 - H; for (let x = 7; x < 17; x++) { const jag = (x * 5 + kind * 3) % 4; px(g, x, top - jag, 1, jag + 1, '#5b5970'); }
    px(g, 7, top - 1, 3, 1, '#74728c');
    px(g, 7, 40, 4, 3, '#46613a'); px(g, 8, 38, 2, 2, '#5a7a48'); px(g, 14, 30 - kind * 3, 3, 5, '#46613a');
    px(g, 2, 51, 4, 2, '#4a4859'); px(g, 18, 52, 4, 2, '#3e3c4f'); px(g, 4, 50, 2, 1, '#6a6880');
  });
}
const ruinCols = [makeRuinCol(0), makeRuinCol(1), makeRuinCol(2)];
function makeRuinWall(kind) { // 0 muro, 1 ventana gótica, 2 muro bajo (borde inferior)
  const H = kind === 2 ? 14 : 38;
  return mk(24, H, g => {
    px(g, 0, 0, 24, H, '#3a384a');
    for (let y = 4; y < H; y += 6) { px(g, 0, y, 24, 1, '#2a2836'); const off = ((y / 6) | 0) & 1 ? 6 : 0; for (let x = off; x < 24; x += 12) px(g, x, y, 1, 6, '#2a2836'); }
    px(g, 0, 0, 24, 3, '#55536a'); px(g, 0, 3, 24, 1, '#2a2836');
    if (kind !== 2) { px(g, 0, H - 4, 24, 4, '#2c2a37'); px(g, 2, 30, 8, 4, '#46613a'); px(g, 3, 28, 4, 2, '#5a7a48'); px(g, 14, 33, 7, 3, '#46613a'); }
    else px(g, 3, 8, 8, 3, '#46613a');
    if (kind === 1) {
      px(g, 8, 10, 8, 18, '#1d1a28'); px(g, 9, 8, 6, 3, '#1d1a28'); px(g, 10, 6, 4, 3, '#1d1a28'); px(g, 11, 5, 2, 2, '#1d1a28');
      px(g, 9, 11, 6, 16, '#6b3fa0'); px(g, 10, 8, 4, 4, '#6b3fa0'); px(g, 11, 6, 2, 3, '#6b3fa0');
      px(g, 11, 6, 1, 22, '#241d33'); px(g, 9, 17, 6, 1, '#241d33'); px(g, 9, 22, 6, 1, '#241d33');
      px(g, 10, 12, 1, 4, '#a572e0'); px(g, 13, 19, 1, 3, '#c43a5a');
    }
  });
}
const ruinWalls = [makeRuinWall(0), makeRuinWall(1), makeRuinWall(2)];
SPR.sarco = mk(38, 26, g => {
  px(g, 0, 8, 38, 16, '#2c2a37'); px(g, 1, 5, 36, 16, '#4a4859'); px(g, 1, 5, 36, 2, '#6a6880'); px(g, 3, 8, 32, 12, '#3e3c4f');
  px(g, 17, 7, 4, 14, '#2c2a37'); px(g, 12, 10, 14, 3, '#2c2a37'); px(g, 5, 20, 10, 2, '#46613a'); px(g, 26, 6, 8, 3, '#46613a'); px(g, 0, 22, 38, 3, '#1d1b25');
});
SPR.ruinDoor = mk(64, 44, g => { // puerta de salida (arco gótico con escaleras que suben)
  px(g, 4, 6, 56, 38, '#3a384a'); px(g, 4, 6, 56, 3, '#55536a');
  px(g, 14, 12, 36, 32, '#0d0a14'); px(g, 18, 8, 28, 6, '#0d0a14'); px(g, 24, 5, 16, 5, '#0d0a14'); px(g, 28, 3, 8, 3, '#0d0a14');
  for (let i = 0; i < 4; i++) { px(g, 14 + i * 2, 32 + i * 3, 36 - i * 4, 3, ['#4a4859', '#403e4d', '#373543', '#2c2a37'][i]); }
  px(g, 14, 12, 2, 32, '#6a6880'); px(g, 48, 12, 2, 32, '#2a2836'); px(g, 6, 30, 7, 5, '#46613a'); px(g, 51, 26, 7, 6, '#46613a'); px(g, 31, 0, 2, 5, '#6b3fa0');
});
SPR.ruinGate = mk(76, 72, g => { // entrada a las ruinas (en el Pantano): arco antiguo cubierto de musgo
  const pil = (x, h) => { px(g, x, 66 - h, 12, h, '#4a4859'); px(g, x, 66 - h, 3, h, '#6a6880'); px(g, x + 9, 66 - h, 3, h, '#34324a'); px(g, x - 1, 64, 14, 4, '#2c2a37'); for (let k = 0; k < 12; k++) { const j = (k * 5) % 4; px(g, x + k, 66 - h - j, 1, 1 + j, '#5b5970'); } };
  pil(6, 50); pil(58, 42);
  px(g, 8, 12, 44, 8, '#4a4859'); px(g, 8, 12, 44, 2, '#6a6880'); px(g, 8, 18, 44, 2, '#34324a'); px(g, 52, 15, 6, 5, '#4a4859');
  px(g, 20, 24, 36, 42, '#0d0a14'); for (let i = 0; i < 4; i++) px(g, 21 + i * 2, 54 + i * 3, 34 - i * 4, 3, ['#4a4859', '#403e4d', '#373543', '#2c2a37'][i]);
  px(g, 24, 28, 28, 3, '#241a33'); px(g, 30, 34, 16, 2, '#6b3fa0'); px(g, 34, 40, 8, 2, '#8a4fc7');
  px(g, 6, 36, 6, 8, '#46613a'); px(g, 8, 30, 3, 6, '#5a7a48'); px(g, 12, 18, 14, 3, '#46613a'); px(g, 64, 40, 5, 14, '#46613a'); px(g, 66, 34, 3, 6, '#5a7a48');
  px(g, 14, 20, 1, 12, '#46613a'); px(g, 40, 20, 1, 8, '#46613a');
});
function drawCandelabra(t) {
  const x = Math.round(t.x), y = Math.round(t.y), fl = Math.floor(gt * 9 + t.x) & 3;
  rect(x - 3, y - 2, 6, 2, '#2c2a37'); rect(x - 1, y - 14, 2, 12, '#6a5a3a'); rect(x - 4, y - 14, 8, 1, '#6a5a3a');
  rect(x - 4, y - 17, 1, 3, '#e8dcc0'); rect(x + 3, y - 17, 1, 3, '#e8dcc0'); rect(x - 1, y - 19, 1, 5, '#e8dcc0');
  for (const f of [[-4, -20], [3, -20], [-1, -22]]) { rect(x + f[0], y + f[1] - (fl & 1), 1, 2 + (fl > 1 ? 1 : 0), '#ffb347'); rect(x + f[0], y + f[1] + 1 - (fl & 1), 1, 1, '#fff0a0'); }
  ctx.globalAlpha = .12 + .03 * (fl & 1); circ(ctx, x, y - 16, 26, '#ff8a3a'); ctx.globalAlpha = .1; circ(ctx, x, y - 16, 16, '#ffd58a'); ctx.globalAlpha = 1;
}
function drawBanner(t) {
  const x = Math.round(t.x), y = Math.round(t.y), sw = Math.round(Math.sin(gt * 1.3 + t.x) * 1);
  rect(x - 7, y - 24, 14, 2, '#6a5a3a'); rect(x - 6, y - 22, 12, 18, '#6e1426'); rect(x - 6, y - 22, 2, 18, '#8a1e32');
  rect(x - 5, y - 4, 4, 3 + sw, '#6e1426'); rect(x + 1, y - 4, 4, 3 - sw, '#6e1426'); rect(x - 6, y - 22, 12, 1, '#b08a3a');
  rect(x - 1, y - 18, 2, 8, '#b08a3a'); rect(x - 4, y - 15, 8, 2, '#b08a3a'); rect(x - 1, y - 10, 2, 1, '#6e1426');
}
/* =====================================================================
   El Pantano: mapa, lodo, niebla y enemigos (rana, serpiente de agua, bandido)
   ===================================================================== */
function makeSwampTile(seed) {
  const r = mulberry32(seed);
  return mk(32, 32, g => {
    px(g, 0, 0, 32, 32, '#3a3526');
    const pal = ['#342f22', '#403a2a', '#38331f', '#2f3a26'];
    for (let i = 0; i < 14; i++) px(g, (r() * 30) | 0, (r() * 30) | 0, 2 + ((r() * 5) | 0), 2 + ((r() * 3) | 0), pal[(r() * 4) | 0]);
    for (let i = 0; i < 4; i++) { const x = (r() * 28) | 0, y = (r() * 28) | 0; px(g, x, y + 1, 1, 2, '#4d5a33'); px(g, x + 2, y, 1, 3, '#59673a'); px(g, x + 4, y + 1, 1, 2, '#4d5a33'); }
    for (let i = 0; i < 2; i++) px(g, (r() * 28) | 0, (r() * 28) | 0, 3, 2, '#25221a');
  });
}
const swampTiles = [makeSwampTile(61), makeSwampTile(62), makeSwampTile(63)];
function makeSwampTree(v) { // árboles retorcidos, sin hojas brillantes: marrones, grises y musgo
  return mk(40, 48, g => {
    const TR = ['#4a3a2c', '#554535', '#5e5648', '#6a6558'][v], TD = '#2b2218', TL = ['#6b5a47', '#74624e', '#7f786a', '#8a8576'][v];
    const MS = '#667a3a', LF = '#56603a', LD = '#3f4a2c', ph = [0, 1.6, 3.1, 4.6][v], leaf = [1, 1, .45, 0][v];
    px(g, 13, 45, 5, 2, TD); px(g, 23, 45, 6, 2, TD); px(g, 11, 46, 3, 1, TD); px(g, 28, 46, 3, 1, TD); px(g, 17, 46, 8, 1, TD);
    let cx = 20;
    for (let y = 45; y >= 15; y--) {
      cx = 20 + Math.round(3.2 * Math.sin((45 - y) / 5.5 + ph));
      const w = y > 38 ? 7 : y > 28 ? 6 : 5;
      px(g, cx - (w >> 1), y, w, 1, TR); px(g, cx - (w >> 1), y, 1, 1, TL); px(g, cx + (w >> 1), y, 1, 1, TD);
    }
    const br = (x, y, dir, len, up) => { for (let k = 0; k < len; k++) { const bx = x + dir * k, by = y - Math.round(k * up + Math.sin(k * .9 + ph) * 1.2); px(g, bx, by, 2, 1, TR); px(g, bx, by + 1, 1, 1, TD); } return [x + dir * len, y - Math.round(len * up)]; };
    const t1 = br(cx, 24, -1, 11, .55), t2 = br(cx, 19, 1, 10, .6); br(cx, 30, 1, 8, .35); const t4 = br(cx, 16, -1, 7, .9);
    const clump = (x, y, s) => { if (leaf <= 0) return; circ(g, x, y, s, LD); circ(g, x - 1, y - 1, Math.max(1, s - 1), LF); if (s > 3) px(g, x - 2, y - 2, 2, 1, MS); };
    if (leaf > .7) { clump(t1[0], t1[1], 5); clump(t2[0], t2[1], 6); clump(cx, 12, 5); clump(t4[0], t4[1], 4); }
    else if (leaf > 0) { clump(t2[0], t2[1], 4); clump(t1[0], t1[1], 3); }
    px(g, t1[0], t1[1] + 1, 1, 5, MS); px(g, t1[0] + 2, t1[1] + 1, 1, 3, '#55673a'); px(g, t2[0], t2[1] + 1, 1, 6, MS); px(g, t2[0] - 2, t2[1] + 1, 1, 3, '#55673a');
    px(g, cx - 3, 36, 2, 5, MS); px(g, cx - 3, 34, 3, 2, '#55673a');
  });
}
const swampTreeSprites = [makeSwampTree(0), makeSwampTree(1), makeSwampTree(2), makeSwampTree(3)];
SPR.swBush = mk(18, 14, g => { circ(g, 9, 9, 6, '#2c3a24'); circ(g, 8, 8, 5, '#3b4a2c'); circ(g, 6, 6, 2, '#55663a'); px(g, 11, 4, 1, 4, '#6b5a47'); px(g, 5, 3, 1, 3, '#6b5a47'); px(g, 12, 9, 2, 1, '#55663a'); });
function makeMud(R, seed) { // charco de lodo: varias manchas unidas
  const rr = mulberry32(seed), S = Math.ceil(R * 2.8) + 8, h = S >> 1, bl = [[0, 0, R]];
  for (let i = 0; i < 3; i++) { const a = rr() * TAU, d = R * (.4 + rr() * .2); bl.push([Math.round(Math.cos(a) * d), Math.round(Math.sin(a) * d * .85), Math.max(5, Math.round(R * (.45 + rr() * .3)))]); }
  const spr = mk(S, S, g => {
    for (const b of bl) circ(g, h + b[0], h + b[1], b[2], '#2c2014');
    for (const b of bl) circ(g, h + b[0], h + b[1], Math.max(2, b[2] - 2), '#473321');
    for (const b of bl) circ(g, h + b[0], h + b[1], Math.max(1, b[2] - 5), '#56402a');
    for (let i = 0; i < 4; i++) px(g, h + Math.round((rr() - .5) * R * 1.2), h + Math.round((rr() - .5) * R), 3, 1, '#7a5e3c');
  });
  return { spr, h, bl };
}
function inMud(x, y) {
  const m = curMap; if (!m.mud) return false;
  const a = m.mudGrid[clamp(Math.floor(y / GS), 0, m.GH - 1) * m.GW + clamp(Math.floor(x / GS), 0, m.GW - 1)];
  for (let i = 0; i < a.length; i++) { const bs = a[i].b; for (let k = 0; k < bs.length; k++) if (Math.hypot(x - bs[k][0], y - bs[k][1]) < bs[k][2]) return true; }
  return false;
}
const SW = { arrive: { x: 1500, y: 104 }, exit: { x: 1566, y: 104 } }; // entrada y salida del pantano: arriba a la derecha
const SWAMP_CAP = { frog: 8, snake: 8, bandit: 4 }; // topes de enemigos vivos CERCA del jugador (radio SWAMP_NEAR)
const SWAMP_NEAR = 520, SWAMP_MAX = 40; // radio de lo "cercano" y máximo de enemigos vivos en todo el mapa
function aliveNear(t) { return boars.filter(b => b.type === t && !b.dying && Math.hypot(b.x - P.x, b.y - P.y) < SWAMP_NEAR).length; }
function buildSwamp() {
  const m = newMap(1600, 1600, [18, 1582, 46, 1588], swampTiles); m.tspr = swampTreeSprites; m.mud = []; m.mudGrid = Array.from({ length: m.GW * m.GH }, () => []);
  MAPS.swamp = m; useMap(m);
  const r = mulberry32(77031), wv = () => { const k = r(); return k < .4 ? 0 : k < .72 ? 2 : 3; }; // nunca 1 (sin manzanas)
  const nearExit = (x, y, d) => (x > 1360 && y > 50 && y < 160) || Math.hypot(x - SW.arrive.x, y - SW.arrive.y) < d || Math.hypot(x - RU.x, y - RU.y) < Math.max(d, 100);
  for (let x = 8; x < WW; x += 18) { addTree(x + r() * 6, 30 + r() * 10, wv()); addTree(x + r() * 6, WH - 4 - r() * 5, wv()); }
  for (let y = 56; y < WH - 10; y += 20) { addTree(6 + r() * 6, y, wv()); if (y < 70 || y > 130) addTree(WW - 6 - r() * 6, y, wv()); }
  for (let n = 0, tries = 0; n < 72 && tries < 4000; tries++) { // menos árboles que en el bosque
    const x = 60 + r() * (WW - 130), y = 90 + r() * (WH - 160);
    if (nearExit(x, y, 110) || treeNear(x, y, 36)) continue;
    addTree(x, y, wv()); n++;
  }
  for (let c = 0; c < 4; c++) {
    const cx = 200 + r() * (WW - 400), cy = 250 + r() * (WH - 500);
    if (nearExit(cx, cy, 160)) continue;
    for (let n = 0, tries = 0; n < 6 && tries < 60; tries++) { const a = r() * TAU, d = r() * 45, x = cx + Math.cos(a) * d, y = cy + Math.sin(a) * d; if (treeNear(x, y, 22)) continue; addTree(x, y, wv()); n++; }
  }
  for (let n = 0, tries = 0; n < 60 && tries < 3000; tries++) { // arbustos pequeños con colisión
    const x = 50 + r() * (WW - 100), y = 80 + r() * (WH - 140);
    if (nearExit(x, y, 90) || treeNear(x, y, 18)) continue;
    addObs(x, y, { spr: SPR.swBush, ox: 9, oy: 11, r: 6, struct: true, sw: 16 }); n++;
  }
  for (let n = 0, tries = 0; n < 90 && tries < 2000; tries++) { // charcos de lodo
    const R = 11 + ((r() * 20) | 0), x = 40 + r() * (WW - 80), y = 70 + r() * (WH - 120);
    if (nearExit(x, y, 150)) continue;
    const mm = makeMud(R, 3000 + n), p = { x, y, spr: mm.spr, h: mm.h, b: mm.bl.map(b => [x + b[0], y + b[1], b[2] - 1]), bx: Math.round((r() - .5) * R), by: Math.round((r() - .5) * R * .6) };
    m.mud.push(p); n++;
    const gx0 = clamp(Math.floor((x - mm.h) / GS), 0, m.GW - 1), gx1 = clamp(Math.floor((x + mm.h) / GS), 0, m.GW - 1), gy0 = clamp(Math.floor((y - mm.h) / GS), 0, m.GH - 1), gy1 = clamp(Math.floor((y + mm.h) / GS), 0, m.GH - 1);
    for (let j = gy0; j <= gy1; j++) for (let i = gx0; i <= gx1; i++) m.mudGrid[j * m.GW + i].push(p);
  }
  const DT = [5, 6, 8, 9, 10, 11, 9, 10];
  for (let i = 0; i < 560; i++) m.decor.push({ x: (r() * WW) | 0, y: (r() * WH) | 0, t: DT[(r() * DT.length) | 0] });
  addObs(RU.x, RU.y, { spr: SPR.ruinGate, ox: 38, oy: 66, r: .5, struct: true, sw: 50 }); // entrada a las ruinas antiguas
  for (const dx of [-26, 26]) addObs(RU.x + dx, RU.y - 2, { r: 8, struct: true, noDraw: true });
  m.inter.push({ id: 'ruinsDoor', x: RU.x, y: RU.y + 8, r: 26, fn: () => enterRuins() });
  { const R = RUNES.swamp; // runa en el centro: se despeja el claro
    for (const t of m.trees) if (Math.hypot(t.x - R.x, t.y - R.y) < 52) t.gone = true;
    for (const arr of m.grid) for (let i = arr.length - 1; i >= 0; i--) if (arr[i].gone) arr.splice(i, 1);
    m.mud = m.mud.filter(p => Math.hypot(p.x - R.x, p.y - R.y) > p.h + 44);
    for (const arr of m.mudGrid) for (let i = arr.length - 1; i >= 0; i--) if (Math.hypot(arr[i].x - R.x, arr[i].y - R.y) <= arr[i].h + 44) arr.splice(i, 1);
    addObs(R.x, R.y, { draw: t => drawRune(t, 'swamp'), r: 9, struct: true, sw: 20 });
    m.inter.push({ id: 'runeS', x: R.x, y: R.y + 16, r: 28, cond: () => R.on, fn: () => openRuneMenu('swamp') }); }
  m.floor.push({ x: 0, y: 0, draw: drawSwampFloor });
  m.touch.push({ id: 'swampExit', x: SW.exit.x, y: SW.exit.y, r: 20, armed: true, fn: () => leaveSwamp() });
  return m;
}
function drawSwampFloor() {
  const m = curMap, cx = Math.round(cam.x), cy = Math.round(cam.y);
  if (cx + V > 1380 && cy < 160) { // el camino que vuelve al bosque
    const pal = ['#5e4c33', '#564530', '#65533a'];
    for (let y = 84; y < 124; y += 8) for (let x = Math.max(1384, Math.floor(cx / 8) * 8); x < 1600 && x < cx + V + 8; x += 8) rect(x, y, 8, 8, pal[(((x * 73856093) ^ (y * 19349663)) >>> 0) % 3]);
  }
  for (const p of m.mud) {
    if (p.x + p.h < cx || p.x - p.h > cx + V || p.y + p.h < cy || p.y - p.h > cy + V) continue;
    ctx.drawImage(p.spr, Math.round(p.x - p.h), Math.round(p.y - p.h));
    if (((gt * .8 + p.x * .013) % 4) < .3) { rect(Math.round(p.x + p.bx), Math.round(p.y + p.by), 2, 1, '#8a6a42'); rect(Math.round(p.x + p.bx) + 1, Math.round(p.y + p.by) - 1, 1, 1, '#a88556'); }
  }
}
const fogSpr = mk(96, 96, g => { const gr = g.createRadialGradient(48, 48, 0, 48, 48, 48); gr.addColorStop(0, 'rgba(190,210,190,.26)'); gr.addColorStop(1, 'rgba(190,210,190,0)'); g.fillStyle = gr; g.fillRect(0, 0, 96, 96); });
function drawSwampAtmos() { // niebla tenue que deriva + oscuridad con un ligero brillo alrededor del jugador (como en la cueva)
  const ccx = Math.round(cam.x), ccy = Math.round(cam.y);
  ctx.fillStyle = 'rgba(70,95,70,.09)'; ctx.fillRect(0, 0, V, V);
  for (let k = 0; k < 12; k++) {
    const x = (((k * 83.7 + gt * (4 + (k % 3) * 2) - ccx * .6) % 300) + 300) % 300 - 50, y = (((k * 57.3 + Math.sin(gt * .3 + k) * 10 - ccy * .6) % 300) + 300) % 300 - 50;
    ctx.drawImage(fogSpr, Math.round(x), Math.round(y), 130, 130);
  }
  const px0 = P.x - ccx, py0 = P.y - 8 - ccy;
  const g = ctx.createRadialGradient(px0, py0, 40, px0, py0, 145);
  g.addColorStop(0, 'rgba(6,12,8,0)'); g.addColorStop(1, 'rgba(6,12,8,.6)');
  ctx.fillStyle = g; ctx.fillRect(0, 0, V, V);
  const g2 = ctx.createRadialGradient(px0, py0, 0, px0, py0, 52);
  g2.addColorStop(0, 'rgba(215,255,205,.10)'); g2.addColorStop(1, 'rgba(215,255,205,0)');
  ctx.fillStyle = g2; ctx.fillRect(0, 0, V, V);
}
buildSwamp();
function enterSwamp() { sfx('stairs'); fadeTo(() => enterZone('swamp', SW.arrive.x, SW.arrive.y, { spawn: true })); }
function leaveSwamp() { sfx('stairs'); fadeTo(() => enterZone('forest', 90, 118)); }
function turnFace(b, target, rate, dt) { b.face += clamp(angDiff(b.face, target), -rate * dt, rate * dt); } // giran con velocidad limitada: se puede rodear para un backstab
function swampSpot(minD, ring) { // punto libre fuera de la cámara: en un anillo alrededor del jugador (ring) o en cualquier parte del mapa
  for (let i = 0; i < 300; i++) {
    let x, y;
    if (ring) { const a = Math.random() * TAU, d = rand(200, 330); x = P.x + Math.cos(a) * d; y = P.y + Math.sin(a) * d; if (x < MINX + 30 || x > MAXX - 30 || y < MINY + 30 || y > MAXY - 30) continue; }
    else { x = rand(MINX + 40, MAXX - 40); y = rand(MINY + 40, MAXY - 40); if (Math.hypot(x - P.x, y - P.y) < minD) continue; }
    if (treeNear(x, y, 24)) continue;
    if (x > cam.x - 40 && x < cam.x + V + 40 && y > cam.y - 40 && y < cam.y + V + 40) continue; // nunca dentro de la cámara
    if (boars.some(b => !b.dying && Math.hypot(b.x - x, b.y - y) < (ring ? 50 : 110))) continue;
    return { x, y };
  }
  return null;
}
function spawnSwamp(type, minD, ring) { const q = swampSpot(minD || 220, ring); if (!q) return false; boars.push(newBoar(q.x, q.y, type)); return true; }
function spawnPack(minD, ring) { // las serpientes atacan en manadas de 2 o 3
  const n = Math.min(Math.random() < .5 ? 2 : 3, Math.max(2, SWAMP_CAP.snake - aliveNear('snake'))), q = swampSpot(minD || 220, ring);
  if (!q) return false;
  for (let k = 0; k < n; k++) { const sx = q.x + rand(-16, 16), sy = q.y + rand(-16, 16); if (!treeNear(sx, sy, 10)) boars.push(newBoar(sx, sy, 'snake')); }
  return true;
}
function recycleSwamp() { // si hay demasiados enemigos en el mapa, se quitan los más lejanos que no estén peleando
  const act = ['chase', 'dash', 'dashWind', 'strike', 'atkWind', 'leap', 'crouch', 'biteWind'];
  let live = boars.filter(b => !b.dying);
  while (live.length > SWAMP_MAX) {
    const far = live.filter(b => !act.includes(b.state)).sort((a, b) => Math.hypot(b.x - P.x, b.y - P.y) - Math.hypot(a.x - P.x, a.y - P.y))[0];
    if (!far) break;
    boars = boars.filter(b => b !== far); live = live.filter(b => b !== far);
  }
}
function interruptSwamp(b) {
  if (b.type === 'frog' && b.state === 'crouch') { b.state = 'recover'; b.timer = .35; }
  else if (b.type === 'snake' && b.state === 'biteWind') { b.state = 'recover'; b.timer = .35; }
  else if ((b.type === 'rat' || b.type === 'wolf' || b.type === 'swolf') && b.state === 'crouch') { b.state = 'recover'; b.timer = .35; }
  else if (b.type === 'bandit' && (b.state === 'dashWind' || b.state === 'atkWind' || b.state === 'strike')) { b.state = 'recover'; b.timer = .4; }
}
function applyPoison(dmg, dur) { // veneno: dmg por segundo durante dur s (3 por defecto; no se acumula, se renueva)
  if (P.dead || potBuff.antidote > 0) return; dur = dur || 3;
  if ((P.poisonT || 0) > 0) P.poisonDmg = Math.max(P.poisonDmg || 0, dmg); else { P.poisonDmg = dmg; P.poisonTick = 0; }
  P.poisonT = Math.max(P.poisonT || 0, dur); P.poisonN = Math.max(P.poisonN || 0, dur); toast('¡Envenenado!');
}

/* ---- Rana venenosa: salta rápido hacia ti y deja un charco de veneno al caer (el lodo no la frena) ---- */
function updateFrog(b, dt) {
  b.leapCd -= dt;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil;
  switch (b.state) {
    case 'wander':
      b.timer -= dt;
      if (b.timer <= 0) { b.walking = !b.walking; b.timer = rand(.8, 2); b.wAng = Math.random() * TAU; }
      if (b.walking) { b.face = b.wAng; if (moveEnt(b, Math.cos(b.wAng) * 16 * dt, Math.sin(b.wAng) * 16 * dt, b.r)) b.wAng += Math.PI * rand(.5, 1.2); }
      if (!calm && d < 132 && !blocked(b.x, b.y - 4, P.x, P.y - 4)) { b.state = 'chase'; b.leapCd = rand(.2, .6); }
      break;
    case 'chase':
      turnFace(b, toP, 4, dt);
      if (calm || d > 192) { b.state = 'wander'; break; }
      if (b.leapCd <= 0) { b.state = 'crouch'; b.timer = .28; sfxAt('frog', b.x, b.y); }
      break;
    case 'crouch':
      b.timer -= dt; turnFace(b, toP, 4, dt);
      if (b.timer <= 0) { const dd = Math.min(d, 92); b.face = toP; b.state = 'leap'; b.lt = 0; b.sx = b.x; b.sy = b.y; b.tx = b.x + Math.cos(toP) * dd; b.ty = b.y + Math.sin(toP) * dd; }
      break;
    case 'leap': {
      b.lt += dt; const k = clamp(b.lt / .32, 0, 1);
      b.x = clamp(b.sx + (b.tx - b.sx) * k, MINX, MAXX); b.y = clamp(b.sy + (b.ty - b.sy) * k, MINY, MAXY); b.z = Math.sin(k * Math.PI) * 14;
      if (k >= 1) {
        b.z = 0; resolve(b, b.r);
        puddles.push({ x: b.x, y: b.y, t: 0, life: 4.5, s: .6 });
        dust(b.x, b.y, 5, '#8be35a'); sfxAt('splat', b.x, b.y);
        b.state = 'recover'; b.timer = 1; b.leapCd = rand(.3, .6); // descansa tras caer: vulnerable a un backstab
      }
      break;
    }
    case 'recover': case 'stagger':
      b.timer -= dt; b.z = 0; if (b.timer <= 0) b.state = (d < 192 && !calm) ? 'chase' : 'wander';
      break;
  }
}
/* ---- Serpiente de agua: manadas, mordida 15 + veneno (el lodo no la frena) ---- */
function updateSnake(b, dt) {
  b.anim += dt * 9; b.atkCd -= dt;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil;
  switch (b.state) {
    case 'wander':
      b.timer -= dt;
      if (b.timer <= 0) { b.walking = !b.walking; b.timer = rand(1, 2.5); b.wAng = Math.random() * TAU; }
      if (b.walking) { b.face = b.wAng; if (moveEnt(b, Math.cos(b.wAng) * 16 * dt, Math.sin(b.wAng) * 16 * dt, b.r)) b.wAng += Math.PI * rand(.5, 1.2); }
      if (!calm && d < 124 && !blocked(b.x, b.y - 4, P.x, P.y - 4)) b.state = 'chase';
      break;
    case 'chase':
      turnFace(b, toP, 3.5, dt);
      if (calm || d > 184) { b.state = 'wander'; break; }
      if (d < 22 && b.atkCd <= 0) { b.state = 'biteWind'; b.timer = .3; sfxAt('hiss', b.x, b.y); break; }
      if (d > 14) moveEnt(b, Math.cos(toP) * 50 * dt, Math.sin(toP) * 50 * dt, b.r);
      break;
    case 'biteWind':
      b.timer -= dt; turnFace(b, toP, 3.5, dt);
      if (b.timer <= 0) {
        moveEnt(b, Math.cos(toP) * 8, Math.sin(toP) * 8, b.r);
        if (!P.dead && P.inv <= 0 && Math.hypot(P.x - b.x, P.y - b.y) < 24) { hurtPlayer(15, b.x, b.y, 180); sfxAt('bite', b.x, b.y); applyPoison(5); }
        b.atkCd = 1.3; b.state = 'recover'; b.timer = .9; // tras morder se repliega: vulnerable a un backstab
      }
      break;
    case 'recover': case 'stagger':
      b.timer -= dt; if (b.timer <= 0) b.state = (d < 184 && !calm) ? 'chase' : 'wander';
      break;
  }
}
/* ---- Bandido: dash con enfriamiento de 1.5 s; dash + ataque rápido = backstab de 32 (el lodo lo ralentiza) ---- */
function updateBandit(b, dt) {
  if (!b.init) { b.init = true; b.lungeCd = rand(.4, 1); }
  const mm = inMud(b.x, b.y) ? .5 : 1;
  b.anim += dt * 8 * mm; b.atkCd -= dt; b.lungeCd -= dt;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil;
  switch (b.state) {
    case 'wander':
      b.timer -= dt;
      if (b.timer <= 0) { b.walking = !b.walking; b.timer = rand(1.5, 3); b.wAng = Math.random() * TAU; }
      if (b.walking) { b.face = b.wAng; if (moveEnt(b, Math.cos(b.wAng) * 14 * mm * dt, Math.sin(b.wAng) * 14 * mm * dt, b.r)) b.wAng += Math.PI * rand(.5, 1.2); }
      if (!calm && d < 136 && !blocked(b.x, b.y - 4, P.x, P.y - 4)) b.state = 'chase';
      break;
    case 'chase':
      turnFace(b, toP, 4.5, dt);
      if (calm || d > 200) { b.state = 'wander'; break; }
      if (b.lungeCd <= 0 && d > 36 && d < 76) { b.state = 'dashWind'; b.timer = .3; b.dAng = toP; sfxAt('alert', b.x, b.y); break; }
      if (d < 22 && b.atkCd <= 0) { b.state = 'atkWind'; b.timer = .35; break; }
      if (d > 20) moveEnt(b, Math.cos(toP) * 52 * mm * dt, Math.sin(toP) * 52 * mm * dt, b.r);
      break;
    case 'dashWind':
      b.timer -= dt; turnFace(b, toP, 6, dt); b.dAng = toP;
      if (b.timer <= 0) { b.state = 'dash'; b.dT = CFG.dashT; b.lungeCd = 1.5; sfxAt('dash', b.x, b.y); dust(b.x, b.y, 4, '#cfcfb0'); }
      break;
    case 'dash':
      b.dT -= dt; b.face = b.dAng;
      moveEnt(b, Math.cos(b.dAng) * CFG.dashSpeed * dt, Math.sin(b.dAng) * CFG.dashSpeed * dt, b.r);
      if (Math.random() < .6) parts.push({ x: b.x, y: b.y - 6, vx: 0, vy: 0, life: .2, max: .2, c: '#cfd6c0', s: 2, g: 0 });
      if (b.dT <= 0 || Math.hypot(P.x - b.x, P.y - b.y) < 14) { b.state = 'strike'; b.timer = .12; }
      break;
    case 'strike':
      b.timer -= dt; turnFace(b, toP, 6, dt);
      if (b.timer <= 0) {
        if (!P.dead && P.inv <= 0 && d < 30) { hurtPlayer(32, b.x, b.y, 260); addText(P.x, P.y - 36, 'BACKSTAB', '#ff8a1f', 1, { life: .9 }); sfxAt('backstab', b.x, b.y); shake = Math.max(shake, 5); }
        else sfxAt('swing', b.x, b.y);
        b.atkCd = 1; b.state = 'recover'; b.timer = .5; // se queda quieto 0.5 s tras atacar
      }
      break;
    case 'atkWind':
      b.timer -= dt; turnFace(b, toP, 6, dt);
      if (b.timer <= 0) {
        if (!P.dead && P.inv <= 0 && d < 28) { hurtPlayer(12, b.x, b.y, 200); sfxAt('stab', b.x, b.y); } else sfxAt('swing', b.x, b.y);
        b.atkCd = .9; b.state = 'recover'; b.timer = .5;
      }
      break;
    case 'recover': case 'stagger':
      b.timer -= dt; if (b.timer <= 0) b.state = (d < 200 && !calm) ? 'chase' : 'wander';
      break;
  }
}
function drawFrog(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y) - Math.round(b.z || 0), cr = b.state === 'crouch', lp = b.state === 'leap', m = Math.cos(b.face) >= 0 ? 1 : -1;
  const r = (a, bb, w, h, c) => { const X = m < 0 ? -(a + w) : a; rect(ox + X, oy + bb, w, h, c); };
  const G = '#49a83a', GL = '#7ed957', GD = '#2c6a2b', SP = '#8a3fa8', BL = '#d9e8a0', sq = cr ? 2 : 0;
  if (lp) { r(-13, -6, 7, 2, GD); r(-15, -5, 3, 1, GD); r(5, -7, 5, 2, GD); }
  else { r(-9, -4 + (cr ? 1 : 0), 5, 4 - (cr ? 1 : 0), GD); r(4, -3, 3, 3, GD); }
  r(-7, -8 + sq, 14, 7 - sq, G); r(-5, -9 + sq, 10, 2, GL); r(-5, -3, 10, 2, BL);
  r(-4, -7 + sq, 2, 2, SP); r(0, -6 + sq, 2, 1, SP); r(-6, -5 + sq, 1, 1, SP);
  r(2, -11 + sq, 4, 3, G); r(3, -11 + sq, 3, 2, '#ffe14d'); r(4, -10 + sq, 1, 1, '#111111');
  r(-1, -11 + sq, 3, 3, G); r(0, -11 + sq, 2, 2, '#ffe14d');
  r(5, -6 + sq, 3, 1, GD); if (cr) r(5, -5, 2, 2, BL);
}
function drawSnake(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y), f = b.face, cs = Math.cos(f), sn = Math.sin(f), up = b.state === 'biteWind' ? 3 : 0;
  const A = '#4a7a2a', L = '#6a9a3a', D = '#2f4a1c', Y = '#d4c46a';
  for (let i = 6; i >= 1; i--) {
    const w = Math.sin(b.anim - i * .9) * 2.2 * (i / 6 + .3), sx = Math.round(ox - cs * i * 3.2 - sn * w), sy = Math.round(oy - sn * i * 3.2 + cs * w);
    rect(sx - 1, sy - 3, 3, 3, i & 1 ? A : L); rect(sx - 1, sy - 1, 3, 1, D); if (i === 3) rect(sx, sy - 3, 1, 1, Y);
  }
  rect(ox - 2, oy - 5 - up, 5, 4, A); rect(ox - 2, oy - 5 - up, 5, 1, L); rect(ox + (cs >= 0 ? 1 : -2), oy - 4 - up, 1, 1, '#ffe14d');
  if ((Math.floor(b.t * 3) & 1) || b.state === 'biteWind') rect(ox + Math.round(cs * 4) - (cs >= 0 ? 0 : 1), oy - 4 - up + Math.round(sn * 2), 2, 1, '#e8463b');
}
function drawBandit(b) {
  const m = Math.cos(b.face) >= 0 ? 1 : -1, ox = Math.round(b.x), oy = Math.round(b.y);
  const r = (a, bb, w, h, c) => { const X = m < 0 ? -(a + w) : a; rect(ox + X, oy + bb, w, h, c); };
  const CL = '#4a5240', CD = '#323a2c', HD = '#242a20', SK = '#e0b48a', MK = '#9a2f2f', BT = '#6b4a2b', BL = '#dfe6ee';
  const fr = Math.floor(b.anim) & 1, ln = (b.state === 'dash' || b.state === 'dashWind') ? 2 : 0, atk = b.state === 'atkWind' || b.state === 'strike';
  r(-4 + ln, -6, 3, 6 - (fr ? 1 : 0), CD); r(1 + ln, -6, 3, 6 - (fr ? 0 : 1), CD); r(-4 + ln, -1, 3, 1, BT); r(1 + ln, -1, 3, 1, BT);
  r(-5 + ln, -15, 10, 9, CL); r(-5 + ln, -15, 10, 2, '#5d6652'); r(-5 + ln, -8, 10, 1, BT);
  r(-3 + ln, -21, 7, 6, HD); r(-1 + ln, -19, 4, 3, SK); r(-1 + ln, -17, 4, 2, MK); r(1 + ln, -19, 1, 1, '#111111');
  r(4 + ln, -13, 3, 3, CL);
  if (atk) r(7 + ln, -14, 6, 1, BL); else { r(6 + ln, -12, 3, 1, BL); r(6 + ln, -13, 1, 3, BT); }
}

/* =====================================================================
   Las Ruinas Vampíricas: mapa, ratas vampiro y Señor Vampiro
   ===================================================================== */
const RUIN_CAP = { rat: 10, vamp: 1 }; // ratas cerca del jugador; solo 1 Señor Vampiro vivo a la vez
const RAT_HALF = .45; // las ratas pueden morder cuando la invulnerabilidad del jugador (.9 s) va por la mitad
function buildRuins() {
  const m = newMap(640, 640, [20, 620, 46, 622], ruinTiles); MAPS.ruins = m; useMap(m);
  const r = mulberry32(91357);
  for (let x = 8; x < 640; x += 22) { addObs(x + 12, 44, { spr: ruinWalls[((x / 22) | 0) % 4 === 1 ? 1 : 0], ox: 12, oy: 36, r: 11, struct: true, sw: 22 }); if (x < 285 || x > 350) addObs(x + 12, 636, { spr: ruinWalls[2], ox: 12, oy: 12, r: 11, struct: true, sw: 22 }); }
  for (let y = 66; y < 636; y += 22) { addObs(8, y, { spr: ruinWalls[0], ox: 12, oy: 36, r: 11, struct: true, sw: 22 }); if (y !== 198 && y !== 220) addObs(632, y, { spr: ruinWalls[0], ox: 12, oy: 36, r: 11, struct: true, sw: 22 }); }
  addObs(320, 636, { spr: SPR.ruinDoor, ox: 32, oy: 40, r: 1, struct: true, sw: 40 });
  for (const x of [292, 348]) addObs(x, 628, { r: 9, struct: true, noDraw: true });
  addObs(628, 209, { draw: drawLibDoor, r: 14, struct: true, sw: 26 });
  m.inter.push({ id: 'libDoor', x: 606, y: 212, r: 30, fn: () => askLibrary() });
  const cols = [];
  for (const x of [140, 250, 390, 500]) for (const y of [150, 290, 430]) cols.push([x + (r() * 20 - 10), y + (r() * 20 - 10)]);
  for (const c of cols) { const k = r(); addObs(c[0], c[1], { spr: ruinCols[k < .35 ? 0 : k < .75 ? 1 : 2], ox: 12, oy: 52, r: 8, struct: true, sw: 18 }); }
  for (const y of [140, 290, 440]) for (const x of [60, 580]) { addObs(x - 9, y, { spr: SPR.sarco, ox: 19, oy: 22, r: 9, struct: true, sw: 36 }); addObs(x + 9, y, { r: 9, struct: true, noDraw: true }); }
  for (const c of [[100, 96], [540, 96], [100, 570], [540, 570], [196, 220], [444, 220], [196, 360], [444, 360], [290, 96], [350, 96]]) addObs(c[0], c[1], { draw: drawCandelabra, r: 3, struct: true, sw: 8 });
  for (const x of [120, 230, 410, 520]) addObs(x, 62, { draw: drawBanner, r: .5, struct: true, sw: 1 });
  for (let n = 0, tries = 0; n < 22 && tries < 400; tries++) { const x = 50 + r() * 540, y = 80 + r() * 510; if (treeNear(x, y, 22) || (x > 290 && x < 350)) continue; addObs(x, y, { spr: SPR.rock[(r() * 2) | 0], ox: 8, oy: 10, r: 5, struct: true, sw: 14 }); n++; }
  const DT = [10, 12, 12, 13, 14, 15, 15, 12];
  for (let i = 0; i < 260; i++) m.decor.push({ x: 30 + ((r() * 580) | 0), y: 56 + ((r() * 560) | 0), t: DT[(r() * DT.length) | 0] });
  m.floor.push({ x: 0, y: 0, draw: drawRuinsFloor, pre: true });
  m.inter.push({ id: 'ruinsExit', x: 320, y: 606, r: 30, fn: () => exitRuins() });
  return m;
}
const ruinCarpet = mk(44, 560, g => {
  const hs = (x, y) => (((x * 73856093) ^ (y * 19349663)) >>> 0) % 7;
  for (let y = 52; y < 612; y += 8) for (let x = 298; x < 342; x += 8) { const h = hs(x, y); if (h === 0) continue; px(g, x - 298, y - 52, 8, 8, h === 1 ? '#3c1019' : '#4a1620'); if (x === 298 || x === 338) px(g, (x === 298 ? x : x + 6) - 298, y - 52, 2, 8, '#b08a3a'); }
});
function drawRuinsFloor() {
  ctx.drawImage(ruinCarpet, 298, 52);
  for (const p of [[110, 250, 26], [520, 330, 30], [200, 500, 22], [440, 120, 24], [330, 400, 18]]) { ctx.globalAlpha = .35; circ(ctx, p[0], p[1], p[2], '#2f4a2c'); ctx.globalAlpha = .25; circ(ctx, p[0] - 4, p[1] - 3, p[2] - 8, '#4d6b3f'); ctx.globalAlpha = 1; }
}
function drawRuinsFloorOld() {
  const cx = Math.round(cam.x), cy = Math.round(cam.y);
  const hs = (x, y) => (((x * 73856093) ^ (y * 19349663)) >>> 0) % 7;
  for (let y = Math.max(52, Math.floor(cy / 8) * 8); y < Math.min(612, cy + V + 8); y += 8) for (let x = 298; x < 342; x += 8) { // alfombra carmesí raída por el centro
    if (x + 8 < cx || x > cx + V) continue; const h = hs(x, y);
    if (h === 0) continue; rect(x, y, 8, 8, h === 1 ? '#3c1019' : '#4a1620'); if (x === 298 || x === 338) rect(x === 298 ? x : x + 6, y, 2, 8, '#b08a3a');
  }
  for (const p of [[110, 250, 26], [520, 330, 30], [200, 500, 22], [440, 120, 24], [330, 400, 18]]) { ctx.globalAlpha = .35; circ(ctx, p[0], p[1], p[2], '#2f4a2c'); ctx.globalAlpha = .25; circ(ctx, p[0] - 4, p[1] - 3, p[2] - 8, '#4d6b3f'); ctx.globalAlpha = 1; }
}
const ruinMist = mk(96, 96, g => { const gr = g.createRadialGradient(48, 48, 0, 48, 48, 48); gr.addColorStop(0, 'rgba(160,120,200,.13)'); gr.addColorStop(1, 'rgba(160,120,200,0)'); g.fillStyle = gr; g.fillRect(0, 0, 96, 96); });
function drawRuinsAtmos() { // penumbra gótica: oscuridad con luz violácea alrededor del jugador y bruma tenue
  const ccx = Math.round(cam.x), ccy = Math.round(cam.y);
  ctx.fillStyle = 'rgba(22,8,34,.2)'; ctx.fillRect(0, 0, V, V);
  for (let k = 0; k < 8; k++) { const x = (((k * 91.7 + gt * (3 + (k % 3)) - ccx * .5) % 300) + 300) % 300 - 50, y = (((k * 63.3 - ccy * .5) % 300) + 300) % 300 - 50; ctx.drawImage(ruinMist, Math.round(x), Math.round(y), 130, 130); }
  const px0 = P.x - ccx, py0 = P.y - 8 - ccy, g = ctx.createRadialGradient(px0, py0, 40, px0, py0, 150);
  g.addColorStop(0, 'rgba(6,2,12,0)'); g.addColorStop(1, 'rgba(6,2,12,.72)'); ctx.fillStyle = g; ctx.fillRect(0, 0, V, V);
  const g2 = ctx.createRadialGradient(px0, py0, 0, px0, py0, 56); g2.addColorStop(0, 'rgba(200,160,255,.08)'); g2.addColorStop(1, 'rgba(200,160,255,0)'); ctx.fillStyle = g2; ctx.fillRect(0, 0, V, V);
}
buildRuins();
buildLibrary();
buildBeach();
function enterRuins() { sfx('stairs'); fadeTo(() => enterZone('ruins', 320, 570, { spawn: true })); }
function exitRuins() { sfx('stairs'); fadeTo(() => enterZone('swamp', RU.x, RU.y + 48, { spawn: true })); }
function spawnRatPack(minD, ring) { // manadas de 3 a 5
  const q = swampSpot(minD || 200, ring); if (!q) return false;
  const n = Math.min(3 + ((Math.random() * 3) | 0), Math.max(3, RUIN_CAP.rat - aliveNear('rat')));
  for (let k = 0; k < n; k++) for (let tr = 0; tr < 12; tr++) { const sx = q.x + rand(-22, 22), sy = q.y + rand(-22, 22); if (!treeNear(sx, sy, 8) && sx > MINX && sx < MAXX && sy > MINY && sy < MAXY) { boars.push(newBoar(sx, sy, 'rat')); break; } }
  return true;
}
/* ---- Rata vampiro: rápida, se abalanza; puede morder cuando la invulnerabilidad del jugador va por la mitad ---- */
function updateRat(b, dt) {
  b.atkCd -= dt;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil;
  switch (b.state) {
    case 'wander':
      b.timer -= dt;
      if (b.timer <= 0) { b.walking = !b.walking; b.timer = rand(.8, 2); b.wAng = Math.random() * TAU; }
      if (b.walking) { b.face = b.wAng; if (moveEnt(b, Math.cos(b.wAng) * 24 * dt, Math.sin(b.wAng) * 24 * dt, b.r)) b.wAng += Math.PI * rand(.5, 1.2); }
      if (!calm && d < 170 && !blocked(b.x, b.y - 4, P.x, P.y - 4)) b.state = 'chase';
      break;
    case 'chase':
      turnFace(b, toP, 8, dt);
      if (calm || d > 260) { b.state = 'wander'; break; }
      if (d < 56 && b.atkCd <= 0) { // se lanza justo para caer cuando la invulnerabilidad del jugador vaya por la mitad (.45 s); una sola rata en el aire a la vez
        const lead = .16 + Math.max(0, d - 12) / 250;
        if (P.inv <= RAT_HALF + lead + .03 && !boars.some(o => o !== b && o.type === 'rat' && !o.dying && (o.state === 'crouch' || (o.state === 'leap' && !o.hitDone)))) { b.state = 'crouch'; b.timer = .16; sfxAt('rat', b.x, b.y); break; }
      }
      if (d > 14) moveEnt(b, Math.cos(toP) * 92 * dt, Math.sin(toP) * 92 * dt, b.r);
      break;
    case 'crouch':
      b.timer -= dt; turnFace(b, toP, 10, dt);
      if (b.timer <= 0) { b.state = 'leap'; b.lt = 0; b.lAng = toP; b.hitDone = false; }
      break;
    case 'leap':
      b.lt += dt; b.face = b.lAng; b.z = Math.sin(Math.min(1, b.lt / .22) * Math.PI) * 7;
      moveEnt(b, Math.cos(b.lAng) * 250 * dt, Math.sin(b.lAng) * 250 * dt, b.r);
      if (!b.hitDone && !P.dead && P.inv <= .45 && Math.hypot(P.x - b.x, P.y - b.y) < 12) { b.hitDone = true; hurtPlayer(12, b.x, b.y, 200); sfxAt('bite', b.x, b.y); }
      if (b.lt >= .22) { b.z = 0; b.state = 'recover'; b.timer = .45; b.atkCd = .3; }
      break;
    case 'recover': case 'stagger':
      b.timer -= dt; b.z = 0; if (b.timer <= 0) b.state = (d < 260 && !calm) ? 'chase' : 'wander';
      break;
  }
}
/* ---- Señor Vampiro: mantiene distancia, ciclo de magias (Proyectil de Sangre / Círculo Negro) y Mordisco ---- */
function castBlackWave(b) { blackWaves.push({ x: b.x, y: b.y, t: 0, hit: new Set(), src: b }); sfxAt('bwave', b.x, b.y); shake = Math.max(shake, 3); }
function updateBlackWaves(dt) {
  for (const w of blackWaves) {
    w.t += dt; const R = 70 * Math.min(1, w.t / .3), src = w.src;
    const heal = () => { if (src && !src.dying) { src.hp = Math.min(src.max, src.hp + 15); addText(src.x, src.y - 34, '+15', '#7bff9a', 1, { life: .8 }); } };
    if (!P.dead && !w.hit.has('P') && P.inv <= 0 && Math.hypot(P.x - w.x, P.y - 8 - w.y) <= R + 4) { w.hit.add('P'); hurtPlayer(30, w.x, w.y, 300); heal(); }
    for (const b of boars) if (b.type === 'rat' && !b.dying && !w.hit.has(b) && Math.hypot(b.x - w.x, b.y - w.y) <= R + b.r) {
      w.hit.add(b); b.hp -= 30; b.flash = .12; heal(); spark(b.x, b.y - 6, 8, '#5a2a8a', 70, 0, TAU);
      if (b.hp <= 0) b.noXp = true; // si muere por el Círculo Negro no da XP
      checkDeath(b);
    }
  }
  blackWaves = blackWaves.filter(w => w.t < .5);
}
function updateVamp(b, dt) {
  if (!b.init) { b.init = true; b.cd = 1; b.cycle = 0; b.biteCd = 0; b.pause = 0; }
  b.cd -= dt; b.biteCd -= dt; b.pause -= dt;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil;
  switch (b.state) {
    case 'wander':
      b.timer -= dt; if (b.timer <= 0) { b.timer = rand(1.5, 3); b.wAng = Math.random() * TAU; } turnFace(b, b.wAng, 1.2, dt);
      if (!calm && d < 260 && !blocked(b.x, b.y - 4, P.x, P.y - 4)) { b.state = 'fight'; b.cd = .8; }
      break;
    case 'fight': {
      turnFace(b, toP, 3.2, dt);
      if (calm || d > 380) { b.state = 'wander'; break; }
      if (d < 36 && b.biteCd <= 0) { b.state = 'biteWind'; b.timer = .25; sfxAt('hiss', b.x, b.y); break; }
      const mv = d < 85 ? -1 : d > 150 ? 1 : 0; // mantiene la distancia
      if (mv) moveEnt(b, Math.cos(toP) * mv * 62 * dt, Math.sin(toP) * mv * 62 * dt, b.r);
      const side = Math.sin(b.t * .9) > 0 ? 1 : -1; moveEnt(b, Math.cos(toP + Math.PI / 2) * side * 22 * dt, Math.sin(toP + Math.PI / 2) * side * 22 * dt, b.r);
      if (b.cd <= 0 && b.pause <= 0 && d < 300 && !blocked(b.x, b.y - 4, P.x, P.y - 4)) { b.state = b.cycle === 0 ? 'castBlood' : 'castCircle'; b.timer = .2; sfxAt('vcast', b.x, b.y); }
      break;
    }
    case 'castBlood':
      b.timer -= dt; turnFace(b, toP, 6, dt);
      if (b.timer <= 0) { b.state = 'volley'; b.shots = 0; b.vt = 0; }
      break;
    case 'volley': // 3 proyectiles, de uno en uno
      b.vt -= dt; turnFace(b, toP, 5, dt);
      if (b.vt <= 0) {
        const a = Math.atan2(P.y - 6 - (b.y - 10), P.x - b.x);
        projs.push({ kind: 'blood', x: b.x, y: b.y - 10, vx: Math.cos(a) * 170, vy: Math.sin(a) * 170, life: 2.4, sx: b.x, sy: b.y });
        sfxAt('vcast', b.x, b.y); b.shots++; b.vt = .22;
        if (b.shots >= 3) { b.state = 'fight'; b.cd = 1; b.cycle = 1; }
      }
      break;
    case 'castCircle':
      b.timer -= dt;
      if (b.timer <= 0) { castBlackWave(b); b.state = 'fight'; b.pause = 1; b.cd = 1.2; b.cycle = 0; } // tras el Círculo Negro: pausa de 1 s (aún puede morder)
      break;
    case 'biteWind':
      b.timer -= dt; turnFace(b, toP, 6, dt);
      if (b.timer <= 0) {
        if (!P.dead && P.inv <= 0 && Math.hypot(P.x - b.x, P.y - b.y) < 46) { hurtPlayer(20, b.x, b.y, 220, { ignoreDef: true }); applyPoison(10, 2); sfxAt('bite', b.x, b.y); } // mordisco: 20 + veneno 10/s por 2 s (ignora defensa)
        b.biteCd = 1.4; b.state = 'fight';
      }
      break;
    case 'recover': case 'stagger':
      b.timer -= dt; if (b.timer <= 0) b.state = (d < 380 && !calm) ? 'fight' : 'wander';
      break;
  }
}
function drawRat(b) {
  const m = Math.cos(b.face) >= 0 ? 1 : -1, ox = Math.round(b.x), oy = Math.round(b.y) - Math.round(b.z || 0);
  const r = (a, bb, w, h, c) => { const X = m < 0 ? -(a + w) : a; rect(ox + X, oy + bb, w, h, c); };
  const fr = Math.floor(b.t * 14) & 1, cr = b.state === 'crouch', lp = b.state === 'leap', sq = cr ? 1 : 0;
  r(-10, -3 - fr, 5, 1, '#7a4a5a'); r(-12, -4 - fr, 3, 1, '#7a4a5a');
  r(-6, -6 + sq, 11, 5 - sq, '#4d4558'); r(-5, -7 + sq, 9, 2, '#6a6075');
  if (lp) { r(-6, -11, 5, 4, '#2a2030'); r(0, -11, 5, 4, '#2a2030'); r(-5, -10, 3, 2, '#5a2a45'); r(1, -10, 3, 2, '#5a2a45'); } else r(-4, -8 + sq, 5, 2, '#2a2030');
  r(4, -7 + sq, 5, 4, '#5a5166'); r(5, -9 + sq, 2, 2, '#3a3040'); r(7, -6 + sq, 1, 1, '#ff2a3a'); r(9, -5 + sq, 1, 1, '#2a2030'); r(8, -3 + sq, 1, 2, '#ffffff');
  r(-4, -1, 2, 1 + fr, '#2a2030'); r(2, -1, 2, 2 - fr, '#2a2030');
}
function drawVamp(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y), bob = Math.floor(gt * 1.5) & 1, casting = b.state === 'castBlood' || b.state === 'castCircle' || b.state === 'volley', bite = b.state === 'biteWind';
  const CP = '#1a1022', LN = '#8a1e32', SU = '#2b1d3a', SK = '#e6dfe8', HR = '#0d0812';
  rect(ox - 8, oy - 24 + bob, 16, 22, CP); rect(ox - 8, oy - 24 + bob, 2, 22, LN); rect(ox + 6, oy - 24 + bob, 2, 22, LN);
  rect(ox - 4, oy - 20 + bob, 8, 14, SU); rect(ox - 1, oy - 20 + bob, 2, 10, '#d8d0e0'); rect(ox - 4, oy - 13 + bob, 8, 1, LN);
  rect(ox - 6, oy - 23 + bob, 2, 6, CP); rect(ox + 4, oy - 23 + bob, 2, 6, CP);
  rect(ox - 3, oy - 28 + bob, 6, 7, SK); rect(ox - 3, oy - 30 + bob, 6, 3, HR); rect(ox - 3, oy - 28 + bob, 1, 3, HR); rect(ox + 2, oy - 28 + bob, 1, 2, HR);
  rect(ox - 2, oy - 25 + bob, 1, 1, '#ff2a3a'); rect(ox + 1, oy - 25 + bob, 1, 1, '#ff2a3a'); rect(ox - 1, oy - 22 + bob, 1, 2 + (bite ? 1 : 0), '#ffffff'); rect(ox + 1, oy - 22 + bob, 1, 2 + (bite ? 1 : 0), '#ffffff');
  rect(ox - 4, oy - 2, 3, 2, HR); rect(ox + 1, oy - 2, 3, 2, HR);
  if (casting) { rect(ox - 10, oy - 24 + bob, 3, 2, SK); rect(ox + 7, oy - 24 + bob, 3, 2, SK); ctx.globalAlpha = .4; circ(ctx, ox - 9, oy - 24 + bob, 5, b.state === 'castCircle' ? '#7a3fb0' : '#ff2a3a'); circ(ctx, ox + 9, oy - 24 + bob, 5, b.state === 'castCircle' ? '#7a3fb0' : '#ff2a3a'); ctx.globalAlpha = 1; }
}
function drawBlackWaves() {
  for (const w of blackWaves) {
    const R = 70 * Math.min(1, w.t / .3), a = clamp(1 - w.t / .5, 0, 1);
    ctx.globalAlpha = .55 * a; circ(ctx, Math.round(w.x), Math.round(w.y), Math.round(R), '#0b0612'); ctx.globalAlpha = 1;
    ringPts(w.x, w.y, R, '#7a3fb0', a, 3); ringPts(w.x, w.y, Math.max(2, R - 5), '#2a1442', a * .8, 2);
  }
}

/* =====================================================================
   v1.0 · Ciclo día/noche (solo se ve en el bosque; el tiempo corre en todas partes), lobos y estadísticas
   ===================================================================== */
const DAY_LEN = 600; // día 5 min · atardecer 1 · noche 3 · amanecer 1
const DAY_KEYS = [[0, 0, 0, 0, 0], [300, 0, 0, 0, 0], [330, 255, 140, 60, .18], [360, 90, 60, 140, .32], [390, 10, 20, 70, .5], [510, 10, 20, 70, .5], [540, 90, 60, 140, .32], [570, 255, 150, 90, .18], [600, 0, 0, 0, 0]];
function isNight() { return dayT >= 360 && dayT < 540; }
function dayPhase() { return dayT < 300 ? 'day' : dayT < 360 ? 'dusk' : dayT < 540 ? 'night' : 'dawn'; }
function dayTint() {
  for (let i = 1; i < DAY_KEYS.length; i++) if (dayT <= DAY_KEYS[i][0]) {
    const a = DAY_KEYS[i - 1], b = DAY_KEYS[i], k = (dayT - a[0]) / (b[0] - a[0]);
    return { r: Math.round(a[1] + (b[1] - a[1]) * k), g: Math.round(a[2] + (b[2] - a[2]) * k), b: Math.round(a[3] + (b[3] - a[3]) * k), a: a[4] + (b[4] - a[4]) * k };
  }
  return { r: 0, g: 0, b: 0, a: 0 };
}
function drawVolcAtmos() { // calor, brasas y penumbra rojiza
  const ccx = Math.round(cam.x), ccy = Math.round(cam.y);
  ctx.fillStyle = 'rgba(110,26,8,.16)'; ctx.fillRect(0, 0, V, V);
  const px0 = P.x - ccx, py0 = P.y - 8 - ccy, g = ctx.createRadialGradient(px0, py0, 50, px0, py0, 170); g.addColorStop(0, 'rgba(20,4,2,0)'); g.addColorStop(1, 'rgba(20,4,2,.55)'); ctx.fillStyle = g; ctx.fillRect(0, 0, V, V);
  for (let k = 0; k < 18; k++) { const x = (((k * 71.3 + Math.sin(gt * .6 + k) * 14 - ccx * .8) % 260) + 260) % 260 - 10, y = ((((k * 47.9) - gt * (14 + (k % 4) * 6) - ccy * .8) % 260) + 260) % 260 - 10; ctx.globalAlpha = .6; ctx.fillStyle = k % 3 ? '#ff9a3d' : '#ffd23f'; ctx.fillRect(Math.round(x), Math.round(y), 2, 2); }
  ctx.globalAlpha = 1;
  if (flashWhite > 0) { ctx.globalAlpha = Math.min(1, flashWhite * 1.2); ctx.fillStyle = '#ffffff'; ctx.fillRect(0, 0, V, V); ctx.globalAlpha = 1; }
}
function drawDayNight() {
  const t = dayTint(); if (t.a <= .003) return;
  const cx = Math.round(cam.x), cy = Math.round(cam.y), px0 = P.x - cx, py0 = P.y - 8 - cy, ls = clamp(t.a / .5, 0, 1), R = 72 + 40 * ls, col = t.r + ',' + t.g + ',' + t.b;
  const g = ctx.createRadialGradient(px0, py0, 8, px0, py0, R); // luz que sigue al jugador (más notoria de noche)
  g.addColorStop(0, 'rgba(' + col + ',' + (t.a * (1 - (.3 + .5 * ls))).toFixed(3) + ')'); g.addColorStop(1, 'rgba(' + col + ',' + t.a.toFixed(3) + ')');
  ctx.fillStyle = g; ctx.fillRect(0, 0, V, V);
  const g2 = ctx.createRadialGradient(px0, py0, 0, px0, py0, 62); g2.addColorStop(0, 'rgba(255,225,160,' + (.05 + .12 * ls).toFixed(3) + ')'); g2.addColorStop(1, 'rgba(255,225,160,0)'); ctx.fillStyle = g2; ctx.fillRect(0, 0, V, V);
  for (const w of [[780, 740], [820, 740]]) { // las ventanas de la cabaña brillan
    const sx = w[0] - cx, sy = w[1] - cy; if (sx < -40 || sx > V + 40 || sy < -40 || sy > V + 40) continue;
    const gw = ctx.createRadialGradient(sx, sy, 0, sx, sy, 30); gw.addColorStop(0, 'rgba(255,214,120,' + (.5 * ls).toFixed(3) + ')'); gw.addColorStop(1, 'rgba(255,214,120,0)'); ctx.fillStyle = gw; ctx.fillRect(sx - 30, sy - 30, 60, 60);
    ctx.globalAlpha = clamp(ls * 1.3, 0, 1); ctx.fillStyle = '#fff0b8'; ctx.fillRect(sx - 5, sy - 4, 10, 8); ctx.globalAlpha = 1;
  }
  for (const b of boars) if (b.type === 'wolf' && !b.dying) { // ojos rojos que brillan en la oscuridad
    const ex = Math.round(b.x - cx), ey = Math.round(b.y - cy) - 7 - Math.round(b.z || 0), m = Math.cos(b.face) >= 0 ? 1 : -1; if (ex < -10 || ex > V + 10 || ey < -10 || ey > V + 10) continue;
    ctx.globalAlpha = .35; ctx.fillStyle = '#ff2a2a'; ctx.fillRect(ex + 3 * m - 3, ey - 2, 7, 5); ctx.globalAlpha = 1; ctx.fillStyle = '#ff3b3b'; ctx.fillRect(ex + 5 * m, ey, 1, 1); ctx.fillRect(ex + 7 * m, ey, 1, 1);
  }
}
function wakeBoar(b) { b.nightWake = dayCount; if (b.state === 'sleep') { b.state = 'recover'; b.timer = .6; } addText(b.x, b.y - 22, '!', '#ff3b30', 2); }
function wakeBoarsNear(x, y, r) { for (const b of boars) if (b.type === 'boar' && b.nightWake !== dayCount && isNight() && Math.hypot(b.x - x, b.y - y) < r) wakeBoar(b); }
function boarAsleep(b) { return b.type === 'boar' && curZone === 'forest' && isNight() && b.nightWake !== dayCount && !b.dying; }
function drawZzz(b) {
  for (let i = 0; i < 2; i++) { const ph = (gt * .5 + i * .5) % 1, zx = Math.round(b.x + 8 + ph * 6), zy = Math.round(b.y - 18 - ph * 12), s = 3 + i;
    ctx.globalAlpha = Math.min(1, (1 - ph) * 1.6) * .9; rect(zx, zy, s, 1, '#e8f4ff'); for (let k = 1; k < s - 1; k++) rect(zx + s - 1 - k, zy + k, 1, 1, '#e8f4ff'); rect(zx, zy + s - 1, s, 1, '#e8f4ff'); }
  ctx.globalAlpha = 1;
}
/* ---- Lobo de Ojos Rojos: acecha en las sombras y salta a morder (solo de noche) ---- */
const WOLF_CAP = 6;
function spawnWolfPack() { // manadas de 2 o 3, fuera de la cámara
  const q = swampSpot(0, true); if (!q) return false; const n = Math.min(2 + ((Math.random() * 2) | 0), Math.max(2, WOLF_CAP - alive('wolf')));
  for (let k = 0; k < n; k++) for (let tr = 0; tr < 12; tr++) { const sx = q.x + rand(-24, 24), sy = q.y + rand(-24, 24); if (!treeNear(sx, sy, 8) && sx > MINX && sx < MAXX && sy > MINY && sy < MAXY) { const w = newBoar(sx, sy, 'wolf'); w.orb = Math.random() < .5 ? 1 : -1; boars.push(w); break; } }
  return true;
}
function updateWolf(b, dt) {
  b.atkCd -= dt;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil;
  switch (b.state) {
    case 'wander':
      b.timer -= dt; if (b.timer <= 0) { b.walking = !b.walking; b.timer = rand(1, 2.5); b.wAng = Math.random() * TAU; }
      if (b.walking) { b.face = b.wAng; if (moveEnt(b, Math.cos(b.wAng) * 26 * dt, Math.sin(b.wAng) * 26 * dt, b.r)) b.wAng += Math.PI * rand(.5, 1.2); }
      if (!calm && d < 300) b.state = 'stalk';
      break;
    case 'stalk': { // los lobos rodean al jugador a ~110 px y esperan el momento de saltar
      turnFace(b, toP, 4, dt);
      if (calm || d > 420) { b.state = 'wander'; break; }
      if (d > 135) moveEnt(b, Math.cos(toP) * 74 * dt, Math.sin(toP) * 74 * dt, b.r);
      else if (d < 85) moveEnt(b, -Math.cos(toP) * 55 * dt, -Math.sin(toP) * 55 * dt, b.r);
      else moveEnt(b, Math.cos(toP + b.orb * Math.PI / 2) * 52 * dt, Math.sin(toP + b.orb * Math.PI / 2) * 52 * dt, b.r);
      if (b.atkCd <= 0 && d < 150 && !boars.some(o => o !== b && (o.type === 'wolf' || o.type === 'swolf') && !o.dying && (o.state === 'crouch' || o.state === 'leap'))) { b.state = 'crouch'; b.timer = .35; sfxAt('hiss', b.x, b.y); }
      break;
    }
    case 'crouch':
      b.timer -= dt; turnFace(b, toP, 7, dt);
      if (b.timer <= 0) { b.state = 'leap'; b.lt = 0; b.lAng = toP; b.hitDone = false; }
      break;
    case 'leap':
      b.lt += dt; b.face = b.lAng; b.z = Math.sin(Math.min(1, b.lt / .34) * Math.PI) * 9;
      moveEnt(b, Math.cos(b.lAng) * 235 * dt, Math.sin(b.lAng) * 235 * dt, b.r);
      if (!b.hitDone && !P.dead && P.inv <= 0 && Math.hypot(P.x - b.x, P.y - b.y) < 13) { b.hitDone = true; hurtPlayer(b.type === 'swolf' ? 15 : 14, b.x, b.y, 220); sfxAt('bite', b.x, b.y); if (b.type === 'swolf' && Math.random() < .2) applyBleedP(5, 3); }
      if (b.lt >= .34) { b.z = 0; b.state = 'recover'; b.timer = .9; b.atkCd = rand(2.2, 3.6); }
      break;
    case 'recover': case 'stagger':
      b.timer -= dt; b.z = 0; if (b.timer <= 0) b.state = (d < 420 && !calm) ? 'stalk' : 'wander';
      break;
  }
}
function drawWolf(b) {
  const m = Math.cos(b.face) >= 0 ? 1 : -1, ox = Math.round(b.x), oy = Math.round(b.y) - Math.round(b.z || 0);
  const r = (a, bb, w, h, c) => { const X = m < 0 ? -(a + w) : a; rect(ox + X, oy + bb, w, h, c); };
  const fr = Math.floor(b.t * 8) & 1, cr = b.state === 'crouch', lp = b.state === 'leap', sq = cr ? 2 : 0, G = '#4a4d5a', GL = '#6a6e80', GD = '#2c2e38';
  r(-12, -8 + sq - (lp ? 2 : 0), 5, 2, GD); r(-10, -7 + sq, 4, 2, G);
  r(-8, -9 + sq, 15, 6, G); r(-7, -10 + sq, 12, 2, GL); r(-8, -4 + sq, 15, 1, GD);
  r(5, -11 + sq, 7, 6, G); r(6, -13 + sq, 2, 2, GD); r(9, -13 + sq, 2, 2, GD); r(11, -9 + sq, 3, 3, GL); r(13, -9 + sq, 1, 1, '#111111');
  r(8, -10 + sq, 1, 1, '#ff2a2a'); r(10, -10 + sq, 1, 1, '#ff2a2a');
  if (lp) { r(-8, -3, 4, 1, GD); r(5, -3, 4, 1, GD); } else { r(-7, -3 + sq, 2, 3 - sq, GD); r(-3, -3 + sq, 2, 3 - sq + fr, GD); r(2, -3 + sq, 2, 3 - sq + (1 - fr), GD); r(6, -3 + sq, 2, 3 - sq, GD); }
}

/* =====================================================================
   v1.0 · Bestiario, Tablón de Misiones y Daga Arrojadiza
   ===================================================================== */
const BEAST = [
  { k: 'boar', n: 'Jabalí', lore: 'Se abalanza violentamente sobre la gente, pero si choca contra un árbol termina aturdido.' },
  { k: 'wolf', n: 'Lobo de Ojos Rojos', lore: 'Criaturas de la noche. Cazan en manadas y acechan desde las sombras.' },
  { k: 'bat', n: 'Murciélago', lore: 'Se oculta en la oscuridad de la cueva y se lanza en picado sobre los incautos.' },
  { k: 'golem', n: 'Gólem', lore: 'Un guardián de roca que despierta cuando alguien invade su cueva.' },
  { k: 'spider', n: 'Araña', lore: 'Teje telarañas por toda la mazmorra. Quien las pisa camina como si el suelo lo agarrara.' },
  { k: 'elite', n: 'Araña de Élite', lore: 'Una araña mayor de picadura venenosa. Escupe veneno y deja charcos tóxicos a su paso.' },
  { k: 'boss', n: 'Araña Jefe', lore: 'La reina de la mazmorra. Su corazón late con una fuerza antigua.', loot: 'Corazón de Araña (mejora permanente)' },
  { k: 'frog', n: 'Rana Venenosa', lore: 'Salta sin descanso y deja charcos de veneno allí donde cae.' },
  { k: 'snake', n: 'Serpiente de Agua', lore: 'Se desliza en manadas por el lodo del pantano, sin que el barro la detenga.' },
  { k: 'bandit', n: 'Bandido', lore: 'Un truhan del pantano. Sabe esquivar con un dash y apuñalar por la espalda.' },
  { k: 'rat', n: 'Rata Vampiro', lore: 'Ratas voraces que atacan en jauría y muerden en cuanto bajas la guardia.' },
  { k: 'vamp', n: 'Señor Vampiro', lore: 'Señor de las ruinas. Mantiene las distancias y se alimenta de todo lo que alcanza su magia oscura.', loot: 'Colmillo de Vampiro (material de crafteo)' },
  { k: 'meteor', n: 'Meteorito', lore: 'Fragmento de roca ardiente que se lanza contra quien se acerca y estalla en llamas.' },
  { k: 'fireel', n: 'Elemental de Fuego', lore: 'Espíritu de fuego nacido de la lava. Dispara fuego líquido y embiste envuelto en llamas.' },
  { k: 'obsgolem', n: 'Gólem de Obsidiana', lore: 'Gigante forjado en el corazón del volcán. Su piel vítrea apenas siente los golpes.' },
  { k: 'crab', n: 'Cangrejo', lore: 'Un cangrejito de playa. Es inofensivo: solo quiere que lo dejen en paz.' },
  { k: 'puffer', n: 'Pez Globo', lore: 'Se infla al sentirse amenazado y dispara púas venenosas en todas direcciones.' },
  { k: 'squid', n: 'Calamar', lore: 'Se aleja a impulsos y lanza tinta que ciega a sus presas.' },
  { k: 'shark', n: 'Tiburón', lore: 'Rodea a su presa y se lanza a morder. Sus mordiscos hacen sangrar.' },
  { k: 'kraken', n: 'Kraken', lore: 'El terror de las Ruinas Submarinas. Sus tentáculos atrapan a quien intenta huir.', loot: 'Pulmón de Kraken (mejora permanente)' },
  { k: 'wizard', n: 'Hechicero Oscuro', lore: 'Dueño de una biblioteca prohibida bajo las ruinas. Sus libros hablan de hechizos que nadie debería leer.', loot: 'Hechizo de Habilidad (mejora permanente)' },
  { k: 'spectre', n: 'Espectro', lore: 'Alma atrapada entre las estanterías. Flota hacia los vivos y los toca con un frío mortal.' },
  { k: 'darkspectre', n: 'Espectro Oscuro', lore: 'Un espectro corrompido por la furia del hechicero: el doble de resistente y de letal.' },
  { k: 'titan', n: 'Titán de Magma', lore: 'Señor del volcán. Dicen que su núcleo arde desde que se formó la montaña.', loot: 'Núcleo de Magma (mejora permanente)' }
];
let bestSel = -1;
function beastCanvas(k, known) { // dibuja al enemigo con las mismas funciones del mundo, en un canvas pequeño
  const c = document.createElement('canvas'); c.width = 96; c.height = 96; const g = c.getContext('2d'); g.imageSmoothingEnabled = false;
  const saved = ctx; ctx = g;
  const SC = { sgolem: 2.6, igolem: 2.6, sphinx: 1.2, yeti: 1.3, mummy: 3.2, selem: 3.2, scorp: 4, illus: 4, swolf: 3.2, izombie: 3.2, ielem: 3.2, golem: 2.6, vamp: 2.5, elite: 3, boss: 1.5, obsgolem: 2.2, titan: 1.25, fireel: 2.8, bandit: 3, wizard: 2, spectre: 3.2, darkspectre: 3.2, crab: 5, puffer: 3.2, squid: 3, shark: 2, kraken: 1.2 }[k] || 3.6;
  try { g.scale(SC, SC); const b = newBoar(48 / SC, 82 / SC, k); b.face = 0; b.state = 'wander'; b.walking = false; b.z = 0; b.t = 0; drawBoar(b); } catch (e) { /* sin imagen */ } finally { ctx = saved; g.setTransform(1, 0, 0, 1, 0, 0); }
  if (!known) { g.globalCompositeOperation = 'source-in'; g.fillStyle = '#000'; g.fillRect(0, 0, 96, 96); }
  return c;
}
function showBestiary() { bestSel = -1; $('ovTitle').textContent = 'Bestiario'; $('ovMsg').textContent = ''; showView('best'); renderBest(); }
function renderBest() {
  const list = BEAST.filter(e => ET[e.k]), grid = $('bestGrid'); grid.innerHTML = '';
  list.forEach((e, i) => {
    const known = (stats.kills[e.k] || 0) > 0, d = document.createElement('div'); d.className = 'bcell' + (i === bestSel ? ' sel' : '');
    d.appendChild(beastCanvas(e.k, known)); d.addEventListener('click', () => { bestSel = i; renderBest(); }); grid.appendChild(d);
  });
  const det = $('bestDet'), e = list[bestSel];
  if (!e) { det.innerHTML = '<small>Toca un enemigo. Los que aún no has derrotado aparecen como una silueta negra.</small>'; return; }
  if (!(stats.kills[e.k] > 0)) { det.innerHTML = '<strong>???</strong><br><small>Derrota a este enemigo al menos una vez para descubrirlo.</small>'; return; }
  const t = ET[e.k], rg = a => a[0] === a[1] ? '' + a[0] : a[0] + '-' + a[1];
  det.innerHTML = '<strong>' + e.n + '</strong> <small>(derrotado ' + stats.kills[e.k] + (stats.kills[e.k] === 1 ? ' vez' : ' veces') + ')</small><br><small>' + e.lore + '</small><br><small><b>HP:</b> ' + t.hp + ' · <b>XP:</b> ' + rg(t.xp) + ' · <b>GC:</b> ' + rg(t.gold) + (e.loot ? '<br><b>Loot especial:</b> ' + e.loot : '') + '</small>';
}
$('ovBest').addEventListener('click', showBestiary);
$('bestBack').addEventListener('click', pauseView);
/* ---- Tablón de Misiones ---- */
const QUESTS = [
  { lv: 1, id: 'novato', name: 'Cazador novato', desc: 'Mata 5 jabalíes.', goal: 5, prog: () => stats.kills.boar || 0, gold: 50, xp: 50 },
  { lv: 1, id: 'corredor', name: 'Corredor experto', desc: 'Utiliza el dash 20 veces.', goal: 20, prog: () => stats.dashes, gold: 10, xp: 30 },
  { lv: 1, id: 'sigilo', name: 'Maestro del Sigilo', desc: 'Realiza un backstab 3 veces (dash + ataque a un enemigo distraído).', goal: 3, prog: () => stats.backstabs, gold: 20, xp: 30 },
  { lv: 5, id: 'exterminio', name: 'Exterminio', desc: 'Mata 10 arañas en la mazmorra.', goal: 10, prog: () => stats.spiderDun, gold: 100, xp: 100 },
  { lv: 5, id: 'bandidos', name: '¡Bandidos!', desc: 'Acaba con 3 bandidos en el pantano.', goal: 3, prog: () => stats.kills.bandit || 0, gold: 120, xp: 120 },
  { lv: 5, id: 'nocturno', name: 'Cazador nocturno', desc: 'Derrota a 10 lobos de noche.', goal: 10, prog: () => stats.kills.wolf || 0, gold: 100, xp: 150 },
  { lv: 10, id: 'sangre', name: 'Sangre Vampira', desc: 'Consigue 2 Colmillos de Vampiro.', goal: 2, prog: () => stats.fangs, gold: 130, xp: 200 },
  { lv: 10, id: 'lujo', name: 'Vestido de Lujo', desc: 'Equípate en los 6 slots de equipo.', goal: 6, prog: () => equip.filter(Boolean).length, gold: 150, xp: 200 },
  { lv: 10, id: 'millonario', name: 'Millonario', desc: 'Ten 1500 GC en el inventario.', goal: 1500, prog: () => gold, gold: 0, xp: 500 },
  { lv: 15, id: 'habilidoso', name: 'Habilidoso', desc: 'Mejora al máximo todas las habilidades.', goal: () => Object.keys(SKILLS).length, prog: () => Object.keys(SKILLS).filter(k => skLv(k) >= SKILLS[k].max).length, gold: 300, xp: 500 },
  { lv: 15, id: 'blindado', name: 'Blindado', desc: 'Alcanza una vida máxima de 350 o más.', goal: 350, prog: () => P.max, gold: 300, xp: 500 },
  { lv: 15, id: 'maestro', name: 'Cazador Maestro', desc: 'Completa el Bestiario (derrota a todos los enemigos al menos una vez).', get goal() { return BEAST.length; }, prog: () => BEAST.filter(e => (stats.kills[e.k] || 0) > 0).length, gold: 1000, xp: 2000 }
];
const qGoal = q => (typeof q.goal === 'function' ? q.goal() : q.goal);
const qDone = q => q.prog() >= qGoal(q);
const qUnlocked = q => P.lvl >= q.lv;
function questPending() { return QUESTS.some(q => qUnlocked(q) && !qClaimed[q.id] && qDone(q)); }
function claimQuest(id) {
  const q = QUESTS.find(x => x.id === id); if (!q || qClaimed[q.id] || !qUnlocked(q) || !qDone(q)) return false;
  qClaimed[q.id] = true; gold += q.gold; sfx('coin'); gainXp(q.xp); toast('Misión completada: ' + q.name); renderQuests(); return true;
}
function renderQuests() {
  let h = '', lv = 0;
  for (const q of QUESTS) {
    if (q.lv !== lv) { lv = q.lv; h += '<div class="qcat">Nivel ' + lv + (P.lvl < lv ? ' · se desbloquea al llegar al nivel ' + lv : '') + '</div>'; }
    const lock = !qUnlocked(q), cl = !!qClaimed[q.id], g = qGoal(q), pr = Math.min(q.prog(), g), ok = !lock && !cl && pr >= g;
    h += '<div class="qrow' + (cl ? ' done' : '') + (lock ? ' lock' : '') + '"><strong>' + q.name + '</strong><br><small>' + q.desc + '</small><div class="qbar"><i style="width:' + Math.round(100 * pr / g) + '%"></i></div><small>' + (lock ? 'Bloqueada' : pr + '/' + g) + ' · Recompensa: ' + (q.gold ? q.gold + ' GC · ' : '') + q.xp + ' XP</small><button class="ovb qclaim" data-q="' + q.id + '"' + (ok ? '' : ' disabled') + '>' + (cl ? 'Reclamada' : ok ? 'Reclamar' : 'En curso') + '</button></div>';
  }
  $('qList').innerHTML = h;
}
function openQuests() { if (paused) return; ovOrigin = 'village'; openOverlay('Tablón de Misiones', '', 'x'); showView('quest'); renderQuests(); }
$('qList').addEventListener('click', e => { const b = e.target && e.target.closest ? e.target.closest('button') : null; if (b && !b.disabled) claimQuest(b.getAttribute('data-q')); });
$('qClose').addEventListener('click', () => resumeFromOverlay());
function drawBoard(t) {
  const x = Math.round(t.x), y = Math.round(t.y);
  rect(x - 13, y - 6, 3, 6, '#4a2f18'); rect(x + 10, y - 6, 3, 6, '#4a2f18');
  rect(x - 15, y - 24, 30, 19, '#5e3b1e'); rect(x - 14, y - 23, 28, 17, '#8b5a2b'); rect(x - 14, y - 23, 28, 2, '#b07a40');
  rect(x - 11, y - 20, 8, 7, '#efe6c8'); rect(x - 1, y - 21, 8, 8, '#e8dcb0'); rect(x + 8, y - 19, 5, 6, '#efe6c8'); rect(x - 9, y - 12, 9, 5, '#e8dcb0'); rect(x + 2, y - 11, 8, 5, '#efe6c8');
  rect(x - 8, y - 21, 2, 2, '#d62a2a'); rect(x + 2, y - 22, 2, 2, '#d62a2a'); rect(x + 10, y - 20, 2, 2, '#d62a2a');
  rect(x - 10, y - 18, 6, 1, '#7a6a48'); rect(x - 10, y - 16, 4, 1, '#7a6a48'); rect(x, y - 19, 6, 1, '#7a6a48'); rect(x, y - 17, 5, 1, '#7a6a48');
  if (questPending()) drawText('!', x, y - 38 - (Math.floor(gt * 5) & 1), 2, '#ff3b30'); // hay recompensas por reclamar
}
function castDagger() {
  const a = P.ang, l = Math.max(1, skLv('dag'));
  projs.push({ kind: 'dagger', x: P.x + Math.cos(a) * 6, y: P.y - 8 + Math.sin(a) * 6, vx: Math.cos(a) * 270, vy: Math.sin(a) * 270, life: 1.1, dmg: DAG_DMG[l], ang: a });
  P.atkT = -1; sfx('dagger');
}

/* =====================================================================
   v1.0 · El Volcán: quemadura, lava, enemigos de fuego y el Titán de Magma
   ===================================================================== */
const FIRE_TYPES = { meteor: 1, fireel: 1, obsgolem: 1, titan: 1, crystal: 1 };
let vol = { floor: 1, seed: 1, cleared: false, doorOn: false, spawned: false, corpse: null }, titanDead = false, fireFx = [], fireWaves = [], flashWhite = 0;
const fireImmune = () => upg.core === 2 || potBuff.fireproof > 0; // Núcleo de Magma consumido
/* ---- Quemadura: prioriza el daño más alto (reemplaza si es mayor, renueva si es igual, ignora si es menor) ---- */
function applyBurn(dmg, dur) {
  if (P.dead || fireImmune()) return; dur = dur || 3;
  if (!(P.burnT > 0)) { P.burnDmg = dmg; P.burnT = dur; P.burnN = dur; P.burnTick = 1; } // un tic por segundo, durante 'dur' segundos
  else if (dmg > P.burnDmg) { P.burnDmg = dmg; P.burnT = dur; P.burnN = dur; P.burnTick = Math.min(P.burnTick, 1); }
  else if (dmg === P.burnDmg) { P.burnT = dur; P.burnN = dur; }
}
function burnPlayer(d) { // la quemadura ignora la defensa
  if (P.dead) return; d = Math.max(1, Math.round(d)); P.hp = Math.max(0, P.hp - d);
  addText(P.x, P.y - 22, '-' + d, '#ff9a3d', 1); redFlash = Math.max(redFlash, .1); sfx('burn'); checkPlayerDeath();
}
function updateBurn(dt) {
  if (!(P.burnT > 0)) return;
  if (P.dead || fireImmune()) { P.burnT = 0; P.burnN = 0; return; }
  P.burnT -= dt; P.burnTick -= dt;
  if (Math.random() < dt * 16) parts.push({ x: P.x + rand(-4, 4), y: P.y - 6, vx: rand(-6, 6), vy: rand(-30, -14), life: .35, max: .35, c: Math.random() < .5 ? '#ff7a1a' : '#ffd23f', s: 2, g: 0 });
  if (P.burnTick <= 0 && P.burnN > 0) { P.burnTick += 1; P.burnN--; burnPlayer(P.burnDmg); }
  if (P.burnN <= 0 && P.burnTick <= 0 || P.burnT <= -.5) P.burnT = Math.min(P.burnT, 0);
}
const inLava = (x, y) => !!(curMap.lava && curMap.lava.some(l => Math.hypot(x - l.x, y - l.y) < l.r - 3));
/* ---- Sprites ---- */
function makeVolcTile(seed) {
  const r = mulberry32(seed);
  return mk(32, 32, g => {
    px(g, 0, 0, 32, 32, '#2f2a30');
    for (let i = 0; i < 14; i++) px(g, (r() * 30) | 0, (r() * 30) | 0, 2 + ((r() * 5) | 0), 2 + ((r() * 3) | 0), ['#2a252b', '#38323a', '#332d34', '#262127'][(r() * 4) | 0]);
    for (let i = 0; i < 2; i++) { let x = (r() * 28) | 0, y = (r() * 26) | 0; for (let k = 0; k < 7; k++) { px(g, x, y, 1, 1, k & 1 ? '#8a2a12' : '#c2410f'); if (r() < .5) x++; y++; if (x > 31 || y > 31) break; } }
    for (let i = 0; i < 3; i++) px(g, (r() * 30) | 0, (r() * 30) | 0, 1, 1, '#ff7a1a');
  });
}
const volcTiles = [makeVolcTile(101), makeVolcTile(102), makeVolcTile(103)];
SPR.vrock = [0, 1].map(k => mk(24, 20, g => {
  const w = [18, 22][k], h = [14, 16][k], x0 = (24 - w) >> 1;
  px(g, x0, 20 - h, w, h, '#2b262d'); px(g, x0 + 1, 20 - h - 2, w - 3, 3, '#3d363f'); px(g, x0 + 2, 20 - h - 3, w - 6, 2, '#4a4350');
  px(g, x0, 20 - 3, w, 3, '#1c181e'); px(g, x0 + 3, 20 - h + 3, 1, h - 6, '#c2410f'); px(g, x0 + 4, 20 - h + 6, 2, 1, '#ff7a1a'); px(g, x0 + w - 5, 20 - h + 4, 1, 5, '#8a2a12');
}));
SPR.volcano = mk(112, 100, g => { // volcán: cono oscuro con cráter y ríos de lava
  for (let y = 0; y < 90; y++) { const hw = 10 + Math.round(y * .55), cx = 56; px(g, cx - hw, 8 + y, hw * 2, 1, y < 12 ? '#4a4350' : '#2f2a32'); px(g, cx - hw, 8 + y, 3, 1, '#3d363f'); px(g, cx + hw - 4, 8 + y, 4, 1, '#1f1b22'); }
  px(g, 42, 6, 28, 6, '#1f1b22'); px(g, 44, 7, 24, 4, '#ff6a1a'); px(g, 47, 8, 18, 2, '#ffd23f'); px(g, 40, 10, 4, 2, '#4a4350'); px(g, 68, 10, 4, 2, '#4a4350');
  for (const [x, y0, l] of [[52, 12, 40], [60, 12, 56], [46, 14, 30], [66, 14, 46]]) for (let k = 0; k < l; k++) { px(g, x + ((k / 9) | 0) * (x < 56 ? -1 : 1) + ((k * 3) % 2), y0 + k, 2, 1, k % 5 ? '#c2330f' : '#ff7a1a'); }
  px(g, 30, 82, 52, 8, '#1f1b22'); px(g, 20, 88, 72, 8, '#2f2a32'); px(g, 12, 94, 88, 6, '#2a252b');
  ctx.globalAlpha = 1;
});
function drawVolcanoGround() { // zona de roca y ceniza en la esquina inferior derecha del bosque
  const cx = Math.round(cam.x), cy = Math.round(cam.y); if (cx + V < 1340 || cy + V < 1340) return;
  const hs = (x, y) => (((x * 73856093) ^ (y * 19349663)) >>> 0) % 11;
  for (let y = Math.max(1340, Math.floor(cy / 8) * 8); y < Math.min(1600, cy + V + 8); y += 8) for (let x = Math.max(1340, Math.floor(cx / 8) * 8); x < Math.min(1600, cx + V + 8); x += 8) {
    const d = Math.hypot(x - 1600, y - 1600), edge = 250 + (hs(x >> 4, y >> 4) - 5) * 8; if (d > edge) continue;
    const h = hs(x, y); rect(x, y, 8, 8, d > edge - 14 ? (h < 6 ? '#4a4044' : '#3a3338') : ['#2f2a30', '#38323a', '#332d34', '#2a252b', '#3d363f'][h % 5]);
    if (h === 9 && d < edge - 14) { rect(x + 2, y + 3, 3, 1, '#c2410f'); rect(x + 4, y + 4, 1, 2, '#8a2a12'); }
  }
  ctx.globalAlpha = .12 + .04 * Math.sin(gt * 3); circ(ctx, 1490, 1452, 40, '#ff7a1a'); ctx.globalAlpha = 1;
}
function drawVolcanoFloor() { // suelo del volcán: lava animada, escaleras y cadáver del jefe
  const m = curMap, cx = Math.round(cam.x), cy = Math.round(cam.y);
  for (const l of m.lava) {
    if (l.x + l.r < cx - 4 || l.x - l.r > cx + V + 4 || l.y + l.r < cy - 4 || l.y - l.r > cy + V + 4) continue;
    circ(ctx, l.x, l.y, l.r, '#3d0c06'); circ(ctx, l.x, l.y, l.r - 3, '#a82a0c'); circ(ctx, l.x, l.y, l.r - 7, '#e8501a');
    for (let k = 0; k < 3; k++) { const a = gt * .7 + k * 2.1 + l.x, rr = (l.r - 10) * (.3 + .5 * ((Math.sin(gt + k + l.y) + 1) / 2)); circ(ctx, Math.round(l.x + Math.cos(a) * rr * .8), Math.round(l.y + Math.sin(a) * rr * .8), 4, '#ffb347'); }
    ctx.globalAlpha = .10; circ(ctx, l.x, l.y, l.r + 14, '#ff7a1a'); ctx.globalAlpha = 1;
  }
  if (vol.corpse) { const c = vol.corpse; rect(c.x - 22, c.y - 6, 44, 10, '#2b262d'); rect(c.x - 18, c.y - 12, 36, 8, '#3d363f'); rect(c.x - 8, c.y - 16, 16, 6, '#4a4350'); rect(c.x - 14, c.y - 9, 2, 6, '#c2410f'); rect(c.x + 6, c.y - 5, 2, 5, '#8a2a12'); rect(c.x - 4, c.y - 8, 8, 2, '#ff7a1a'); rect(c.x - 26, c.y - 2, 8, 6, '#2b262d'); rect(c.x + 18, c.y - 3, 9, 7, '#2b262d'); if (Math.floor(gt * 2) & 1) rect(c.x - 2, c.y - 18, 2, 2, '#ff9a3d'); }
}
function drawVolcDoor(t) { // puerta superior: se abre al limpiar el piso
  const x = Math.round(t.x), y = Math.round(t.y);
  rect(x - 20, y - 30, 40, 34, '#2f2a32'); rect(x - 20, y - 30, 40, 3, '#4a4350'); rect(x - 20, y - 30, 3, 34, '#1f1b22');
  if (vol.doorOn) { rect(x - 13, y - 24, 26, 28, '#0d0a0a'); rect(x - 11, y - 18, 22, 22, '#ff6a1a'); rect(x - 7, y - 14, 14, 18, '#ffd23f'); ctx.globalAlpha = .18; circ(ctx, x, y - 6, 34, '#ff7a1a'); ctx.globalAlpha = 1; }
  else { rect(x - 13, y - 24, 26, 28, '#1a1418'); for (let i = 0; i < 3; i++) rect(x - 10 + i * 9, y - 22, 3, 26, '#4a4350'); rect(x - 13, y - 12, 26, 3, '#4a4350'); rect(x - 2, y - 14, 4, 6, '#c2410f'); }
}
function drawVolcStairs(t) { if (!(vol.floor === 5 && titanDead)) return; const x = Math.round(t.x), y = Math.round(t.y); rect(x - 18, y - 4, 36, 6, '#4a4350'); rect(x - 14, y - 8, 28, 5, '#3d363f'); rect(x - 10, y - 12, 20, 5, '#2f2a32'); rect(x - 6, y - 16, 12, 5, '#1f1b22'); rect(x - 18, y - 4, 36, 1, '#6a6070'); }
function buildVolcanoFloor(floor, seed) {
  const r = mulberry32(seed), m = newMap(640, 640, [24, 616, 56, 616], volcTiles); m.lava = []; MAPS.volcano = m; useMap(m);
  for (let x = 12; x < 640; x += 22) { addObs(x, 40, { spr: SPR.vrock[(x / 22 | 0) & 1], ox: 12, oy: 17, r: 11, struct: true, sw: 20 }); if (x < 290 || x > 350) addObs(x, 636, { spr: SPR.vrock[(x / 22 | 0) & 1], ox: 12, oy: 17, r: 11, struct: true, sw: 20 }); }
  for (let y = 62; y < 636; y += 22) { addObs(10, y, { spr: SPR.vrock[(y / 22 | 0) & 1], ox: 12, oy: 17, r: 11, struct: true, sw: 20 }); addObs(630, y, { spr: SPR.vrock[(y / 22 | 0) & 1], ox: 12, oy: 17, r: 11, struct: true, sw: 20 }); }
  const avoid = [{ x: 320, y: 590, r: 70 }, { x: 320, y: 80, r: 60 }]; if (floor === 5) for (const c of [[70, 110], [570, 110], [70, 570], [570, 570], [320, 320]]) avoid.push({ x: c[0], y: c[1], r: 60 });
  for (let n = 0, tries = 0; n < (floor === 5 ? 8 : 22) && tries < 600; tries++) { const x = 60 + r() * 520, y = 90 + r() * 470; if (avoid.some(a => Math.hypot(x - a.x, y - a.y) < a.r) || treeNear(x, y, 34)) continue; addObs(x, y, { spr: SPR.vrock[(r() * 2) | 0], ox: 12, oy: 17, r: 8, struct: true, sw: 18 }); n++; }
  for (let n = 0, tries = 0; n < (floor === 5 ? 6 : 5 + floor) && tries < 600; tries++) { const rad = 22 + ((r() * 18) | 0), x = 70 + r() * 500, y = 100 + r() * 450; if (avoid.some(a => Math.hypot(x - a.x, y - a.y) < a.r + rad * .5) || treeNear(x, y, rad + 10) || m.lava.some(l => Math.hypot(x - l.x, y - l.y) < l.r + rad + 12)) continue; m.lava.push({ x, y, r: rad }); n++; }
  const DT = [12, 12, 13, 14]; for (let i = 0; i < 200; i++) m.decor.push({ x: 30 + ((r() * 580) | 0), y: 60 + ((r() * 550) | 0), t: DT[(r() * DT.length) | 0] });
  m.floor.push({ x: 0, y: 0, draw: drawVolcanoFloor });
  addObs(320, 62, { draw: drawVolcDoor, r: .5, struct: true, sw: 30 }); for (const dx of [-22, 22]) addObs(320 + dx, 56, { r: 8, struct: true, noDraw: true });
  addObs(320, 606, { draw: drawVolcStairs, r: .5, struct: true, sw: 30 });
  if (floor < 5) m.inter.push({ id: 'vDown', x: 320, y: 78, r: 30, cond: () => vol.doorOn, fn: () => goVolDown() });
  m.inter.push({ id: 'vUp', x: 320, y: 592, r: 30, cond: () => vol.floor === 5 && titanDead, fn: () => exitVolcano() });
  return m;
}
function spawnVolcanoFloor() {
  const f = vol.floor, place = (type, minD) => { for (let i = 0; i < 120; i++) { const x = 50 + Math.random() * 540, y = 80 + Math.random() * 470; if (Math.hypot(x - P.x, y - P.y) < (minD || 170) || treeNear(x, y, 18) || inLava(x, y) || boars.some(b => Math.hypot(b.x - x, b.y - y) < 40)) continue; boars.push(newBoar(x, y, type)); return true; } boars.push(newBoar(320 + rand(-60, 60), 300, type)); return false; };
  const N = ([[3, 2, 0], [5, 3, 0], [5, 4, 1], [6, 6, 2]][f - 1] || []).map(n => Math.round(n * 1.5));
  if (N) { for (let i = 0; i < N[0]; i++) place('meteor'); for (let i = 0; i < N[1]; i++) place('fireel'); for (let i = 0; i < N[2]; i++) place('obsgolem'); }
  vol.spawned = true;
  if (f === 5) { if (titanDead) { vol.corpse = { x: 320, y: 170 }; vol.cleared = true; } else { const t = newBoar(320, 170, 'titan'); boars.push(t); } }
}
function startVolcano() { sfx('cave'); fadeTo(() => enterZone('volcano', 320, 570, { floor: 1, seed: (Math.random() * 1e9) | 0 })); }
function goVolDown() { sfx('stairs'); fadeTo(() => enterZone('volcano', 320, 570, { floor: vol.floor + 1, seed: (Math.random() * 1e9) | 0 })); }
function exitVolcano() { sfx('stairs'); fadeTo(() => enterZone('forest', 1490, 1528)); }
function askVolcano() {
  if (paused) return;
  if (P.lvl < 15) { toast('Necesitas el nivel 15 para entrar al volcán'); sfx('deny'); return; }
  descNext = startVolcano; descTitle = '¿Quieres guardar la partida antes de entrar?'; ovOrigin = 'forest'; openOverlay(descTitle, '', 'x'); showView('desc');
}
function updateVolcano(dt) {
  if (curZone !== 'volcano') return;
  if (!P.dead && inLava(P.x, P.y)) applyBurn(5, 3);
  if (vol.spawned && !vol.cleared && enemiesAlive() === 0 && (vol.floor < 5 || titanDead)) { vol.cleared = true; if (vol.floor < 5) { vol.doorOn = true; sfx('unlock'); toast('La puerta de bajada se ha abierto'); } }
}
/* ---- Ondas, explosiones y proyectiles de fuego ---- */
function boom(x, y, R, col) { fireFx.push({ x, y, t: 0, life: .45, R, col: col || '#ff7a1a' }); sfxAt('slam', x, y); shake = Math.max(shake, 3); for (let i = 0; i < 10; i++) parts.push({ x, y: y - 4, vx: rand(-90, 90), vy: rand(-90, 20), life: .5, max: .5, c: Math.random() < .5 ? '#ff7a1a' : '#ffd23f', s: 2, g: 120 }); }
function updateFireFx(dt) {
  for (const f of fireFx) f.t += dt; fireFx = fireFx.filter(f => f.t < f.life);
  for (const w of fireWaves) {
    w.t += dt; const R = w.R * Math.min(1, w.t / .3);
    if (!w.hit && !P.dead && P.inv <= 0 && Math.hypot(P.x - w.x, P.y - 8 - w.y) <= R + 4) { w.hit = true; hurtPlayer(w.dmg, w.x, w.y, 300); applyBurn(w.burn, 3); }
  }
  fireWaves = fireWaves.filter(w => w.t < .5); if (flashWhite > 0) flashWhite = Math.max(0, flashWhite - dt);
}
function drawFireFx() {
  for (const f of fireFx) { const k = f.t / f.life, R = f.R * Math.min(1, k * 2.2); ctx.globalAlpha = (1 - k) * .55; circ(ctx, Math.round(f.x), Math.round(f.y), Math.round(R), f.col); ctx.globalAlpha = (1 - k) * .8; circ(ctx, Math.round(f.x), Math.round(f.y), Math.round(R * .55), '#ffd23f'); ctx.globalAlpha = 1; }
  for (const w of fireWaves) { const R = w.R * Math.min(1, w.t / .3), a = clamp(1 - w.t / .5, 0, 1); ringPts(w.x, w.y, R, '#ff7a1a', a, 3); ringPts(w.x, w.y, Math.max(2, R - 5), '#ffd23f', a * .8, 2); }
}
/* ---- Meteorito: se lanza contra el jugador y explota (siempre puede herirlo) ---- */
function meteorBlast(b) { // explosión: onda de fuego de 38 px, 25 de daño y quemadura 10/s (siempre puede herir al jugador)
  boom(b.x, b.y, 38);
  if (!P.dead && Math.hypot(P.x - b.x, P.y - 8 - b.y) <= 42) { hurtPlayer(b.fromTitan ? 21 : 25, b.x, b.y, 260); applyBurn(b.fromTitan ? 8 : 10, 3); }
}
function explodeMeteor(b) { meteorBlast(b); b.noXp = true; b.suicide = true; b.hp = 0; checkDeath(b); }
function updateMeteor(b, dt) {
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil;
  if (b.state === 'wander') { b.timer -= dt; if (b.timer <= 0) { b.walking = !b.walking; b.timer = rand(1, 2); b.wAng = Math.random() * TAU; } if (b.walking) { b.face = b.wAng; if (moveEnt(b, Math.cos(b.wAng) * 20 * dt, Math.sin(b.wAng) * 20 * dt, b.r)) b.wAng += Math.PI; } if (!calm && d < 230) b.state = 'dive'; }
  else if (b.state === 'dive') { b.face = toP; if (calm) { b.state = 'wander'; return; } if (d <= 15) { explodeMeteor(b); return; } moveEnt(b, Math.cos(toP) * 125 * dt, Math.sin(toP) * 125 * dt, b.r); }
  else { b.timer -= dt; if (b.timer <= 0) b.state = 'dive'; }
}
function drawMeteor(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y) - 4 + Math.round(Math.sin(gt * 6 + b.x) * 1), pr = b.prime > 0 && (Math.floor(gt * 20) & 1);
  ctx.globalAlpha = .25; circ(ctx, ox, oy, 9, '#ff7a1a'); ctx.globalAlpha = 1;
  rect(ox - 4, oy - 4, 8, 8, pr ? '#ffffff' : '#3d363f'); rect(ox - 3, oy - 5, 6, 10, pr ? '#ffd23f' : '#4a4350'); rect(ox - 2, oy - 3, 2, 2, '#ff7a1a'); rect(ox + 1, oy + 1, 2, 2, '#c2410f'); rect(ox - 1, oy - 6 - (Math.floor(gt * 10) & 1), 2, 2, '#ffd23f');
}
/* ---- Elemental de Fuego: proyectiles de lava (20) y Dash (30) ---- */
function updateFireEl(b, dt) {
  if (!b.init) { b.init = true; b.cd = rand(1, 2); b.dashCd = rand(2, 4); }
  b.cd -= dt; b.dashCd -= dt;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil;
  switch (b.state) {
    case 'wander': b.timer -= dt; if (b.timer <= 0) { b.walking = !b.walking; b.timer = rand(1, 2.5); b.wAng = Math.random() * TAU; } if (b.walking) { b.face = b.wAng; if (moveEnt(b, Math.cos(b.wAng) * 20 * dt, Math.sin(b.wAng) * 20 * dt, b.r)) b.wAng += Math.PI; } if (!calm && d < 260) b.state = 'fight'; break;
    case 'fight': {
      turnFace(b, toP, 3.5, dt); if (calm || d > 400) { b.state = 'wander'; break; }
      const mv = d < 80 ? -1 : d > 150 ? 1 : 0; if (mv) moveEnt(b, Math.cos(toP) * mv * 58 * dt, Math.sin(toP) * mv * 58 * dt, b.r);
      const sd = Math.sin(b.t * .8) > 0 ? 1 : -1; moveEnt(b, Math.cos(toP + Math.PI / 2) * sd * 24 * dt, Math.sin(toP + Math.PI / 2) * sd * 24 * dt, b.r);
      if (b.dashCd <= 0 && d < 170 && d > 50) { b.state = 'dashWind'; b.timer = .4; sfxAt('alert', b.x, b.y); }
      else if (b.cd <= 0 && d < 300 && !blocked(b.x, b.y - 4, P.x, P.y - 4)) { b.state = 'shootWind'; b.timer = .3; sfxAt('vcast', b.x, b.y); }
      break;
    }
    case 'shootWind': b.timer -= dt; turnFace(b, toP, 6, dt); if (b.timer <= 0) { const a = Math.atan2(P.y - 6 - (b.y - 8), P.x - b.x); projs.push({ kind: 'lava', x: b.x, y: b.y - 8, vx: Math.cos(a) * 150, vy: Math.sin(a) * 150, life: 3, sx: b.x, sy: b.y, dmg: 20, burn: 10 }); b.cd = 2.2; b.state = 'fight'; } break;
    case 'dashWind': b.timer -= dt; turnFace(b, toP, 6, dt); b.dAng = toP; if (b.timer <= 0) { b.state = 'dash'; b.lt = 0; b.hitDone = false; sfxAt('dash', b.x, b.y); } break;
    case 'dash':
      b.lt += dt; b.face = b.dAng; moveEnt(b, Math.cos(b.dAng) * 280 * dt, Math.sin(b.dAng) * 280 * dt, b.r);
      if (Math.random() < .7) parts.push({ x: b.x, y: b.y - 6, vx: 0, vy: -10, life: .25, max: .25, c: '#ff7a1a', s: 2, g: 0 });
      if (!b.hitDone && !P.dead && P.inv <= 0 && Math.hypot(P.x - b.x, P.y - b.y) < 15) { b.hitDone = true; hurtPlayer(30, b.x, b.y, 260); applyBurn(10, 3); }
      if (b.lt >= .28) { b.state = 'recover'; b.timer = .7; b.dashCd = 4.5; }
      break;
    case 'recover': case 'stagger': b.timer -= dt; if (b.timer <= 0) b.state = (d < 400 && !calm) ? 'fight' : 'wander'; break;
  }
}
function drawFireEl(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y), fl = Math.floor(gt * 10 + b.x) & 3, wind = b.state === 'shootWind' || b.state === 'dashWind';
  ctx.globalAlpha = .22 + (wind ? .15 : 0); circ(ctx, ox, oy - 10, 14, '#ff7a1a'); ctx.globalAlpha = 1;
  rect(ox - 5, oy - 4, 10, 4, '#a82a0c'); rect(ox - 6, oy - 12, 12, 9, '#e8501a'); rect(ox - 4, oy - 16 - (fl & 1), 8, 6, '#ff7a1a'); rect(ox - 2, oy - 20 - (fl > 1 ? 1 : 0), 4, 5, '#ffb347'); rect(ox - 1, oy - 23 - (fl & 1), 2, 4, '#ffd23f');
  rect(ox - 8, oy - 10 + (fl & 1), 3, 6, '#c2330f'); rect(ox + 5, oy - 10 + ((fl >> 1) & 1), 3, 6, '#c2330f'); rect(ox - 3, oy - 11, 2, 2, '#111111'); rect(ox + 1, oy - 11, 2, 2, '#111111'); rect(ox - 3, oy - 11, 1, 1, '#ffffff'); rect(ox + 1, oy - 11, 1, 1, '#ffffff');
}
/* ---- Gólem de Obsidiana: +5 DEF; ondas de choque (50 + quemadura 15/s) ---- */
function updateObsGolem(b, dt) {
  if (!b.init) { b.init = true; b.cd = 1.2; b.mcd = 0; }
  b.cd -= dt; b.mcd -= dt;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil;
  switch (b.state) {
    case 'wander': b.timer -= dt; if (b.timer <= 0) { b.walking = !b.walking; b.timer = rand(1.5, 3); b.wAng = Math.random() * TAU; } if (b.walking) { b.face = b.wAng; if (moveEnt(b, Math.cos(b.wAng) * 14 * dt, Math.sin(b.wAng) * 14 * dt, b.r)) b.wAng += Math.PI; } if (!calm && d < 240) b.state = 'chase'; break;
    case 'chase':
      turnFace(b, toP, 2.2, dt); if (calm || d > 380) { b.state = 'wander'; break; }
      if (d < 34 && b.mcd <= 0) { b.state = 'smashWind'; b.timer = .5; sfxAt('golemRise', b.x, b.y); break; } // si te acercas mucho, te golpea
      if (d < 78 && b.cd <= 0) { b.state = 'windup'; b.timer = .9; sfxAt('golemRise', b.x, b.y); break; }
      if (d > 30) moveEnt(b, Math.cos(toP) * 38 * dt, Math.sin(toP) * 38 * dt, b.r);
      break;
    case 'windup': b.timer -= dt; if (b.timer <= 0) { fireWaves.push({ x: b.x, y: b.y, t: 0, R: 66, dmg: 50, burn: 15 }); boom(b.x, b.y, 22, '#8a2a12'); b.state = 'recover'; b.timer = 1.3; b.cd = 2.4; } break;
    case 'smashWind':
      b.timer -= dt; turnFace(b, toP, 5, dt);
      if (b.timer <= 0) { boom(b.x + Math.cos(b.face) * 16, b.y + Math.sin(b.face) * 16, 18, '#8a2a12'); if (!P.dead && P.inv <= 0 && Math.hypot(P.x - b.x, P.y - b.y) < 46) { hurtPlayer(32, b.x, b.y, 380); applyBurn(8, 3); } b.state = 'recover'; b.timer = .9; b.mcd = 2; }
      break;
    case 'recover': case 'stagger': b.timer -= dt; if (b.timer <= 0) b.state = (d < 380 && !calm) ? 'chase' : 'wander'; break;
  }
}
function drawObsGolem(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y), wd = b.state === 'windup' || b.state === 'smashWind', fr = Math.floor(b.t * 3) & 1;
  const O = '#26212a', OL = '#4a4252', OD = '#16121a', LV = wd ? '#ffd23f' : '#c2410f';
  rect(ox - 11, oy - 4, 9, 4 - fr * 0, OD); rect(ox + 2, oy - 4, 9, 4, OD);
  rect(ox - 12, oy - 22, 24, 19, O); rect(ox - 12, oy - 22, 24, 3, OL); rect(ox - 12, oy - 22, 3, 19, OL); rect(ox + 9, oy - 20, 3, 17, OD);
  rect(ox - 8, oy - 31, 16, 10, O); rect(ox - 8, oy - 31, 16, 2, OL); rect(ox - 5, oy - 27, 3, 2, LV); rect(ox + 2, oy - 27, 3, 2, LV);
  rect(ox - 17, oy - 21 + (wd ? -6 : 0), 6, 14, O); rect(ox + 11, oy - 21 + (wd ? -6 : 0), 6, 14, O); rect(ox - 17, oy - 9, 6, 4, OD); rect(ox + 11, oy - 9, 6, 4, OD);
  rect(ox - 2, oy - 20, 2, 12, LV); rect(ox - 8, oy - 14, 5, 1, LV); rect(ox + 4, oy - 12, 4, 1, LV); rect(ox - 4, oy - 8, 1, 4, '#8a2a12');
  if (wd) { ctx.globalAlpha = .3; circ(ctx, ox, oy - 14, 20, '#ff7a1a'); ctx.globalAlpha = 1; }
}
/* ---- Cristales de la fase 3 ---- */
function drawCrystal(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y), p = (Math.sin(gt * 5 + b.x) + 1) / 2;
  ctx.globalAlpha = .25 + .2 * p; circ(ctx, ox, oy - 12, 16, '#ff4ad8'); ctx.globalAlpha = 1;
  rect(ox - 4, oy - 4, 8, 4, '#4a1a5a'); rect(ox - 5, oy - 14, 10, 11, '#c13ad8'); rect(ox - 3, oy - 20, 6, 7, '#e66aff'); rect(ox - 1, oy - 24, 2, 5, '#ffb3ff'); rect(ox - 4, oy - 12, 2, 7, '#ffd8ff'); rect(ox + 2, oy - 10, 2, 6, '#8a1fa8');
}

/* ---- Titán de Magma (jefe del piso 5) ---- */
const RAIN_R = 98; // radio de cada meteoro de la lluvia (28 +250%)
const TITAN_CORNERS = [[70, 110], [570, 110], [70, 570], [570, 570]];
function titanMarks(b) { const out = []; for (let i = 0; i < 4; i++) { const a = Math.random() * TAU, d = i === 0 ? 0 : 25 + Math.random() * 55; out.push({ x: clamp(P.x + Math.cos(a) * d, MINX + 12, MAXX - 12), y: clamp(P.y + Math.sin(a) * d, MINY + 12, MAXY - 12) }); } return out; }
function updateTitan(b, dt) {
  if (!b.init) { b.init = true; b.cd = 1.6; b.alt = 0; b.p3 = 0; b.state = 'wander'; }
  b.cd -= dt;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil, hp = b.hp / b.max;
  if (b.p3 === 0 && hp < .2 && !b.dying) { b.p3 = 1; b.state = 'p3jump'; b.timer = 1.1; b.sx = b.x; b.sy = b.y; b.immune = true; projs = []; sfxAt('golemRise', b.x, b.y); toast('¡El Titán se lanza al centro de la sala!'); }
  const phase = b.p3 === 0 ? (hp < .5 ? 2 : 1) : 3;
  switch (b.state) {
    case 'wander': turnFace(b, toP, 1.5, dt); if (!calm && d < 340) { b.state = 'idle'; b.cd = 1.2; } break;
    case 'idle':
      turnFace(b, toP, 2.4, dt);
      if (b.shield) { if (b.summons && b.summons.every(s => s.dying || !boars.includes(s))) { b.shield = false; b.immune = false; b.cd = 1.4; boom(b.x, b.y - 10, 50, '#8a4fc7'); toast('¡El escudo de obsidiana se ha roto!'); } break; }
      if (d > 44) moveEnt(b, Math.cos(toP) * 40 * dt, Math.sin(toP) * 40 * dt, b.r);
      if (b.cd <= 0 && !calm) {
        b.alt++;
        const pick = phase === 1 ? (b.alt % 2 ? 'punch' : 'rain') : (() => { const q = Math.random(); return q < .35 ? 'erupt' : q < .75 ? 'rain' : 'punch'; })();
        if (pick === 'punch' && d < 260) { b.state = 'punchDash'; b.lt = 0; b.lAng = toP; }
        else if (pick === 'erupt') { b.state = 'eruptWind'; b.timer = .6; sfxAt('vcast', b.x, b.y); }
        else { b.state = 'rainWind'; b.timer = phase === 1 ? 1 : .6; b.marks = titanMarks(b); sfxAt('alert', b.x, b.y); }
      }
      break;
    case 'punchDash': // puñetazo de lava sin telegrafía: se lanza contra el jugador como un dash
      b.lt += dt; b.face = b.lAng; moveEnt(b, Math.cos(b.lAng) * 300 * dt, Math.sin(b.lAng) * 300 * dt, b.r);
      if (Math.random() < .8) parts.push({ x: b.x, y: b.y - 6, vx: 0, vy: -10, life: .25, max: .25, c: '#ff7a1a', s: 3, g: 0 });
      if (d < 34 || b.lt > .4) { boom(b.x + Math.cos(b.lAng) * 18, b.y + Math.sin(b.lAng) * 18, 20); if (!P.dead && P.inv <= 0 && Math.hypot(P.x - b.x, P.y - b.y) < 40) { hurtPlayer(24, b.x, b.y, 560); applyBurn(12, 3); } b.state = 'recover'; b.timer = .9; b.cd = phase === 1 ? 2.6 : 2; }
      break;
    case 'rainWind': // lluvia de meteoros: telegrafía 1 s (0.6 s desde la fase 2)
      b.timer -= dt; turnFace(b, toP, 2, dt);
      if (b.timer <= 0) {
        for (const m of b.marks) { boom(m.x, m.y, RAIN_R); if (!P.dead && P.inv <= 0 && Math.hypot(P.x - m.x, P.y - 6 - m.y) <= RAIN_R + 4) { hurtPlayer(32, m.x, m.y, 260); applyBurn(16, 3); }
          if (phase >= 2) { const mt = newBoar(m.x, m.y, 'meteor'); mt.state = 'dive'; mt.fromTitan = true; boars.push(mt); } } // en cada punto de impacto aparece un meteorito
        b.marks = null; b.state = 'recover'; b.timer = .7; b.cd = phase === 1 ? 3.2 : 2.2;
      }
      break;
    case 'eruptWind': // erupción: bola de fuego que atraviesa las rocas
      b.timer -= dt; turnFace(b, toP, 4, dt);
      if (b.timer <= 0) { const a = Math.atan2(P.y - 6 - (b.y - 14), P.x - b.x); projs.push({ kind: 'eruption', x: b.x, y: b.y - 14, vx: Math.cos(a) * 170, vy: Math.sin(a) * 170, life: 3.2, sx: b.x, sy: b.y, dmg: 40, burn: 8 }); sfxAt('bwave', b.x, b.y); b.state = 'recover'; b.timer = .6; b.cd = 2.6; }
      break;
    case 'recover': case 'stagger': b.timer -= dt; if (b.timer <= 0) b.state = 'idle'; break;
    case 'p3jump': {
      b.timer -= dt; const k = clamp(1 - b.timer / 1.1, 0, 1); b.x = b.sx + (320 - b.sx) * k; b.y = b.sy + (320 - b.sy) * k; b.z = Math.sin(k * Math.PI) * 26;
      if (b.timer <= 0) { b.z = 0; b.x = 320; b.y = 320; boom(320, 320, 60, '#ffd23f'); shake = 8; b.state = 'p3charge'; b.chargeT = 20;
        for (const c of TITAN_CORNERS) { const cr = newBoar(c[0], c[1], 'crystal'); cr.noXp = true; boars.push(cr); } toast('Destruye los cristales.'); }
      break;
    }
    case 'p3charge': {
      b.chargeT -= dt; b.face = Math.PI / 2; if (Math.random() < .6) parts.push({ x: b.x + rand(-14, 14), y: b.y - rand(8, 40), vx: 0, vy: -40, life: .5, max: .5, c: Math.random() < .5 ? '#ffd23f' : '#ff7a1a', s: 2, g: 0 });
      const left = boars.filter(c => c.type === 'crystal' && !c.dying).length;
      if (left === 0) { b.state = 'stun'; b.timer = 3; b.immune = false; boom(b.x, b.y - 10, 55, '#ff4ad8'); toast('¡Cristales destruidos! El Titán está aturdido'); }
      else if (b.chargeT <= 0) { flashWhite = 1.3; shake = 12; sfx('bwave'); if (!P.dead) { P.hp = 0; checkPlayerDeath(); } b.state = 'idle'; } // explosión cegadora: one shot
      break;
    }
    case 'stun':
      b.timer -= dt; if (b.timer <= 0) { // escudo irrompible de obsidiana + 4 elementales de fuego
        b.shield = true; b.immune = true; b.state = 'idle'; b.summons = [];
        for (let i = 0; i < 4; i++) { const a = i * Math.PI / 2 + Math.PI / 4, e = newBoar(clamp(b.x + Math.cos(a) * 90, 50, 590), clamp(b.y + Math.sin(a) * 90, 80, 560), 'fireel'); e.state = 'fight'; b.summons.push(e); boars.push(e); boom(e.x, e.y, 24, '#8a4fc7'); }
        toast('El Titán crea un escudo de obsidiana e invoca elementales');
      }
      break;
  }
}
function onTitanDead(b) {
  titanDead = true; vol.corpse = { x: b.x, y: b.y }; vol.cleared = true;
  if (upg.core < 1) { upg.core = 1; toast('Obtuviste el Núcleo de Magma (pestaña Mejoras)'); sfx('levelup'); }
  for (const e of boars) if (e !== b && !e.dying) { e.noXp = true; e.suicide = true; e.hp = 0; e.dying = true; e.dyingT = .55; dust(e.x, e.y, 6, '#ff7a1a'); }
  projs = []; fireWaves = []; shake = Math.max(shake, 10); setTrack('cave');
}
function drawTitan(b) {  const ox = Math.round(b.x), oy = Math.round(b.y) - Math.round(b.z || 0), hpf = b.hp / b.max, ch = b.state === 'p3charge', pn = b.state === 'punchDash', st = b.state === 'stun';
  const O = '#26212a', OL = '#4a4252', OD = '#16121a', LV = ch ? '#ffffff' : hpf < .5 ? '#ffd23f' : '#ff7a1a', LV2 = '#c2410f', fr = Math.floor(gt * 2) & 1;
  ctx.globalAlpha = .2 + (ch ? .25 * Math.sin(gt * 12) + .15 : 0); circ(ctx, ox, oy - 28, ch ? 46 : 34, '#ff7a1a'); ctx.globalAlpha = 1;
  rect(ox - 16, oy - 8, 13, 8, OD); rect(ox + 3, oy - 8, 13, 8, OD); rect(ox - 15, oy - 20, 11, 13, O); rect(ox + 4, oy - 20, 11, 13, O);
  rect(ox - 20, oy - 46, 40, 28, O); rect(ox - 20, oy - 46, 40, 4, OL); rect(ox - 20, oy - 46, 4, 28, OL); rect(ox + 15, oy - 44, 5, 26, OD);
  rect(ox - 10, oy - 56, 20, 12, O); rect(ox - 10, oy - 56, 20, 2, OL); rect(ox - 14, oy - 62, 4, 8, OD); rect(ox + 10, oy - 62, 4, 8, OD); rect(ox - 7, oy - 52, 4, 3, LV); rect(ox + 3, oy - 52, 4, 3, LV);
  rect(ox - 30, oy - 44 + (pn ? 8 : fr), 10, 24, O); rect(ox + 20, oy - 44 + (pn ? 8 : 1 - fr), 10, 24, O); rect(ox - 32, oy - 22 + (pn ? 8 : fr), 14, 11, OD); rect(ox + 18, oy - 22 + (pn ? 8 : 1 - fr), 14, 11, OD);
  rect(ox - 30, oy - 20 + (pn ? 8 : fr), 10, 2, LV); rect(ox + 20, oy - 20 + (pn ? 8 : 1 - fr), 10, 2, LV);
  rect(ox - 3, oy - 44, 3, 24, LV); rect(ox - 14, oy - 36, 8, 2, LV2); rect(ox + 5, oy - 30, 9, 2, LV); rect(ox - 12, oy - 28, 2, 8, LV2); rect(ox + 8, oy - 42, 2, 8, LV2); rect(ox - 8, oy - 24, 6, 2, LV);
  if (st) for (let i = 0; i < 3; i++) { const a = gt * 4 + i * 2.1; rect(Math.round(ox + Math.cos(a) * 14) - 1, oy - 66 + Math.round(Math.sin(a) * 3), 3, 3, '#ffd23f'); }
  if (b.shield) { ctx.globalAlpha = .4; circ(ctx, ox, oy - 30, 38, '#2a2438'); ctx.globalAlpha = .55; ringPts(ox, oy - 30, 38, '#8a7ab0', .8, 2); ringPts(ox, oy - 30, 34, '#4a4060', .6, 1); ctx.globalAlpha = 1; rect(ox - 20, oy - 52, 2, 14, '#c9b8ff'); rect(ox + 14, oy - 40, 2, 10, '#c9b8ff'); }
}

/* ---- Transiciones (fade) ---- */
function fadeTo(fn, hold) {
  if (fx.phase) return;
  fx.phase = 1; fx.t = 0; fx.fn = fn; fx.hold = hold || 0;
  clearJoy(); heldA = false; atkBuf = 0; dashBuf = 0;
}
function stepFx(dt) {
  if (!fx.phase) return;
  fx.t += dt;
  if (fx.phase === 1 && fx.t >= fx.dur) { const f = fx.fn; fx.fn = null; if (f) f(); fx.t = 0; fx.phase = fx.hold > 0 ? 3 : 2; }
  else if (fx.phase === 3 && fx.t >= fx.hold) { fx.t = 0; fx.phase = 2; }
  else if (fx.phase === 2 && fx.t >= fx.dur) fx.phase = 0;
}
function fxAlpha() { return fx.phase === 1 ? clamp(fx.t / fx.dur, 0, 1) : fx.phase === 3 ? 1 : fx.phase === 2 ? 1 - clamp(fx.t / fx.dur, 0, 1) : 0; }

function snapCam() {
  cam.x = clamp(P.x - V / 2, 0, Math.max(0, WW - V)); cam.y = clamp(P.y - 10 - V / 2, 0, Math.max(0, WH - V));
}
function enterZone(name, x, y, o) {
  o = o || {};
  if (curZone === 'forest') store.forest = { boars, items, spawnT, init: true };
  curZone = name;
  if (name === 'forest') { useMap(MAPS.forest); boars = store.forest.boars; items = store.forest.items; spawnT = store.forest.spawnT; }
  else if (name === 'cabin') { useMap(MAPS.cabin); boars = []; items = []; }
  else if (name === 'village') { useMap(MAPS.village); boars = []; items = []; }
  else if (name === 'house') { useMap(houseMap()); syncSmith(); syncAlchHouse(); boars = []; items = []; }
  else if (name === 'dungeon') {
    buildDungeonFloor(o.floor, o.seed, o.sub, o.kind); boars = []; items = [];
    dun = { floor: o.floor, seed: o.seed, cleared: false, doorOn: false, stairsOn: false, smith: null, corpse: null, ev: '', evT: 0, spawned: false, sub: !!o.sub, kind: o.kind || null, wl: 0, wlT: 1, airTick: 0, fisher: null };
    whirls = []; P.air = 10; P.pullT = 0; inkT = 0;
  }
  else if (name === 'swamp') { useMap(MAPS.swamp); boars = []; items = []; spawnT = 4; }
  else if (name === 'volcano') { buildVolcanoFloor(o.floor, o.seed); boars = []; items = []; vol = { floor: o.floor, seed: o.seed, cleared: false, doorOn: false, spawned: false, corpse: null }; fireFx = []; fireWaves = []; }
  else if (name === 'ruins') { useMap(MAPS.ruins); boars = []; items = []; spawnT = 4; blackWaves = []; }
  else if (name === 'library') { useMap(MAPS.library); boars = []; items = []; blackWaves = []; wizWarn = []; syncLibDoor(); }
  else if (name === 'rasgadura') { useMap(getRas()); boars = []; items = []; rasT = 4; if (o.spawn) spawnRas(); }
  else if (name === 'beach') { useMap(MAPS.beach); boars = []; items = []; if (o.spawn) spawnCrabs(); }
  else { buildCave(o.seed || ((Math.random() * 1e9) | 0)); boars = []; items = []; spawnT = 4; }
  P.x = x; P.y = y; P.vx = P.vy = P.kx = P.ky = 0; P.atkT = -1; P.dashT = 0; P.inv = 0;
  wobbling = []; smashes = []; shocks = []; projs = []; puddles = []; markState = null; thornT = 0; quakes = []; parts = []; texts = []; ghosts = []; combo.n = 0; combo.ent = null; resetZoneV12();
  curMap.touch.forEach(t => { t.armed = false; });
  if (MOUNT_NO.includes(name)) { if (P.mount) toast('Te bajas de la montura'); P.mount = null; }
  if (!P.mount) mountEnt = null; else mountEnt = null;
  if (pet) { pet.x = P.x - 10; pet.y = P.y + 6; }
  graceUntil = gt + CFG.grace; snapCam(); setTrack(name === 'dungeon' ? dunTrack() : ZT[name]); toast(ZN[name]);
  if (name === 'forest' && !store.forest.init) { store.forest.init = true; for (let i = 0; i < 3; i++) spawnEnemy('boar', false); }
  if (name === 'volcano') { spawnVolcanoFloor(); if (o.floor === 5 && !titanDead) setTrack('boss'); }
  if (name === 'ruins' && o.spawn) { for (let i = 0; i < 2; i++) spawnRatPack(220, false); }
  if (name === 'swamp' && o.spawn) { for (let i = 0; i < 4; i++) spawnSwamp('frog', 260); for (let i = 0; i < 2; i++) spawnPack(260); } // repartidos por todo el mapa
  if (name === 'cave' && o.spawn) { for (let i = 0; i < 3; i++) spawnEnemy('bat', false); spawnEnemy('golem', false); }
  if (name === 'library') { P.inv = .5; if (!wizDead) { boars.push(newBoar(180, 112, 'wizard')); setTrack('boss'); } }
  if (name === 'dungeon') { P.inv = .3; toast((o.sub ? 'Ruinas Submarinas' : o.kind === 'desert' ? 'Ruinas del Oasis' : o.kind === 'snow' ? 'El Iglú' : 'Mazmorra') + ' · Piso ' + o.floor); if (o.fresh) spawnFloor(); }
}
function sleep() { sfx('bed'); fadeTo(() => { P.hp = P.max; P.hurtT = 0; if (isNight()) { dayT = 540; toast('Has dormido hasta el amanecer: vida restaurada'); } else toast('Has descansado: vida restaurada'); }, .5); } // de noche, dormir salta al amanecer
function leaveCabin() { sfx('door'); fadeTo(() => enterZone('forest', 800, 794)); }
function enterCabin() { sfx('door'); fadeTo(() => enterZone('cabin', 120, 196)); }
function enterCave() { sfx('cave'); fadeTo(() => enterZone('cave', 350, 588, { spawn: true })); }
function exitCave() { sfx('stairs'); fadeTo(() => enterZone('forest', 1320, 540)); }

/* ---- Interacciones y disparadores por contacto ---- */
function updateInteract() {
  nearInter = null;
  if (P.dead || fx.phase) return;
  let bd = 1e9;
  for (const it of curMap.inter) { if (it.cond && !it.cond()) continue; const d = Math.hypot(P.x - it.x, P.y - it.y); if (d <= it.r && d < bd) { bd = d; nearInter = it; } }
  if (mountEnt && !P.mount && mountEnt.state === 'ready') { const dm = Math.hypot(P.x - mountEnt.x, P.y - mountEnt.y); if (dm <= 24 && dm < bd) { bd = dm; nearInter = MOUNT_INT; MOUNT_INT.x = mountEnt.x; MOUNT_INT.y = mountEnt.y; } }
  for (const t of curMap.touch) {
    const d = Math.hypot(P.x - t.x, P.y - t.y);
    if (!t.armed) { if (d > t.r + 12) t.armed = true; }
    else if (d < t.r) { if (t.noDash && P.dashT > 0) continue; t.armed = false; t.fn(); break; }
  }
}
function drawChestGlow() {
  if (curZone !== 'cabin' || chestOpened) return;
  const p = .5 + .5 * Math.sin(gt * 3);
  ctx.globalAlpha = .1 + .1 * p; circ(ctx, 196, 86, 17, '#ffd23f');
  ctx.globalAlpha = .12 + .12 * p; circ(ctx, 196, 86, 10, '#fff2a8');
  for (let i = 0; i < 5; i++) {
    const ph = (gt * .7 + i * .2) % 1; ctx.globalAlpha = 1 - ph;
    rect(196 + Math.sin(i * 2.4 + gt) * 11, 84 - ph * 28, i % 2 ? 2 : 1, i % 2 ? 2 : 1, i % 2 ? '#ffd23f' : '#ffffff');
  }
  ctx.globalAlpha = 1;
}
function drawPrompt() {
  if (!nearInter || fx.phase || P.dead) return;
  const x = Math.round(nearInter.x), y = Math.round(nearInter.y - 28 - (Math.floor(gt * 3) & 1));
  rect(x - 8, y - 8, 16, 16, '#0e0a08'); rect(x - 7, y - 7, 14, 14, '#ff7a45'); rect(x - 7, y - 7, 14, 2, '#ffa985');
  drawText('A', x, y, 2, '#ffffff');
}

/* ---- Aparición de enemigos (siempre fuera de la vista) ---- */
function alive(type) { let n = 0; for (const b of boars) if (!b.dying && b.type === type) n++; return n; }
function spawnEnemy(type, far) {
  for (let i = 0; i < 90; i++) {
    const a = Math.random() * TAU, d = i < 50 ? (far ? rand(240, 360) : rand(190, 270)) : rand(185, 230);
    const x = P.x + Math.cos(a) * d, y = P.y + Math.sin(a) * d;
    if (x < MINX + 20 || x > MAXX - 20 || y < MINY + 20 || y > MAXY - 20) continue;
    if (type !== 'bat' && treeNear(x, y, 20)) continue;
    boars.push(newBoar(x, y, type)); dust(x, y, 6, '#d6dcc0'); return true;
  }
  return false;
}

/* ---- Murciélago ---- */
function updateBat(b, dt) {
  b.anim += dt * 14;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx);
  switch (b.state) {
    case 'hover': {
      b.wait -= dt; b.orbit += dt * .7; b.face = toP;
      let vx, vy;
      if (d < 50) { const a = toP + Math.PI; vx = Math.cos(a) * 95; vy = Math.sin(a) * 95; } // huye si te acercas
      else {
        const tx = P.x + Math.cos(b.orbit) * 72, ty = P.y + Math.sin(b.orbit) * 72, a = Math.atan2(ty - b.y, tx - b.x), s = Math.min(70, Math.hypot(tx - b.x, ty - b.y) * 2.2);
        vx = Math.cos(a) * s; vy = Math.sin(a) * s;
      }
      moveEnt(b, vx * dt, vy * dt, b.r);
      if (b.wait <= 0 && d < 190 && gt >= graceUntil && !P.dead) { b.state = 'windup'; b.timer = .35; sfxAt('screech', b.x, b.y); }
      break;
    }
    case 'windup':
      b.timer -= dt; b.face = toP;
      if (b.timer <= 0) { b.state = 'dive'; b.dAng = toP; b.dT = 1.3; }
      break;
    case 'dive': {
      b.dT -= dt;
      const maxT = 3.2 * dt; b.dAng += clamp(angDiff(b.dAng, toP), -maxT, maxT); // persigue si te mueves
      moveEnt(b, Math.cos(b.dAng) * 150 * dt, Math.sin(b.dAng) * 150 * dt, b.r); b.face = b.dAng;
      if (!P.dead && P.inv <= 0 && d < b.r + P.r + 3) {
        hurtPlayer(ET.bat.dmg, b.x, b.y); b.state = 'recover'; b.timer = 1; b.wait = rand(2.5, 4.5);
      } else if (b.dT <= 0) { b.state = 'recover'; b.timer = .8; b.wait = rand(2.5, 4.5); }
      break;
    }
    case 'recover':
      b.timer -= dt; b.face = toP;
      moveEnt(b, Math.cos(toP + Math.PI) * 40 * dt, Math.sin(toP + Math.PI) * 40 * dt, b.r);
      if (b.timer <= 0) { b.state = 'hover'; if (b.wait < 1) b.wait = rand(2, 4); }
      break;
    case 'stagger':
      b.timer -= dt; b.face = toP;
      if (b.timer <= 0) { b.state = 'hover'; b.wait = rand(1.5, 3); }
      break;
  }
}

/* ---- Gólem de piedra ---- */
function updateGolem(b, dt) {
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx);
  switch (b.state) {
    case 'wander':
      b.timer -= dt;
      if (b.timer <= 0) { b.walking = !b.walking; b.timer = rand(1.5, 3); b.wAng = Math.random() * TAU; }
      if (b.walking) {
        b.face = b.wAng; b.anim += dt * 3;
        if (moveEnt(b, Math.cos(b.wAng) * 12 * dt, Math.sin(b.wAng) * 12 * dt, b.r)) b.wAng += Math.PI * rand(.5, 1.2);
      }
      if (!P.dead && gt >= graceUntil && d < 170 && !blocked(b.x, b.y - 4, P.x, P.y - 4)) b.state = 'chase';
      break;
    case 'chase':
      b.face = toP; b.anim += dt * 3; moveEnt(b, Math.cos(toP) * 16 * dt, Math.sin(toP) * 16 * dt, b.r);
      if (P.dead || d > 240) b.state = 'wander';
      else if (d < 46 && gt >= graceUntil) { b.state = 'windup'; b.timer = 1.2; sfxAt('golemRise', b.x, b.y); }
      break;
    case 'windup':
      b.timer -= dt; b.face = toP;
      if (b.timer <= 0) { b.state = 'recover'; b.timer = 1.2; golemSlam(b); }
      break;
    case 'recover': case 'stagger':
      b.timer -= dt; if (b.timer <= 0) b.state = d < 240 && !P.dead ? 'chase' : 'wander';
      break;
  }
}
function golemSlam(b) {
  quakes.push({ x: b.x, y: b.y, t: 0, hit: false });
  shake = Math.max(shake, 4); hitstop = Math.max(hitstop, .05); dust(b.x, b.y, 12, '#b9b2a0'); sfxAt('slam', b.x, b.y);
}
function updateQuakes(dt) {
  for (const q of quakes) {
    q.t += dt; const R = 62 * Math.min(1, q.t / .35);
    if (!q.hit && !P.dead && P.inv <= 0 && Math.abs(Math.hypot(P.x - q.x, P.y - q.y) - R) < 12 + P.r) { q.hit = true; hurtPlayer(ET.golem.dmg, q.x, q.y); }
  }
  quakes = quakes.filter(q => q.t < .5);
}

/* ---- Dibujo de los enemigos nuevos y efectos de suelo ---- */
function drawBat(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y) - 13 - Math.round(Math.sin(b.t * 5) * 2);
  // Aleteo continuo de cuatro poses: el JSON Pixor define el clip Fly,
  // pero mientras no esté el modelo/atlas exportado usamos este sprite procedural.
  const flap = Math.sin(b.anim * .72);
  const lift = Math.round(flap * 4);
  const spread = Math.round((1 - Math.abs(flap)) * 3);
  const BD = '#3b2f4d', WM = '#54406b', WD = '#2a2038', WH = '#725987';
  // Alas articuladas: hombro, membrana y punta cambian de altura cada aleteo.
  rect(ox - 4, oy - 2, 4, 3, WD); rect(ox + 1, oy - 2, 4, 3, WD);
  rect(ox - 8 - spread, oy - 4 - lift, 5 + spread, 3, WM);
  rect(ox + 3, oy - 4 - lift, 5 + spread, 3, WM);
  rect(ox - 12 - spread, oy - 5 - lift, 4, 3, WH);
  rect(ox + 8, oy - 5 - lift, 4, 3, WH);
  rect(ox - 10 - spread, oy - 2 - lift, 4, 3, WD);
  rect(ox + 6, oy - 2 - lift, 4, 3, WD);
  // Dedos y borde inferior de la membrana para dar lectura de ala de murciélago.
  rect(ox - 11 - spread, oy + 1 - lift, 3, 2, WD);
  rect(ox - 6, oy + 1 - Math.round(lift * .45), 3, 2, WD);
  rect(ox + 3, oy + 1 - Math.round(lift * .45), 3, 2, WD);
  rect(ox + 9, oy + 1 - lift, 3, 2, WD);
  // Cuerpo y orejas.
  rect(ox - 3, oy - 5, 6, 8, BD); rect(ox - 3, oy - 7, 2, 3, BD); rect(ox + 1, oy - 7, 2, 3, BD);
  rect(ox - 2, oy - 5, 4, 2, '#514064');
  const eye = b.state === 'dive' || b.state === 'windup' ? '#ff2b2b' : '#ffd23f';
  rect(ox - 2, oy - 3, 1, 1, eye); rect(ox + 1, oy - 3, 1, 1, eye); rect(ox - 1, oy, 2, 1, '#ffffff');
}
function drawGolem(b) {
  if (drawPixorSheet(spriteSheets.golem, b, 30, 32)) return;
  const ox = Math.round(b.x), oy = Math.round(b.y), up = b.state === 'windup', st = Math.floor(b.anim) & 1;
  const G1 = '#7d8590', G2 = '#6b727c', G3 = '#5d646e', GH = '#8a929c';
  rect(ox - 7, oy - 6 + (st ? 0 : 1), 5, 6 - (st ? 0 : 1), G3); rect(ox + 2, oy - 6 + (st ? 1 : 0), 5, 6 - (st ? 1 : 0), G3);
  rect(ox - 9, oy - 20, 18, 14, G1); rect(ox - 9, oy - 20, 18, 3, GH); rect(ox - 8, oy - 21, 3, 2, '#4f7a45');
  rect(ox - 2, oy - 18, 1, 6, '#4b525c'); rect(ox + 3, oy - 14, 1, 5, '#4b525c');
  if (up) {
    rect(ox - 13, oy - 31, 4, 12, G2); rect(ox + 9, oy - 31, 4, 12, G2); rect(ox - 14, oy - 35, 6, 5, G1); rect(ox + 8, oy - 35, 6, 5, G1);
  } else {
    rect(ox - 13, oy - 18, 4, 14, G2); rect(ox + 9, oy - 18, 4, 14, G2); rect(ox - 14, oy - 6, 6, 5, G1); rect(ox + 8, oy - 6, 6, 5, G1);
  }
  rect(ox - 5, oy - 28, 10, 8, GH); rect(ox - 5, oy - 28, 10, 2, '#a3abb6');
  const eye = up ? '#ff4d2a' : '#ffb03a';
  rect(ox - 3, oy - 25, 2, 2, eye); rect(ox + 1, oy - 25, 2, 2, eye);
}
function ringPts(x, y, R, col, a, th) {
  ctx.globalAlpha = a; const n = Math.max(16, Math.floor(R * 1.1));
  for (let i = 0; i < n; i++) { const an = i / n * TAU; rect(x + Math.cos(an) * R - 1, y - 2 + Math.sin(an) * R - 1, th, th, col); }
  ctx.globalAlpha = 1;
}
function drawGroundFx() {
  for (const b of boars) if (b.type === 'golem' && b.state === 'windup' && !b.dying) {
    const p = 1 - b.timer / 1.2; ringPts(b.x, b.y, 62, '#ff4d2a', .2 + .5 * p, 2); ringPts(b.x, b.y, Math.max(4, 62 * p), '#ff9a3d', .5, 1);
  }
  for (const q of quakes) {
    const R = 62 * Math.min(1, q.t / .35), a = clamp(1 - q.t / .5, 0, 1);
    ringPts(q.x, q.y, R, '#d8c9a0', a, 3); if (R > 6) ringPts(q.x, q.y, R - 5, '#8d8470', a * .7, 2);
  }
}
function drawScreenFx() {
  if (curZone === 'cave') {
    const px0 = P.x - Math.round(cam.x), py0 = P.y - 8 - Math.round(cam.y);
    const g = ctx.createRadialGradient(px0, py0, 45, px0, py0, 150);
    g.addColorStop(0, 'rgba(4,6,18,0)'); g.addColorStop(1, 'rgba(4,6,18,.74)');
    ctx.fillStyle = g; ctx.fillRect(0, 0, V, V);
  } else if (curZone === 'volcano') { drawVolcAtmos();
  } else if (curZone === 'forest' || curZone === 'beach') { drawDayNight();
  } else if (curZone === 'library') { drawLibAtmos();
  } else if (curZone === 'ruins') { drawRuinsAtmos();
  } else if (curZone === 'swamp') { drawSwampAtmos();
  } else if (curZone === 'cabin' || curZone === 'house') { ctx.fillStyle = 'rgba(255,150,60,.07)'; ctx.fillRect(0, 0, V, V); }
  drawBossBars();
  drawWizHud(); drawSubScreen(); drawV12Screen();
  if (cine && cine.bars > 0) { const h = Math.round(24 * cine.bars); ctx.fillStyle = '#000'; ctx.fillRect(0, 0, V, h); ctx.fillRect(0, V - h, V, h); }
  const a = fxAlpha();
  if (a > 0) { ctx.fillStyle = 'rgba(0,0,0,' + a + ')'; ctx.fillRect(0, 0, V, V); }
}

/* =====================================================================
   v0.0.5 · Aldea, casas, diálogo, tienda, oro y equipamiento
   ===================================================================== */
const HOUSES = [{ x: 62, y: 282 }, { x: 280, y: 112 }, { x: 298, y: 282 }]; // la 0 es la del Herrero (a la izquierda)
const ZT = { cabin: 'cabin', forest: 'forest', cave: 'cave', village: 'village', house: 'cabin', dungeon: 'dungeon', swamp: 'swamp', ruins: 'ruins', volcano: 'dungeon', library: 'ruins', beach: 'village' };

function drawBonfire(t) {
  const x = Math.round(t.x), y = Math.round(t.y), f = Math.floor(gt * 8);
  ctx.globalAlpha = .08 + .04 * Math.sin(gt * 7); circ(ctx, x, y - 4, 38, '#ffb347');
  ctx.globalAlpha = .1; circ(ctx, x, y - 4, 22, '#ffd27a'); ctx.globalAlpha = 1;
  for (let i = 0; i < 8; i++) { const a = i / 8 * TAU; rect(x + Math.cos(a) * 11 - 2, y + Math.sin(a) * 6 - 1, 4, 3, i % 2 ? '#7a7e86' : '#5d6169'); }
  rect(x - 8, y - 3, 16, 3, '#5a3a22'); rect(x - 6, y - 5, 12, 3, '#6e4521'); rect(x - 9, y - 4, 3, 2, '#3a2415');
  const hs = [12 + (f % 3) * 2, 8 + ((f + 1) % 3) * 2, 5 + (f % 2) * 2], ws = [10, 6, 3], cs = ['#ff7a1a', '#ffd23f', '#fff3b0'];
  for (let k = 0; k < 3; k++) for (let i = 0; i < hs[k]; i++) { const w = Math.max(1, Math.round(ws[k] * (1 - i / hs[k]))); rect(x - w / 2, y - 5 - i, w, 1, cs[k]); }
}
function elderImportant() { return !elderMet || (smithFreed && !elderReward); } // bienvenida o recompensa por rescatar al herrero
function drawBench(t) {
  const x = Math.round(t.x), y = Math.round(t.y), br = Math.floor(gt * 1.2) & 1;
  rect(x - 15, y - 17, 30, 3, '#6e4521'); rect(x - 14, y - 17, 2, 10, '#5a3a22'); rect(x + 12, y - 17, 2, 10, '#5a3a22');
  // el Anciano, sentado
  rect(x + 8, y - 26, 2, 22, '#5a3a22'); rect(x + 7, y - 28, 4, 3, '#8b5a2b');
  rect(x - 4, y - 18 + br, 8, 10, '#6b4a2b'); rect(x - 5, y - 17 + br, 2, 7, '#5a3a22'); rect(x + 3, y - 17 + br, 2, 7, '#5a3a22');
  rect(x - 3, y - 26 + br, 6, 7, '#ffd2a8'); rect(x - 4, y - 28 + br, 8, 3, '#f2f0e4'); rect(x - 4, y - 25 + br, 1, 4, '#f2f0e4'); rect(x + 3, y - 25 + br, 1, 4, '#f2f0e4');
  rect(x - 3, y - 21 + br, 6, 5, '#f2f0e4'); rect(x - 2, y - 24 + br, 1, 1, '#2a1a14'); rect(x + 1, y - 24 + br, 1, 1, '#2a1a14');
  rect(x - 15, y - 9, 30, 5, '#8b5a2b'); rect(x - 15, y - 9, 30, 1, '#b98046'); rect(x - 14, y - 4, 3, 4, '#5a3a22'); rect(x + 11, y - 4, 3, 4, '#5a3a22');
  if (elderImportant()) drawText('!', x, y - 41 - (Math.floor(gt * 5) & 1), 2, '#ff3b30'); // diálogo importante pendiente
}
function drawMerchant(t) {
  const x = Math.round(t.x), y = Math.round(t.y), br = Math.floor(gt * 1.5) & 1;
  rect(x - 5, y - 16 + br, 10, 14, '#7a4f2e'); rect(x - 5, y - 10 + br, 10, 9, '#3f8a47');
  rect(x - 7, y - 15 + br, 2, 6, '#7a4f2e'); rect(x + 5, y - 15 + br, 2, 6, '#7a4f2e');
  rect(x - 4, y - 24 + br, 8, 8, '#ffd2a8'); rect(x - 6, y - 26 + br, 12, 3, '#6b4a2b'); rect(x - 4, y - 28 + br, 8, 3, '#6b4a2b');
  rect(x - 3, y - 21 + br, 1, 2, '#2a1a14'); rect(x + 2, y - 21 + br, 1, 2, '#2a1a14'); rect(x - 3, y - 18 + br, 6, 1, '#3a2415');
}

function buildVillage() {
  const r = mulberry32(4242), m = newMap(360, 400, [20, 340, 50, 384]); MAPS.village = m; useMap(m);
  const tv = () => [0, 2][(r() * 2) | 0];
  for (let x = 8; x < 360; x += 18) { addTree(x + r() * 6, 34 + r() * 8, tv()); addTree(x + r() * 6, 396 - r() * 4, tv()); }
  for (let y = 60; y < 392; y += 20) { addTree(6 + r() * 6, y, tv()); addTree(354 - r() * 6, y, tv()); }
  HOUSES.forEach((h, i) => {
    addObs(h.x, h.y, { spr: SPR.house, ox: 24, oy: 44, r: 9, struct: true, sw: 44 });
    addObs(h.x - 14, h.y, { r: 8, struct: true, noDraw: true }); addObs(h.x + 14, h.y, { r: 8, struct: true, noDraw: true });
    m.inter.push({ id: 'house' + i, x: h.x, y: h.y + 14, r: 22, fn: () => enterHouse(i) });
  });
  addObs(HOUSES[0].x + 36, HOUSES[0].y + 12, { draw: drawSignBoard, r: 4, struct: true, sw: 16 });
  m.inter.push({ id: 'sign', x: HOUSES[0].x + 36, y: HOUSES[0].y + 22, r: 22, fn: () => openDialog('Cartel', ['Casa del Herrero']) });
  addObs(HOUSES[1].x + 36, HOUSES[1].y + 12, { draw: drawSignBoard, r: 4, struct: true, sw: 16 });
  m.inter.push({ id: 'sign2', x: HOUSES[1].x + 36, y: HOUSES[1].y + 22, r: 22, fn: () => openDialog('Cartel', ['Casa del Alquimista']) });
  addObs(300, 184, { spr: SPR.tent, ox: 28, oy: 42, r: 9, struct: true, sw: 56 });
  for (const dx of [-17, 17]) addObs(300 + dx, 184, { r: 9, struct: true, noDraw: true });
  m.inter.push({ id: 'pets', x: 300, y: 202, r: 28, fn: () => openShop('pets') });
  addObs(80, 128, { spr: SPR.stall, ox: 40, oy: 58, r: 10, struct: true, sw: 70 });
  for (const dx of [-28, -14, 14, 28]) addObs(80 + dx, 128, { r: 10, struct: true, noDraw: true });
  addObs(80, 110, { draw: drawMerchant, r: 1, struct: true, sw: 12 });
  m.inter.push({ id: 'shop', x: 80, y: 142, r: 26, fn: () => openShop() });
  addObs(180, 196, { draw: drawBonfire, r: 8, struct: true, sw: 22 });
  addObs(138, 206, { draw: drawBench, r: 8, struct: true, sw: 30 });
  addObs(128, 206, { r: 7, struct: true, noDraw: true }); addObs(148, 206, { r: 7, struct: true, noDraw: true });
  m.inter.push({ id: 'elder', x: 138, y: 222, r: 28, fn: () => talkElder() });
  addObs(186, 208, { draw: drawBoard, r: 7, struct: true, sw: 28 });
  m.inter.push({ id: 'qboard', x: 186, y: 224, r: 22, fn: () => openQuests() });
  addObs(180, 336, { spr: SPR.oak, ox: 48, oy: 108, r: 12, struct: true, sw: 56, fade: 40 });
  addObs(165, 336, { r: 11, struct: true, noDraw: true }); addObs(195, 336, { r: 11, struct: true, noDraw: true });
  m.inter.push({ id: 'oakV', x: 180, y: 352, r: 30, fn: () => leaveVillage() });
  for (let i = 0; i < 170; i++) m.decor.push({ x: (r() * 340 + 10) | 0, y: (r() * 340 + 50) | 0, t: [0, 1, 2, 3, 6, 6, 4][(r() * 7) | 0] });
  m.floor.push({ x: 0, y: 0, draw: () => ctx.drawImage(SPR.vgnd, 0, 0) });
}
buildVillage();
function buildHouse() {
  const m = newMap(240, 240, [62, 178, 98, 172]); MAPS.house = m; useMap(m);
  addObs(86, 118, { spr: SPR.straw, ox: 14, oy: 14, r: 9, struct: true, sw: 26 }); // cama de paja (sin interacción)
  m.inter.push({ id: 'houseDoor', x: 120, y: 172, r: 20, fn: () => exitHouse() });
}
buildHouse();

function enterVillage() { sfx('door'); fadeTo(() => enterZone('village', 180, 366)); }
function leaveVillage() { sfx('door'); fadeTo(() => enterZone('forest', OAK.x, OAK.y + 24)); }
function enterHouse(i) { sfx('door'); fadeTo(() => { curHouse = i; enterZone('house', 120, 150); }); }
function exitHouse() { sfx('door'); fadeTo(() => { const h = HOUSES[curHouse]; enterZone('village', h.x, h.y + 26); }); }
function updateAmbient(dt) {
  if (curZone === 'village' && Math.random() < dt * 6) parts.push({ x: 180 + rand(-4, 4), y: 188, vx: rand(-6, 6), vy: -rand(20, 40), life: .8, max: .8, c: Math.random() < .5 ? '#ffb347' : '#ffd23f', s: 1, g: 0 });
  if (P.drinkT > 0 && Math.random() < dt * 30) parts.push({ x: P.x + rand(-5, 5), y: P.y - rand(2, 14), vx: 0, vy: -28, life: .5, max: .5, c: Math.random() < .5 ? '#ff6b6b' : '#ffd0c8', s: 1, g: 0 });
}
function drawDrink() {
  if (!(P.drinkT > 0)) return;
  const p = 1 - P.drinkT / .8, x = Math.round(P.x), y = Math.round(P.y);
  const hx = x + 7 - Math.round(p * 9), hy = y - 6 - Math.round(Math.min(1, p * 1.6) * 12);
  if (p < .5) { rect(hx, hy, 2, 1, '#c9a227'); rect(hx, hy + 1, 2, 2, '#cfe8ff'); rect(hx - 1, hy + 3, 4, 5, (P.drinkCol || '#d6202a')); rect(hx - 1, hy + 3, 1, 5, '#ffb3a8'); }
  else { rect(hx - 4, hy + 2, 2, 1, '#c9a227'); rect(hx - 3, hy + 1, 2, 2, '#cfe8ff'); rect(hx - 1, hy, 5, 4, (P.drinkCol || '#d6202a')); rect(hx - 1, hy, 5, 1, '#ffb3a8'); }
}

/* ---------- Equipamiento ---------- */
function atkBonus() { let n = (upg.core === 2 ? 3 : 0) + (potBuff.strength > 0 ? 3 : 0); for (const s of equip) if (s) n += ITEMS[s.id].atk || 0; return n; } // el Núcleo de Magma da +3 de daño base
function defBonus() { let n = (upg.lung === 2 ? 3 : 0) + (upg.fur === 2 ? 2 : 0); for (const s of equip) if (s) n += ITEMS[s.id].def || 0; return n; }
function unequip(i) {
  const j = inv.indexOf(null);
  if (j < 0) { invMsg = 'Mochila llena'; sfx('deny'); }
  else { inv[j] = equip[i]; equip[i] = null; invMsg = ''; sfx('equip'); onEquipChange(); }
  renderInv();
}
function equipFromBag(i) {
  const s = inv[i], d = ITEMS[s.id], idx = [];
  SLOT_TYPES.forEach((t, k) => { if (t === d.slot) idx.push(k); });
  const k = idx.find(x => !equip[x]); const tgt = k === undefined ? idx[0] : k;
  const old = equip[tgt]; equip[tgt] = s; inv[i] = old; invSel = old ? i : -1; invMsg = ''; sfx('equip'); onEquipChange(); refreshQuick(); renderInv();
}

/* ---------- Diálogo ---------- */
const ELDER_LINES = ['Sorprende a tus enemigos con un dash+ataque en la espalda.', '¿Ya viste al mercader? Tiene cosas útiles en su tienda.', 'Creo que por aquí había una cueva, ¿Será segura?', 'Puedes recoger manzanas de los árboles, o puedes comprárselas al mercader.'];
function openDialog(name, lines, onClose) {
  if (paused) return;
  paused = true; clearJoy(); heldA = false;
  dlg = { lines, i: 0, pos: 0, timer: 0, onClose };
  $('dlgName').textContent = name; $('dlg').classList.add('on'); placeDlg(); dlgShow();
}
function placeDlg() { // el cuadro vive dentro de la caja del juego (parte inferior), no sobre los controles
  const r = $('stage').getBoundingClientRect(), box = $('dlgBox'), w = Math.min(r.width - 16, 440);
  box.style.width = w + 'px'; box.style.left = (r.left + (r.width - w) / 2) + 'px';
  box.style.bottom = (window.innerHeight - r.bottom + 8) + 'px';
}
function dlgShow() { dlg.pos = 0; $('dlgText').textContent = ''; $('dlgHint').style.visibility = 'hidden'; dlgTick(); }
function dlgTick() {
  if (!dlg) return;
  const L = dlg.lines[dlg.i];
  if (dlg.pos < L.length) {
    dlg.pos++; $('dlgText').textContent = L.slice(0, dlg.pos); if (dlg.pos % 2 === 0) sfx('talk');
    dlg.timer = setTimeout(dlgTick, 26);
  } else { dlg.timer = 0; $('dlgHint').style.visibility = 'visible'; }
}
function closeDialog() {
  const d = dlg; dlg = null; clearTimeout(d && d.timer); $('dlg').classList.remove('on');
  paused = false; last = performance.now(); if (d && d.onClose) d.onClose();
}
$('dlg').addEventListener('pointerdown', e => {
  e.preventDefault(); if (!dlg) return;
  const L = dlg.lines[dlg.i];
  if (dlg.pos < L.length) { clearTimeout(dlg.timer); dlg.pos = L.length; $('dlgText').textContent = L; $('dlgHint').style.visibility = 'visible'; return; }
  if (dlg.i < dlg.lines.length - 1) { dlg.i++; dlgShow(); } else closeDialog();
});
/* ---------- Tienda ---------- */
const SHOP_STOCK = ['apple', 'potion', 'sword', 'armor'];
let shTab = 'buy', shSel = -1, shMsg = '';
const sellPrice = id => { const d = ITEMS[id]; return d.sell || (d.buy ? Math.floor(d.buy / 2) : 0); };
function canAdd(id) { return (ITEMS[id].stack !== false && inv.some(s => s && s.id === id)) || inv.indexOf(null) >= 0; }
function refreshGold() { $('goldN').textContent = gold; $('shGold').textContent = gold; }
function smithStock() { return smithFangDone ? SMITH_STOCK.concat(['sword3', 'armor3', 'ring']) : SMITH_STOCK; }
function renderShop() {
  refreshGold();
  const sm = shopKind === 'smith', pt = shopKind === 'pets'; $('shTabR').style.display = sm ? '' : 'none'; if (!sm && shTab === 'rep') shTab = 'buy';
  $('shTabB').parentNode.style.display = pt ? 'none' : '';
  if (pt) { shTab = 'buy'; $('shBuy').classList.remove('hidden'); $('shSell').classList.add('hidden'); $('shRep').classList.add('hidden'); renderPetShop(); $('shDetail').innerHTML = '<small>' + (shMsg || 'Solo puedes tener una mascota a la vez.') + '</small>'; return; }
  $('shTabB').classList.toggle('on', shTab === 'buy'); $('shTabS').classList.toggle('on', shTab === 'sell'); $('shTabR').classList.toggle('on', shTab === 'rep');
  $('shBuy').classList.toggle('hidden', shTab !== 'buy'); $('shSell').classList.toggle('hidden', shTab !== 'sell'); $('shRep').classList.toggle('hidden', shTab !== 'rep');
  let h = '';
  for (const id of (sm ? smithStock() : shopKind === 'alch' ? ALCH_STOCK : shopKind === 'fish' ? FISH_STOCK : merchantStock())) {
    const d = ITEMS[id]; if (d.unique && !shopHas[id]) continue;
    const ok = gold >= d.buy && (!d.fang || countItem('fang') >= d.fang);
    h += '<div class="shrow"><span class="di">' + ICON[id] + '</span><div class="shinfo"><strong>' + d.name + '</strong><small>' + d.desc + (d.dur ? ' · Durabilidad ' + d.dur : '') + '</small></div><button class="ovb shbuy" data-id="' + id + '"' + (ok ? '' : ' disabled') + '>' + d.buy + ' GC' + (d.fang ? ' + ' + d.fang + ICON.fang : '') + '</button></div>';
  }
  if (shopKind === 'merchant' && P.lvl < 10) h += '<div class="shrow note"><small>Nuevos artículos a nivel 10</small></div>';
  $('shBuy').innerHTML = h;
  if (sm) { // reparar: 1 GC por cada punto de durabilidad perdido
    const rows = [];
    equip.forEach((q, i) => { if (q && ITEMS[q.id] && ITEMS[q.id].dur) rows.push({ q, src: 'e', i }); });
    inv.forEach((q, i) => { if (q && ITEMS[q.id] && ITEMS[q.id].dur) rows.push({ q, src: 'i', i }); });
    $('shRep').innerHTML = rows.length ? rows.map(r => {
      const m = ITEMS[r.q.id].dur, c = durOf(r.q), cost = m - c, full = cost <= 0;
      return '<div class="shrow"><span class="di">' + ICON[r.q.id] + '</span><div class="shinfo"><strong>' + ITEMS[r.q.id].name + (r.src === 'e' ? ' (equipado)' : '') + '</strong><small>Durabilidad ' + c + '/' + m + '</small>' + durBar(r.q, 'inl') + '</div><button class="ovb shrp" data-src="' + r.src + '" data-i="' + r.i + '"' + (full || gold < cost ? ' disabled' : '') + '>' + (full ? 'Al máximo' : 'Reparar · ' + cost + ' GC') + '</button></div>';
    }).join('') : '<div class="shrow"><small>No tienes equipo que reparar.</small></div>';
  }
  const grid = $('shGrid'); grid.innerHTML = '';
  inv.forEach((s, i) => {
    const d = document.createElement('div'); d.className = 'slot' + (i === shSel ? ' sel' : '');
    if (s) { d.innerHTML = ICON[s.id] + (s.n > 1 ? '<b>' + s.n + '</b>' : '') + durBar(s); d.addEventListener('click', () => { shSel = i; shMsg = ''; renderShop(); }); }
    grid.appendChild(d);
  });
  const det = $('shDetail');
  if (shTab === 'buy') { det.innerHTML = '<small>' + (shMsg || 'Tus objetos se guardan en la mochila.') + '</small>'; return; }
  if (shTab === 'rep') { det.innerHTML = '<small>' + (shMsg || 'Reparar cuesta 1 GC por cada punto de durabilidad perdido.') + '</small>'; return; }
  const s = inv[shSel];
  if (!s) { det.innerHTML = '<small>' + (shMsg || 'Elige un objeto de tu mochila para venderlo (50% de su valor).') + '</small>'; return; }
  const d = ITEMS[s.id], p = sellPrice(s.id);
  det.innerHTML = '<div class="dn"><span class="di">' + ICON[s.id] + '</span><div><strong>' + d.name + '</strong><br><small>' + (p ? 'Se vende por ' + p + ' GC' : 'No se puede vender') + (shMsg ? ' · ' + shMsg : '') + '</small></div></div>' +
    '<div class="db"><button id="shDo"' + (p ? '' : ' disabled') + '>Vender (' + p + ' GC)</button></div>';
  $('shDo').onclick = () => sellItem(shSel);
}
function repairItem(q) {
  const m = ITEMS[q.id].dur, cost = m - durOf(q);
  if (cost <= 0) { shMsg = 'Ya está al máximo'; sfx('deny'); }
  else if (gold < cost) { shMsg = 'No tienes oro suficiente'; sfx('deny'); }
  else { gold -= cost; q.dur = m; shMsg = 'Reparado: ' + ITEMS[q.id].name; sfx('equip'); }
  renderShop();
}
function buyItem(id) {
  const d = ITEMS[id];
  if (d.unique && !shopHas[id]) return;
  if (gold < d.buy) { shMsg = 'No tienes oro suficiente'; sfx('deny'); }
  else if (d.fang && countItem('fang') < d.fang) { shMsg = 'Te faltan Colmillos de Vampiro'; sfx('deny'); }
  else if ((d.kind === 'whistle' || d.kind === 'rod') && (countItem(id) > 0 || chestInv.some(s => s && s.id === id))) { shMsg = 'Ya tienes este silbato'; sfx('deny'); }
  else if (!canAdd(id)) { shMsg = 'Mochila llena'; sfx('deny'); }
  else { gold -= d.buy; for (let k = 0; k < (d.fang || 0); k++) removeItem('fang'); addItem(id, 1); if (d.unique) shopHas[id] = false; shMsg = 'Comprado: ' + d.name; sfx('coin'); }
  renderShop();
}
function sellItem(i) {
  const s = inv[i]; if (!s) return;
  const p = sellPrice(s.id); if (!p) { shMsg = 'No se puede vender'; sfx('deny'); renderShop(); return; }
  gold += p; if (ITEMS[s.id].unique) shopHas[s.id] = true;
  s.n--; if (s.n <= 0) { inv[i] = null; shSel = -1; }
  shMsg = 'Vendido por ' + p + ' GC'; sfx('coin'); refreshQuick(); renderShop();
}
function openShop(kind) {
  if (paused) return;
  shopKind = kind || 'merchant'; $('shTitle').textContent = shopKind === 'smith' ? 'Herrería' : shopKind === 'alch' ? 'Tienda del Alquimista' : shopKind === 'fish' ? 'Tienda del Pescador' : shopKind === 'pets' ? 'Tienda de Mascotas' : 'Tienda';
  paused = true; clearJoy(); heldA = false; shTab = 'buy'; shSel = -1; shMsg = '';
  sfx('coin'); renderShop(); $('shop').classList.add('on');
}
function closeShop() { $('shop').classList.remove('on'); paused = false; last = performance.now(); }
$('shClose').addEventListener('click', closeShop);
$('shTabB').addEventListener('click', () => { shTab = 'buy'; shMsg = ''; renderShop(); });
$('shTabS').addEventListener('click', () => { shTab = 'sell'; shMsg = ''; renderShop(); });
$('shTabR').addEventListener('click', () => { shTab = 'rep'; shMsg = ''; renderShop(); });
$('shRep').addEventListener('click', e => {
  const b = e.target && e.target.closest ? e.target.closest('button') : null; if (!b || b.disabled) return;
  const q = (b.getAttribute('data-src') === 'e' ? equip : inv)[+b.getAttribute('data-i')]; if (q) repairItem(q);
});
$('shBuy').addEventListener('click', e => {
  const b = e.target && e.target.closest ? e.target.closest('button') : null;
  if (b && !b.disabled) { if (b.hasAttribute('data-pet')) petAction(b.getAttribute('data-pet'), b.getAttribute('data-act')); else if (b.hasAttribute('data-code')) petCode(); else buyItem(b.getAttribute('data-id')); }
});


function drawVillageIcons(g, k) {
  const R = v => Math.round(v * k);
  g.fillStyle = '#a07c4c'; g.fillRect(R(170), R(150), R(20), R(200)); g.fillRect(R(40), R(197), R(280), R(14));
  const ic = (x, y, c1, c2) => { x = R(x); y = R(y); g.fillStyle = c1; g.fillRect(x - 5, y - 6, 10, 6); g.fillStyle = c2; g.fillRect(x - 6, y - 9, 12, 3); };
  HOUSES.forEach(h => ic(h.x, h.y, '#8b5a2b', '#c9a24a')); ic(80, 128, '#f2f0e4', '#c23a2e'); ic(300, 190, '#6aa84f', '#c23a2e');
  g.fillStyle = '#ff7a1a'; g.fillRect(R(180) - 3, R(196) - 3, 7, 7); g.fillStyle = '#ffd23f'; g.fillRect(R(180) - 1, R(196) - 1, 3, 3);
  const ox = R(180), oy = R(336); g.fillStyle = '#2d6a38'; g.fillRect(ox - 6, oy - 9, 13, 10); g.fillStyle = '#5b3a1e'; g.fillRect(ox - 1, oy + 1, 3, 3);
}

/* =====================================================================
   v0.0.7 · Mazmorra, arañas, jefe, herrería, personaje y menús
   ===================================================================== */
const SMITH_STOCK = ['sword2', 'armor2', 'amulet', 'cape', 'shield'];
let shopKind = 'merchant';
function equipHp() { let n = 0; for (const s of equip) if (s) n += ITEMS[s.id].hp || 0; return n; }
function dashCdMul() { let n = 0; for (const s of equip) if (s) n += ITEMS[s.id].dashCd || 0; return Math.max(.2, 1 - n); }
function blockChance() { let n = 0; for (const s of equip) if (s) n += ITEMS[s.id].block || 0; return n; }
function onEquipChange() { recalcMax(); P.hp = Math.min(P.hp, P.max); }
/* ---- v0.0.9 · Durabilidad ---- */
function durOf(s) { return s && ITEMS[s.id] && ITEMS[s.id].dur ? (s.dur === undefined ? ITEMS[s.id].dur : s.dur) : 0; }
function durBar(s, cls) {
  if (!s || !ITEMS[s.id] || !ITEMS[s.id].dur) return '';
  const f = clamp(durOf(s) / ITEMS[s.id].dur, 0, 1), c = f > .5 ? '#4ade80' : f > .25 ? '#facc15' : '#ef4444';
  return '<span class="dur' + (cls ? ' ' + cls : '') + '"><i style="width:' + Math.max(4, Math.round(f * 100)) + '%;background:' + c + '"></i></span>';
}
function breakEquip(i) { // se rompe: el equipo básico vuelve al vendedor, el de acero se pierde para siempre
  const s = equip[i], d = ITEMS[s.id]; equip[i] = null;
  if (d.unique) shopHas[s.id] = true;
  toast('Tu ' + d.name + ' se ha roto'); sfx('break');
  onEquipChange(); refreshQuick(); if ($('inv').classList.contains('on')) renderInv();
}
function wearItem(i, n) { // i: 0 arma, 1 escudo, 2 armadura, 3 capa
  const s = equip[i]; if (!s || !ITEMS[s.id].dur) return;
  s.dur = durOf(s) - (n || 1);
  if (s.dur <= 0) breakEquip(i);
}
/* ---- Sangrado: 3 de daño por segundo; cada aplicación suma 2 s (acumulable) ---- */
function applyBleed(b) {
  if (!b || b.dying || b.immune) return;
  if (!(b.bleedN > 0)) b.bleedTick = 1;
  b.bleedN = (b.bleedN || 0) + 2;
  spark(b.x, b.y - 8, 4, '#c0182a', 60, 0, TAU);
}
function ringHeal() { let n = 0; for (const s of equip) if (s) n += ITEMS[s.id].killHeal || 0; return n; }
function dropFang(b) {
  stats.fangs++;
  if (addItem('fang', 1)) { addText(b.x, b.y - 30, '+1 Colmillo', '#f2eee0', 1, { life: 1.4 }); sfx('pickup'); }
  else { items.push({ id: 'fang', x: b.x, y: b.y + 4, z: 18, vz: 0, landed: false, bounce: 0, t: 0 }); toast('Mochila llena: el Colmillo cayó al suelo'); }
}
function talkSmith() { // primer colmillo: el herrero ofrece fabricar equipo nuevo
  if (fangSeen && !smithFangDone) openDialog('Herrero', ['Encontraste un mineral interesante... Creo que puedo fabricarte equipo a la altura.'], () => { smithFangDone = true; openShop('smith'); });
  else openShop('smith');
}

/* ---------- Apariencia del personaje ---------- */
const APP_SKIN = ['#ffd2a8', '#e8b48a', '#c68a5e', '#8a5a3c'];
const APP_HAIR = [['#ff8c1a', '#d96a0a'], ['#4a3424', '#2c1e14'], ['#e8d27a', '#c4ac4a'], ['#b5493a', '#8a2f24'], ['#2e2e3e', '#16161f']];
const APP_CLOTH = [['#3fae4a', '#2b7d36'], ['#3a7fc9', '#285a94'], ['#c04a3a', '#8a2f24'], ['#8f5fa8', '#6a3f80'], ['#e8c04a', '#b8962c']];
const APP_STYLES = ['Corto', 'Largo', 'Puntas'];
const APPEAR = { skin: 0, hair: 0, cloth: 0, style: 0 };
try { const a = JSON.parse(localStorage.getItem('grovebound_char')); if (a) for (const k in APPEAR) if (typeof a[k] === 'number') APPEAR[k] = a[k]; } catch (_) {}
APPEAR.skin = clamp(APPEAR.skin | 0, 0, 3); APPEAR.hair = clamp(APPEAR.hair | 0, 0, 4); APPEAR.cloth = clamp(APPEAR.cloth | 0, 0, 4); APPEAR.style = clamp(APPEAR.style | 0, 0, 2);
let charRaf = 0;
function drawCharPreview(tm) {
  const c = $('chCv'), pc = c.getContext('2d'); pc.imageSmoothingEnabled = false;
  const saved = ctx; ctx = pc; TINT = null;
  pc.clearRect(0, 0, 24, 30); shadow(12, 27, 14);
  const k = Math.floor(tm / 1400) % 4, ang = [Math.PI / 2, 0, -Math.PI / 2, Math.PI][k];
  drawPlayer(12, 26 - (Math.floor(tm / 500) & 1 ? 0 : 0), ang, Math.floor(tm / 300) & 1, false, true);
  ctx = saved;
}
function charLoop(t) { if (!$('charUI').classList.contains('on')) return; drawCharPreview(t); charRaf = requestAnimationFrame(charLoop); }
function renderCharUI() {
  const row = (id, n, fn, key) => {
    const el = $(id); el.innerHTML = '';
    for (let i = 0; i < n; i++) {
      const b = document.createElement('button'); b.className = 'sw' + (APPEAR[key] === i ? ' on' : '');
      fn(b, i); b.addEventListener('click', () => { APPEAR[key] = i; try { localStorage.setItem('grovebound_char', JSON.stringify(APPEAR)); } catch (_) {} sfx('ui'); renderCharUI(); });
      el.appendChild(b);
    }
  };
  row('cSkin', 4, (b, i) => { b.style.background = APP_SKIN[i]; }, 'skin');
  row('cHair', 5, (b, i) => { b.style.background = APP_HAIR[i][0]; }, 'hair');
  row('cCloth', 5, (b, i) => { b.style.background = APP_CLOTH[i][0]; }, 'cloth');
  row('cStyle', 3, (b, i) => { b.textContent = APP_STYLES[i]; b.className += ' txt'; }, 'style');
}
function openCharUI() { renderCharUI(); $('charUI').classList.add('on'); drawCharPreview(0); charRaf = requestAnimationFrame(charLoop); }
function closeCharUI() { $('charUI').classList.remove('on'); cancelAnimationFrame(charRaf); }
$('mChar').addEventListener('click', openCharUI);
$('cDone').addEventListener('click', closeCharUI);

/* ---------- Herrería (casa 1, a la izquierda) y mazmorra ---------- */
function drawSmithNPC(x, y, flip) {
  x = Math.round(x); y = Math.round(y);
  const br = Math.floor(gt * 1.5) & 1, m = flip ? -1 : 1;
  rect(x - 5, y - 15 + br, 10, 13, '#6b4a2b'); rect(x - 5, y - 11 + br, 10, 9, '#3a3a44');       // camisa y delantal
  rect(x - 7, y - 14 + br, 2, 6, '#ffd2a8'); rect(x + 5, y - 14 + br, 2, 6, '#ffd2a8');
  rect(x - 4, y - 23 + br, 8, 8, '#ffd2a8'); rect(x - 5, y - 25 + br, 10, 4, '#2c1e14'); rect(x - 4, y - 18 + br, 8, 4, '#2c1e14');
  rect(x - 3, y - 20 + br, 1, 2, '#2a1a14'); rect(x + 2, y - 20 + br, 1, 2, '#2a1a14');
  rect(x + 7 * m - 1, y - 18 + br, 2, 12, '#5a3a22'); rect(x + 5 * m, y - 20 + br, 6, 4, '#7a7e86');      // martillo
  rect(x - 4, y - 2, 3, 2, '#3a2415'); rect(x + 1, y - 2, 3, 2, '#3a2415');
  if (fangSeen && !smithFangDone) drawText('!', x, y - 36 - (Math.floor(gt * 5) & 1), 2, '#ff3b30'); // quiere hablar contigo
}
function drawSmithCocoon(x, y) {
  x = Math.round(x); y = Math.round(y);
  ctx.globalAlpha = .55; for (let i = 0; i < 6; i++) rect(x - 22 + i * 8, y - 36 + ((i * 7) % 5), 1, 30 - i, '#e6e6f0'); ctx.globalAlpha = 1;
  rect(x - 9, y - 22, 18, 22, '#d8d8e4'); rect(x - 7, y - 24, 14, 3, '#e8e8f2'); rect(x - 8, y - 14, 16, 1, '#b8b8c8'); rect(x - 8, y - 8, 16, 1, '#b8b8c8'); rect(x - 8, y - 18, 16, 1, '#b8b8c8');
  rect(x - 5, y - 30, 10, 9, '#ffd2a8'); rect(x - 6, y - 32, 12, 4, '#2c1e14'); rect(x - 3, y - 27, 1, 2, '#2a1a14'); rect(x + 2, y - 27, 1, 2, '#2a1a14');
  rect(x - 4, y - 24, 8, 1, '#e6e6f0');
}
function drawSignBoard(t) { // cartel de madera sin texto (el texto se lee al interactuar)
  const x = Math.round(t.x), y = Math.round(t.y);
  rect(x - 1, y - 12, 3, 12, '#5a3a22'); rect(x - 9, y - 22, 19, 12, '#3a2415'); rect(x - 8, y - 21, 17, 10, '#b98046'); rect(x - 8, y - 21, 17, 1, '#d9a35e');
  rect(x - 5, y - 18, 11, 1, '#7a5a2a'); rect(x - 5, y - 15, 11, 1, '#7a5a2a');
}
function syncSmith() { for (const t of MAPS.smith.trees) if (t.anv) t.r = smithFreed ? (t.sw > 15 ? 8 : 7) : .5; }
function buildSmith() {
  const m = newMap(240, 240, [62, 178, 98, 172]); MAPS.smith = m; useMap(m);
  addObs(86, 118, { spr: SPR.straw, ox: 14, oy: 14, r: 9, struct: true, sw: 26 });
  addObs(128, 126, { draw: t => { if (smithFreed) ctx.drawImage(SPR.anvil, Math.round(t.x - 12), Math.round(t.y - 14)); }, r: 8, anv: true, hideShadow: () => !smithFreed, struct: true, sw: 22 });
  addObs(160, 114, { draw: t => { if (smithFreed) drawSmithNPC(t.x, t.y, false); }, r: 7, anv: true, hideShadow: () => !smithFreed, struct: true, sw: 12 });
  m.inter.push({ id: 'smith', x: 160, y: 130, r: 28, cond: () => smithFreed, fn: () => talkSmith() });
  m.inter.push({ id: 'houseDoor', x: 120, y: 172, r: 20, fn: () => exitHouse() });
}
buildSmith();
buildAlch();

/* ---------- Mazmorra ---------- */
let dun = { floor: 1, seed: 1, cleared: false, doorOn: false, stairsOn: false, smith: null, corpse: null, ev: '', evT: 0, spawned: false };
function enemiesAlive() { let n = 0; for (const b of boars) if (!b.dying) n++; return n; }
function canSaveNow() { if (curZone === 'library') return wizDead && enemiesAlive() === 0; if (curZone === 'volcano') return vol.floor === 5 && titanDead && vol.cleared; return curZone !== 'dungeon' || ((dun.floor === 5 || dun.floor === 10) && dun.cleared); }
function saveBlockMsg() {
  if (curZone === 'dungeon' && dun.kind) return 'Solo puedes guardar partida en el piso 5 con el jefe derrotado';
  if (curZone === 'dungeon' && dun.sub) return 'Sólo puedes guardar partida en el piso 5 con el jefe derrotado';
  if (curZone === 'library') return 'No puedes guardar aquí hasta vencer al Hechicero Oscuro';
  if (curZone === 'volcano') return 'En el volcán solo puedes guardar en el piso 5 con el jefe derrotado'; return (dun.floor === 5 || dun.floor === 10) ? 'No puedes guardar mientras haya enemigos vivos' : 'Solo puedes guardar en los pisos 5 y 10'; }
function drawWebSpr(spr, x, y, fx, fy) {
  ctx.save(); ctx.translate(x, y); ctx.scale(fx ? -1 : 1, fy ? -1 : 1); ctx.globalAlpha = .6; ctx.drawImage(spr, 0, 0); ctx.restore(); ctx.globalAlpha = 1;
}
function drawDungeonDeco() {
  ctx.drawImage(dungeonBG, 0, 0);
  for (const tx of [34, 206]) {
    const f = Math.floor(gt * 8) & 1;
    ctx.globalAlpha = .1 + .05 * Math.sin(gt * 9); circ(ctx, tx, 54, 26, '#ff9a3d'); ctx.globalAlpha = 1;
    rect(tx - 1, 58, 3, 8, '#5a3a22'); rect(tx - 3, 54, 7, 4, '#3a2415');
    rect(tx - 2, 46 - f, 5, 8 + f, '#ff7a1a'); rect(tx - 1, 48 - f, 3, 5 + f, '#ffd23f');
  }
  const big = dun.floor === 10, W = big ? SPR.web2 : SPR.web, s = dun.seed | 0;
  const corners = [[20, 42, false, false], [220, 42, true, false], [20, 218, false, true], [220, 218, true, true]];
  corners.forEach((c, i) => { if (big || i === 0 || ((s >> (i + 1)) & 1)) drawWebSpr(W, c[0], c[1], c[2], c[3]); });
  if (big) { drawWebSpr(SPR.web, 70, 40, false, false); drawWebSpr(SPR.web, 170, 40, true, false); drawWebSpr(SPR.web, 20, 120, false, false); drawWebSpr(SPR.web, 220, 120, true, false); drawWebSpr(SPR.web, 120, 220, false, true); }
  if (dun.doorOn) {
    ctx.globalAlpha = .18 + .08 * Math.sin(gt * 5); circ(ctx, 120, 30, 22, '#7dff7a'); ctx.globalAlpha = 1;
    rect(106, 14, 28, 28, '#0b0d12'); rect(108, 16, 24, 8, '#1a2a1c');
    for (let i = 0; i < 4; i++) rect(108 + i * 2, 24 + i * 4, 24 - i * 4, 3, ['#565c68', '#6a7180', '#7f8798', '#9aa3b5'][3 - i]);
    rect(104, 12, 32, 2, '#7dff7a');
  }
  if (dun.stairsOn) drawStairs(196, 200);
  if (dun.corpse) drawBossCorpse(dun.corpse.x, dun.corpse.y);
  if (dun.smith) { if (dun.smith.free) drawSmithNPC(dun.smith.x, dun.smith.y, dun.smith.flip); else drawSmithCocoon(dun.smith.x, dun.smith.y); }
}
function drawBossCorpse(x, y) {
  x = Math.round(x); y = Math.round(y);
  ctx.globalAlpha = .3; rect(x - 20, y - 2, 40, 4, '#000'); ctx.globalAlpha = 1;
  for (let i = 0; i < 4; i++) { rect(x - 30, y - 12 + i * 4, 12, 2, '#1d1a24'); rect(x + 18, y - 12 + i * 4, 12, 2, '#1d1a24'); }
  rect(x - 14, y - 14, 28, 14, '#2b2733'); rect(x - 12, y - 16, 24, 3, '#4a4258'); rect(x - 3, y - 12, 6, 8, '#6a1a1a');
  rect(x - 8, y - 22, 16, 8, '#2b2733'); rect(x - 5, y - 19, 3, 1, '#555'); rect(x + 2, y - 19, 3, 1, '#555');
}
function buildDungeonFloor(floor, seed, sub, kind) {
  if (kind === 'desert' || kind === 'snow') return buildKindFloor(floor, seed, kind);
  if (sub) return buildSubFloor(floor, seed);
  const r = mulberry32(seed), m = newMap(240, 240, [26, 214, 56, 214]); MAPS.dungeon = m; useMap(m);
  const avoid = [{ x: 120, y: 192, r: 48 }, { x: 120, y: 64, r: 46 }];
  if (floor === 5 || floor === 10) avoid.push({ x: 196, y: 198, r: 32 });
  if (floor === 10) avoid.push({ x: 46, y: 76, r: 30 }, { x: 120, y: 98, r: 46 });
  const nRocks = floor === 10 ? 2 : 5 + ((r() * 3) | 0);
  for (let n = 0, tries = 0; n < nRocks && tries < 500; tries++) {
    const x = 42 + r() * 156, y = 72 + r() * 128, k = r() < .6 ? 0 : 1;
    if (avoid.some(a => Math.hypot(x - a.x, y - a.y) < a.r) || treeNear(x, y, 40)) continue;
    addObs(x, y, { spr: SPR.rock[k], ox: ROCK_OX[k], oy: ROCK_OY[k], r: ROCK_R[k], struct: true, sw: ROCK_R[k] * 2 + 4 }); n++;
  }
  m.floor.push({ x: 0, y: 0, draw: drawDungeonDeco });
  m.inter.push({ id: 'dDown', x: 120, y: 66, r: 28, cond: () => dun.doorOn, fn: () => (dun.floor === 5 ? askDescend() : goDown()) });
  m.inter.push({ id: 'dUp', x: 196, y: 198, r: 28, cond: () => dun.stairsOn, fn: () => askExitDungeon() });
  return m;
}
function spawnFloor() {
  if (dun.kind) return spawnKindFloor();
  if (dun.sub) return spawnSubFloor();
  const f = dun.floor, place = type => {
    for (let i = 0; i < 90; i++) {
      const x = 44 + Math.random() * 152, y = 72 + Math.random() * 84;
      if (Math.hypot(x - 120, y - 192) < 80 || treeNear(x, y, 16) || boars.some(b => Math.hypot(b.x - x, b.y - y) < 24)) continue;
      boars.push(newBoar(x, y, type)); dust(x, y, 5, '#cfcfe0'); return;
    }
    boars.push(newBoar(120 + rand(-20, 20), 110, type));
  };
  let nN = 0, nE = 0;
  if (f <= 4) nN = f + 1; else if (f === 5) nE = 3; else if (f <= 9) { nN = [3, 4, 5, 5][f - 6]; nE = [1, 1, 1, 2][f - 6]; }
  for (let i = 0; i < nN; i++) place('spider'); for (let i = 0; i < nE; i++) place('elite');
  dun.spawned = true;
  if (f === 10) {
    if (bossDefeated) { dun.corpse = { x: 120, y: 98 }; dun.stairsOn = true; dun.cleared = true; }
    else { boars.push(newBoar(120, 96, 'boss')); dun.smith = { x: 46, y: 78, free: false, flip: false }; }
  }
}
function startDungeon() { sfx('cave'); fadeTo(() => enterZone('dungeon', 120, 192, { floor: 1, seed: (Math.random() * 1e9) | 0, fresh: true })); }
function goDown() { sfx('stairs'); fadeTo(() => enterZone('dungeon', 120, 192, { floor: dun.floor + 1, seed: (Math.random() * 1e9) | 0, fresh: true, sub: dun.sub, kind: dun.kind })); }
function exitDungeon() { if (dun.kind) { sfx('stairs'); const ig = dun.kind === 'snow', pt = ig ? RAS.igloo : RAS.ruins; fadeTo(() => enterZone('rasgadura', pt.x, pt.y + 34, { spawn: true })); return; } if (dun.sub) { sfx('stairs'); fadeTo(() => enterZone('beach', 590, 140, {})); return; } sfx('stairs'); fadeTo(() => enterZone('cave', 320, 106, { seed: caveSeed, spawn: true })); }
function onBossDead(b) {
  bossDefeated = true; dun.corpse = { x: b.x, y: b.y };
  if (upg.heart < 1) { upg.heart = 1; toast('Obtuviste el Corazón de Araña (pestaña Mejoras)'); sfx('levelup'); }
  for (const e of boars) if (e !== b && !e.dying) { e.hp = 0; e.dying = true; e.dyingT = .55; dust(e.x, e.y, 6, '#cfcfe0'); }
  shake = Math.max(shake, 8); dun.ev = 'wait'; dun.evT = 1.6; setTrack('cave');
}
function updateDungeon(dt) {
  if (curZone !== 'dungeon') return;
  if (dun.spawned && !dun.cleared && enemiesAlive() === 0 && !(dun.floor === 10 && !bossDefeated)) {
    dun.cleared = true;
    if (dun.kind) { if (dun.floor < 5) { dun.doorOn = true; sfx('unlock'); toast('La puerta de bajada se ha abierto'); } else { dun.stairsOn = true; sfx('unlock'); toast('Aparece la escalera de salida'); } }
    else if (dun.sub) { dun.wlT = 0; if (dun.floor < 5) { dun.doorOn = true; sfx('unlock'); toast('El agua baja: ¡respira! La puerta de bajada se ha abierto'); } }
    else {
    if (dun.floor === 5) { dun.stairsOn = true; sfx('unlock'); toast('Aparece la escalera de subida'); }
    if (dun.floor < 10) { dun.doorOn = true; sfx('unlock'); toast('La puerta de bajada se ha abierto'); } }
  }
  if (dun.ev === 'wait') {
    dun.evT -= dt;
    if (dun.evT <= 0 && dun.smith) {
      dun.ev = 'talk'; dun.smith.free = true; smithFreed = true;
      spark(dun.smith.x, dun.smith.y - 14, 18, '#e6e6f0', 90, 0, TAU); sfx('unlock');
      openDialog('Herrero', ['Muchas gracias, te debo una.'], () => { dun.ev = 'walk'; });
    }
  } else if (dun.ev === 'walk' && dun.smith) {
    const s = dun.smith, dx = 196 - s.x, dy = 204 - s.y, d = Math.hypot(dx, dy);
    if (d < 5) { dun.smith = null; dun.ev = 'done'; dun.stairsOn = true; sfx('unlock'); toast('Aparece la escalera de subida'); }
    else { s.x += dx / d * 48 * dt; s.y += dy / d * 48 * dt; s.flip = dx < 0; }
  }
}

/* ---------- Arañas ---------- */
function poisonPlayer(dmg) { // daño del veneno (no lo bloquean los i-frames)
  if (P.dead) return;
  dmg = Math.max(1, Math.round(dmg)); P.hp = Math.max(0, P.hp - dmg); // el veneno ignora la defensa
  addText(P.x, P.y - 22, '-' + dmg, '#8be35a', 1); redFlash = Math.max(redFlash, .1); sfx('poison');
  checkPlayerDeath();
}
function checkPlayerDeath() {
  if (P.hp > 0 || P.dead) return;
  P.dead = true; dead = true; sfx('gameover'); setTimeout(showDeath, 750);
}
function reflectThorns(dmg, sx, sy) {
  let best = null, bd = 110;
  for (const e of boars) { if (e.dying) continue; const d = Math.hypot(e.x - sx, e.y - sy); if (d < bd) { bd = d; best = e; } }
  if (best) { hurtBoar(best, Math.max(1, Math.round(dmg * .5)), Math.atan2(best.y - P.y, best.x - P.x), 0, '#b8e65a'); hitCombo(best); }
}
function summon(type, x, y) { boars.push(newBoar(clamp(x, MINX + 10, MAXX - 10), clamp(y, MINY + 10, MAXY - 10), type)); dust(x, y, 8, '#cfcfe0'); sfx('web'); }
function fireWeb(b, ang, spd) {
  projs.push({ kind: 'web', x: b.x, y: b.y - 4, vx: Math.cos(ang) * spd, vy: Math.sin(ang) * spd, life: 2.4, sx: b.x, sy: b.y });
  sfxAt('web', b.x, b.y);
}
function updateSpider(b, dt) {
  const el = b.type === 'elite';
  b.atkCd -= dt; b.shotCd -= dt; b.leapCd -= dt;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil;
  const peaceful = !el && upg.heart === 2; // con el Corazón de Araña, las arañas normales actúan normal pero no atacan
  switch (b.state) {
    case 'chase':
      // La araña conserva su última orientación al detenerse; solo gira al desplazarse.
      if (d > 22) { b.face = Math.atan2(dy, dx); b.anim += dt * 8; }
      if (calm) break;
      if (!peaceful) {
        if (el && b.leapCd <= 0 && d > 44 && d < 150) { b.state = 'leapwind'; b.timer = .6; b.tx = P.x; b.ty = P.y; sfxAt('screech', b.x, b.y); break; }
        if (d < 22 && b.atkCd <= 0) { b.state = 'biteWind'; b.timer = el ? .25 : .3; break; }
        if (!el && d > 50 && d < 130 && b.shotCd <= 0) { b.state = 'shootWind'; b.timer = .4; break; }
      }
      if (d > 22) moveEnt(b, Math.cos(toP) * (el ? 56 : 44) * dt, Math.sin(toP) * (el ? 56 : 44) * dt, b.r);
      break;
    case 'biteWind':
      b.timer -= dt;
      if (b.timer <= 0) { if (d < 30 && P.inv <= 0) { hurtPlayer(el ? 20 : 12, b.x, b.y, 200); sfxAt('bite', b.x, b.y); } b.atkCd = el ? .9 : 1.3; b.state = 'chase'; }
      break;
    case 'shootWind':
      b.timer -= dt;
      if (b.timer <= 0) { fireWeb(b, Math.atan2(P.y - b.y, P.x - b.x), 105); b.shotCd = rand(3, 4.5); b.state = 'chase'; }
      break;
    case 'leapwind':
      b.timer -= dt;
      if (b.timer <= 0) { b.state = 'leap'; b.lt = 0; b.sx = b.x; b.sy = b.y; }
      break;
    case 'leap': {
      b.lt += dt; const k = clamp(b.lt / .45, 0, 1);
      b.x = clamp(b.sx + (b.tx - b.sx) * k, MINX, MAXX); b.y = clamp(b.sy + (b.ty - b.sy) * k, MINY, MAXY); b.z = Math.sin(k * Math.PI) * 22;
      if (k >= 1) {
        b.z = 0; puddles.push({ x: b.x, y: b.y, t: 0, life: 6 });
        if (Math.hypot(P.x - b.x, P.y - b.y) < 16 && P.inv <= 0) hurtPlayer(10, b.x, b.y, 200);
        dust(b.x, b.y, 8, '#8be35a'); shake = Math.max(shake, 2); sfxAt('slam', b.x, b.y);
        b.state = 'recover'; b.timer = .6; b.leapCd = rand(2.5, 3.8);
      }
      break;
    }
    case 'recover': case 'stagger':
      b.timer -= dt; b.z = 0; if (b.timer <= 0) b.state = 'chase';
      break;
  }
}
function updateBoss(b, dt) {
  b.atkCd -= dt; b.shotCd -= dt; b.lungeCd -= dt;
  const rage = b.hp <= b.max * .2, dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil;
  if (rage && b.ph === 1) { b.ph = 2; b.atkCount = 0; shake = Math.max(shake, 6); spark(b.x, b.y - 14, 24, '#ff4d2a', 120, 0, TAU); sfxAt('screech', b.x, b.y); toast('¡La Araña se enfurece!'); }
  b.immune = b.state === 'cocoon' || b.state === 'cocoonIn';
  switch (b.state) {
    case 'chase':
      // La orientación sigue el desplazamiento y queda fija cuando se detiene o prepara un ataque.
      if (d > 30) { b.face = Math.atan2(dy, dx); b.anim += dt * 6; }
      if (calm) break;
      if (b.atkCount >= (b.ph === 1 ? 4 : 3) && !(b.ph === 1 ? b.c1 : b.c2)) { b.state = 'cocoonIn'; b.timer = .8; sfxAt('screech', b.x, b.y); break; }
      if (d < 38 && b.atkCd <= 0) { b.state = 'windup'; b.timer = rage ? .3 : .5; sfxAt('golemRise', b.x, b.y); break; }
      if (d >= 40 && d < 130 && b.lungeCd <= 0) { b.state = 'lungeWind'; b.timer = rage ? .3 : .45; sfxAt('alert', b.x, b.y); break; }
      if (d > 74 && b.shotCd <= 0) { b.state = 'shootWind'; b.timer = rage ? .3 : .45; break; }
      if (d > 30) moveEnt(b, Math.cos(toP) * (rage ? 62 : 38) * dt, Math.sin(toP) * (rage ? 62 : 38) * dt, b.r);
      break;
    case 'windup':
      b.timer -= dt;
      if (b.timer <= 0) {
        if (Math.hypot(P.x - b.x, P.y - b.y) < 46 && P.inv <= 0) hurtPlayer(rage ? 30 : 20, b.x, b.y);
        shake = Math.max(shake, 4); dust(b.x, b.y, 10, '#b9b2a0'); sfxAt('slam', b.x, b.y);
        b.atkCd = rage ? .9 : 1.8; b.atkCount++; b.state = 'recover'; b.timer = .4;
      }
      break;
    case 'lungeWind':
      b.timer -= dt;
      if (b.timer <= 0) { b.state = 'lunge'; b.lt = 0; b.lAng = Math.atan2(P.y - b.y, P.x - b.x); b.lHit = false; sfxAt('screech', b.x, b.y); }
      break;
    case 'lunge': // se lanza a morder
      b.lt += dt; b.face = b.lAng; b.anim += dt * 6;
      moveEnt(b, Math.cos(b.lAng) * 230 * dt, Math.sin(b.lAng) * 230 * dt, b.r);
      if (!b.lHit && !P.dead && P.inv <= 0 && Math.hypot(P.x - b.x, P.y - b.y) < b.r + P.r + 6) { b.lHit = true; hurtPlayer(15, b.x, b.y, 300); sfxAt('bite', b.x, b.y); }
      if (b.lt >= .45 || b.lHit) { b.state = 'recover'; b.timer = .55; b.atkCount++; b.lungeCd = rage ? 2.5 : 4.5; }
      break;
    case 'shootWind':
      b.timer -= dt; b.face = toP;
      if (b.timer <= 0) {
        const n = rage ? 5 : 3, base = Math.atan2(P.y - b.y, P.x - b.x);
        for (let i = 0; i < n; i++) fireWeb(b, base + (i - (n - 1) / 2) * .26, 100);
        b.shotCd = rage ? 2 : 3.5; b.atkCount++; b.state = 'recover'; b.timer = .3;
      }
      break;
    case 'cocoonIn': // se envuelve en telarañas e invoca a sus crías
      b.timer -= dt;
      if (b.timer <= 0) {
        b.minions = [];
        const offs = b.ph === 1 ? [[-40, -6], [40, -6], [-24, 34], [24, 34]] : [[-34, 20], [34, 20]], type = b.ph === 1 ? 'spider' : 'elite';
        for (const o of offs) { summon(type, b.x + o[0], b.y + o[1]); b.minions.push(boars[boars.length - 1]); }
        if (b.ph === 1) b.c1 = true; else b.c2 = true;
        b.state = 'cocoon'; toast('¡La Araña se envuelve en telarañas! Derrota a sus crías');
      }
      break;
    case 'cocoon':
      if (b.minions.every(m => m.dying || m.hp <= 0)) {
        b.minions = null; b.state = 'recover'; b.timer = .7; b.atkCount = 0; b.immune = false;
        spark(b.x, b.y - 14, 22, '#e6e6f0', 110, 0, TAU); sfxAt('unlock', b.x, b.y); toast('La Araña rompe sus telarañas');
      }
      break;
    case 'recover': case 'stagger':
      b.timer -= dt; if (b.timer <= 0) b.state = 'chase';
      break;
  }
}
function updateProjs(dt) {
  for (const p of projs) {
    p.life -= dt;
    if (p.kind === 'web') {
      p.x += p.vx * dt; p.y += p.vy * dt;
      if (!P.dead && P.inv <= 0 && Math.hypot(p.x - P.x, p.y - (P.y - 6)) < 7) { p.life = 0; hurtPlayer(10, p.sx, p.sy, 120); P.slowT = 2.5; toast('¡Telaraña! Te ralentiza'); }
      else if (treeNear(p.x, p.y, 5) || p.x < MINX - 10 || p.x > MAXX + 10 || p.y < MINY - 20 || p.y > MAXY + 10) p.life = 0;
    } else if (p.kind === 'spike') {
      p.x += p.vx * dt; p.y += p.vy * dt;
      if (!P.dead && P.inv <= 0 && Math.hypot(p.x - P.x, p.y - (P.y - 6)) < 6) { p.life = 0; hurtPlayer(20, p.sx, p.sy, 120); applyPoison(5, 3); }
      else if (treeNear(p.x, p.y, 3) || p.x < MINX - 8 || p.x > MAXX + 8 || p.y < MINY - 8 || p.y > MAXY + 8) p.life = 0;
    } else if (p.kind === 'ink') {
      p.x += p.vx * dt; p.y += p.vy * dt;
      if (!P.dead && P.inv <= 0 && Math.hypot(p.x - P.x, p.y - (P.y - 6)) < 7) { p.life = 0; hurtPlayer(30, p.sx, p.sy, 140); inkT = 1; spark(P.x, P.y - 8, 10, '#2a1a40', 80, 0, TAU); }
      else if (treeNear(p.x, p.y, 4) || p.x < MINX - 8 || p.x > MAXX + 8 || p.y < MINY - 8 || p.y > MAXY + 8) p.life = 0;
      if (Math.random() < .5) parts.push({ x: p.x, y: p.y, vx: 0, vy: 0, life: .3, max: .3, c: '#3a2a55', s: 2, g: 0 });
    } else if (p.kind === 'book') {
      p.x += p.vx * dt; p.y += p.vy * dt;
      if (!P.dead && P.inv <= 0 && Math.hypot(p.x - P.x, p.y - (P.y - 6)) < 7) { p.life = 0; hurtPlayer(p.dmg, p.sx, p.sy, 140); }
      else if (treeNear(p.x, p.y, 5) || p.x < MINX - 10 || p.x > MAXX + 10 || p.y < MINY - 20 || p.y > MAXY + 10) p.life = 0;
      if (Math.random() < .5) parts.push({ x: p.x, y: p.y, vx: 0, vy: 0, life: .25, max: .25, c: '#b06aff', s: 1, g: 0 });
    } else if (p.kind === 'status') {
      p.x += p.vx * dt; p.y += p.vy * dt;
      if (!P.dead && P.inv <= 0 && Math.hypot(p.x - P.x, p.y - (P.y - 6)) < 7) { p.life = 0; spark(P.x, P.y - 8, 8, p.eff === 'poison' ? '#7ed957' : p.eff === 'burn' ? '#ff7a1a' : '#e8463b', 80, 0, TAU); if (p.eff === 'poison') applyPoison(5, 3); else if (p.eff === 'burn') applyBurn(5, 3); else applyBleedP(5, 3); }
      if (Math.random() < .8) parts.push({ x: p.x, y: p.y, vx: 0, vy: 0, life: .3, max: .3, c: p.eff === 'poison' ? '#7ed957' : p.eff === 'burn' ? '#ff9a3d' : '#ff5a5a', s: 2, g: 0 });
    } else if (p.kind === 'blood') {
      p.x += p.vx * dt; p.y += p.vy * dt;
      if (!P.dead && P.inv <= 0 && Math.hypot(p.x - P.x, p.y - (P.y - 6)) < 7) { p.life = 0; hurtPlayer(15, p.sx, p.sy, 140); }
      else if (treeNear(p.x, p.y, 5) || p.x < MINX - 10 || p.x > MAXX + 10 || p.y < MINY - 20 || p.y > MAXY + 10) p.life = 0;
      if (Math.random() < .7) parts.push({ x: p.x, y: p.y, vx: 0, vy: 0, life: .3, max: .3, c: '#a01020', s: 1, g: 0 });
    } else if (p.kind === 'lava' || p.kind === 'eruption') {
      p.x += p.vx * dt; p.y += p.vy * dt; const rr = p.kind === 'eruption' ? 11 : 7;
      if (!P.dead && P.inv <= 0 && Math.hypot(p.x - P.x, p.y - (P.y - 6)) < rr) { p.life = 0; hurtPlayer(p.dmg, p.sx, p.sy, 160); applyBurn(p.burn, 3); }
      else if ((p.kind === 'lava' && treeNear(p.x, p.y, 5)) || p.x < MINX - 20 || p.x > MAXX + 20 || p.y < MINY - 30 || p.y > MAXY + 20) p.life = 0;
      if (Math.random() < .8) parts.push({ x: p.x, y: p.y, vx: 0, vy: -8, life: .3, max: .3, c: Math.random() < .5 ? '#ff7a1a' : '#ffd23f', s: p.kind === 'eruption' ? 3 : 2, g: 0 });
    } else if (p.kind === 'dagger') {
      p.x += p.vx * dt; p.y += p.vy * dt;
      let h = false; for (const b of boars) { if (b.dying) continue; if (Math.hypot(b.x - p.x, (b.y - 6) - p.y) < b.r + 4) { hurtBoar(b, p.dmg, p.ang, 140, '#c9d0de'); h = true; break; } }
      if (h || treeNear(p.x, p.y + 6, 4) || p.x < MINX - 10 || p.x > MAXX + 10 || p.y < MINY - 20 || p.y > MAXY + 10) p.life = 0;
    } else if (p.kind === 'mark') {
      let near = null, nd = 44;
      for (const e of boars) { if (e.dying) continue; const d = Math.hypot(e.x - p.x, e.y - 8 - p.y); if (d < nd) { nd = d; near = e; } }
      if (near) { const want = Math.atan2(near.y - 8 - p.y, near.x - p.x); p.a += clamp(angDiff(p.a, want), -3 * dt, 3 * dt); }
      p.x += Math.cos(p.a) * 300 * dt; p.y += Math.sin(p.a) * 300 * dt;
      if (near && nd < 9) {
        p.life = 0; near.markT = 5; near.markMult = MARK_MULT[Math.max(1, skLv('mark'))]; markState = { target: near, t: 5 };
        spark(near.x, near.y - 10, 10, '#ff3b30', 80, 0, TAU); sfx('mark');
      } else if (p.life <= 0) { p.life = 0; cds.mark = MARK_CD[Math.max(1, skLv('mark'))]; }
      if (Math.random() < .8) parts.push({ x: p.x, y: p.y, vx: 0, vy: 0, life: .25, max: .25, c: '#ff6b5e', s: 1, g: 0 });
    }
  }
  projs = projs.filter(p => p.life > 0);
}
function updatePuddles(dt) {
  for (const q of puddles) {
    q.t += dt;
    // pisar el charco te envenena: 8 de daño por segundo durante 3 s, empezando en ese instante
    if (!P.dead && (P.poisonT || 0) <= 0 && P.inv <= 0 && Math.hypot(P.x - q.x, P.y - q.y) < 20 * (q.s || 1)) applyPoison(8);
  }
  puddles = puddles.filter(q => q.t < q.life);
  if (P.dead) P.poisonT = 0;
  if (P.poisonT > 0) {
    P.poisonT -= dt; P.poisonTick -= dt;
    if (P.poisonTick <= 0 && P.poisonN > 0) { P.poisonTick += 1; P.poisonN--; poisonPlayer(P.poisonDmg || 8); }
  }
}
function drawProjs() {
  for (const p of projs) {
    const x = Math.round(p.x), y = Math.round(p.y);
    if (p.kind === 'web') { rect(x - 3, y - 3, 6, 6, '#e6e6f0'); rect(x - 2, y - 2, 4, 4, '#b8b8c8'); rect(x - 1, y - 1, 2, 2, '#ffffff'); rect(x - Math.round(p.vx * .04), y - Math.round(p.vy * .04), 2, 2, '#cfcfe0'); }
    else if (p.kind === 'lava') { ctx.globalAlpha = .35; circ(ctx, x, y, 7, '#ff7a1a'); ctx.globalAlpha = 1; rect(x - 3, y - 3, 6, 6, '#c2330f'); rect(x - 2, y - 4, 4, 8, '#ff7a1a'); rect(x - 1, y - 2, 2, 4, '#ffd23f'); }
    else if (p.kind === 'eruption') { ctx.globalAlpha = .35; circ(ctx, x, y, 13, '#ff7a1a'); ctx.globalAlpha = 1; rect(x - 6, y - 6, 12, 12, '#c2330f'); rect(x - 5, y - 8, 10, 16, '#ff7a1a'); rect(x - 3, y - 5, 6, 10, '#ffd23f'); rect(x - 1, y - 3, 2, 4, '#ffffff'); }
    else if (p.kind === 'dagger') { const c = Math.cos(p.ang), sn = Math.sin(p.ang); for (let i = -5; i <= 4; i++) rect(Math.round(x + c * i), Math.round(y + sn * i), 1, 1, i > 1 ? '#ffffff' : i > -2 ? '#dfe6ee' : '#7a5a34'); rect(Math.round(x - c * 3 - sn), Math.round(y - sn * 3 + c), 1, 2, '#8a6a3a'); }
    else if (p.kind === 'spike') { rect(x - 1, y - 1, 3, 3, '#9bff6a'); rect(x, y, 1, 1, '#2f7a1f'); }
    else if (p.kind === 'ink') { ctx.globalAlpha = .4; circ(ctx, x, y, 8, '#2a1a40'); ctx.globalAlpha = 1; rect(x - 4, y - 3, 8, 6, '#2a1a40'); rect(x - 2, y - 5, 4, 10, '#3a2a55'); rect(x - 1, y - 1, 2, 2, '#a07ad0'); }
    else if (p.kind === 'book') { const f = Math.floor(gt * 14) & 1; rect(x - 3, y - 3, 7, 6, '#2a1442'); rect(x - 2, y - 2, 5, 4, '#7a3fb0'); rect(x - 2, y - 3, 5, 1, '#b08aff'); rect(f ? x - 1 : x, y - 2, 1, 4, '#efe6c8'); }
    else if (p.kind === 'status') { const C = p.eff === 'poison' ? ['#2f7a1f', '#7ed957', '#d8ffc0'] : p.eff === 'burn' ? ['#a8300c', '#ff7a1a', '#ffe08a'] : ['#7a0a14', '#e8463b', '#ffc0c0']; ctx.globalAlpha = .35; circ(ctx, x, y, 9, C[1]); ctx.globalAlpha = 1; rect(x - 4, y - 4, 8, 8, C[0]); rect(x - 3, y - 3, 6, 6, C[1]); rect(x - 1, y - 2, 2, 2, C[2]); }
    else if (p.kind === 'blood') { rect(x - 3, y - 3, 6, 6, '#3a0610'); rect(x - 2, y - 3, 4, 6, '#b3121d'); rect(x - 3, y - 2, 6, 4, '#b3121d'); rect(x - 1, y - 2, 2, 2, '#ff8a8f'); }
    else { rect(x - 2, y - 2, 5, 5, '#ff3b30'); rect(x - 1, y - 1, 3, 3, '#ffd0c8'); }
  }
}
function drawSpiderFx() {
  drawBlackWaves(); drawFireFx(); drawWizFx(); drawSubFx(); drawFishFx(); drawV12Fx();
  for (const t of boars) if (t.type === 'titan') { if (t.state === 'rainWind' && t.marks) for (const m of t.marks) { ringPts(m.x, m.y, RAIN_R, '#ff4d2a', .35 + .5 * (1 - t.timer / (t.p3 === 0 && t.hp / t.max >= .5 ? 1 : .6)), 2); ringPts(m.x, m.y, RAIN_R / 2, '#ffd23f', .5, 1); } if (t.state === 'eruptWind') { const aa = Math.atan2(P.y - 6 - (t.y - 14), P.x - t.x); ctx.globalAlpha = .6; for (let i = 1; i <= 10; i++) rect(Math.round(t.x + Math.cos(aa) * i * 12) - 1, Math.round(t.y - 14 + Math.sin(aa) * i * 12) - 1, 3, 3, '#ff7a1a'); ctx.globalAlpha = 1; } if (t.state === 'p3charge') for (const c of boars) if (c.type === 'crystal' && !c.dying) for (let i = 1; i < 14; i++) { const k = i / 14; rect(Math.round(c.x + (t.x - c.x) * k), Math.round(c.y - 12 + (t.y - 30 - c.y + 12) * k), 2, 2, (Math.floor(gt * 10) + i) & 1 ? '#ff4ad8' : '#ffd8ff'); } }
  for (const q of puddles) {
    const a = clamp((q.life - q.t) / 1.2, 0, 1) * (.35 + .12 * Math.sin(q.t * 6)); ctx.globalAlpha = a;
    const qs = q.s || 1; circ(ctx, Math.round(q.x), Math.round(q.y), Math.round(19 * qs), '#3f8a2a'); circ(ctx, Math.round(q.x) - Math.round(3 * qs), Math.round(q.y) - Math.round(2 * qs), Math.round(11 * qs), '#8be35a'); ctx.globalAlpha = 1;
    if (Math.random() < .04) parts.push({ x: q.x + rand(-12, 12) * qs, y: q.y + rand(-8, 8) * qs, vx: 0, vy: -10, life: .6, max: .6, c: '#8be35a', s: 1, g: 0 });
  }
  for (const b of boars) {
    if (b.dying) continue;
    if (b.type === 'elite' && (b.state === 'leapwind' || b.state === 'leap')) ringPts(b.tx, b.ty, 18, '#ff4d2a', .35 + .4 * (1 - b.timer / .6 || 0), 2);
    if (b.type === 'bandit' && b.state === 'dashWind') { ctx.globalAlpha = .25 + .5 * (1 - b.timer / .3); for (let i = 1; i <= 8; i++) rect(Math.round(b.x + Math.cos(b.dAng) * i * 7) - 1, Math.round(b.y + Math.sin(b.dAng) * i * 7) - 3, 2, 2, '#ff4d2a'); ctx.globalAlpha = 1; }
    if (b.type === 'vamp' && b.state === 'castCircle') ringPts(b.x, b.y, 70, '#7a3fb0', .3 + .5 * (1 - b.timer / .2), 2);
    if (b.type === 'vamp' && b.state === 'castBlood') { ctx.globalAlpha = .3 + .5 * (1 - b.timer / .2); const aa = Math.atan2(P.y - 6 - (b.y - 10), P.x - b.x); for (let i = 1; i <= 6; i++) rect(Math.round(b.x + Math.cos(aa) * i * 9) - 1, Math.round(b.y - 10 + Math.sin(aa) * i * 9) - 1, 2, 2, '#ff2a3a'); ctx.globalAlpha = 1; }
    if (b.type === 'boss' && b.state === 'windup') ringPts(b.x, b.y, 46, '#ff4d2a', .3 + .4 * (1 - b.timer / .5), 2);
  }
}
function drawSpider(b) {
  const el = b.type === 'elite';
  /* La araña élite usa su hoja roja desde el primer fotograma; nunca se tiñe
     la araña normal al perder vida. Ambas hojas conservan las mismas 8×16 celdas. */
  const sheet = el ? spriteSheets.spiderBoss : spiderSheet;
  const spiderGrid = getSpriteFrameSize(sheet, 8, 16);
  if (spiderGrid) {
    const angle = ((Number.isFinite(b.face) ? b.face : 0) + TAU) % TAU;
    const direction = ((Math.round(angle / (Math.PI / 4)) % 8) + 8) % 8;
    const moving = (b.state === 'chase' && !P.dead && Math.hypot(P.x - b.x, P.y - b.y) > 22) || b.state === 'leap';
    // Ocho columnas direccionales y dieciséis filas de animación.
    const frame = moving ? Math.floor((Number(b.anim) || 0) * 5) % spiderGrid.rows : 0;
    const cellW = spiderGrid.fw, cellH = spiderGrid.fh;
    const ox = Math.round(b.x), oy = Math.round(b.y) - Math.round(b.z || 0);
    const scale = el ? 1.02 : 0.92;
    const dw = Math.round(cellW * scale), dh = Math.round(cellH * scale);
    ctx.save();
    ctx.imageSmoothingEnabled = false;
    ctx.drawImage(sheet, direction * cellW, frame * cellH, cellW, cellH,
      ox - Math.round(dw / 2), oy - dh + 5, dw, dh);
    ctx.restore();
    if (b.flash > 0) {
      ctx.globalAlpha = .35;
      rect(ox - dw / 2, oy - dh + 5, dw, dh, '#ffffff');
      ctx.globalAlpha = 1;
    }
    if (el && b.state === 'shootWind') {
      ctx.globalAlpha = .7 + .3 * Math.sin(gt * 24);
      circ(ctx, ox, oy - dh / 2, 4, '#8be35a');
      ctx.globalAlpha = 1;
    }
    return;
  }
  const oval = (x, y, rx, ry, color) => { ctx.fillStyle = color; ctx.beginPath(); ctx.ellipse(x, y, Math.max(1, rx), Math.max(1, ry), 0, 0, TAU); ctx.fill(); };
  const ox = Math.round(b.x), oy = Math.round(b.y) - Math.round(b.z || 0);
  const face = Math.cos(b.face || 0) >= 0 ? 1 : -1;
  const phase = (b.anim || 0) * (b.state === 'leap' ? 1.8 : 1);
  const step = Math.sin(phase), lift = Math.abs(Math.sin(phase)) > .45 ? 1 : 0;
  const wind = b.state === 'biteWind' || b.state === 'shootWind' || b.state === 'leapwind';
  const hurt = b.flash > 0, crouch = wind ? 2 : b.state === 'recover' ? 1 : 0;
  const shell = el ? '#782d35' : '#282638', shellLight = el ? '#c45b62' : '#514b69';
  const shellDark = el ? '#3d1721' : '#171724', leg = el ? '#4b202a' : '#171722';
  const glow = el ? '#ffd45b' : '#ff6477', eye = hurt ? '#ffffff' : glow;
  const bodyY = oy - crouch + (b.state === 'leap' ? -2 : 0);
  // Abdomen grande con placas y reflejos.
  ctx.globalAlpha = .22; circ(ctx, ox - face * 2, oy + 1, el ? 12 : 9, '#000000'); ctx.globalAlpha = 1;
  oval(ox - face * 2, bodyY - 6, el ? 10 : 8, el ? 7 : 6, shellDark);
  oval(ox - face * 2, bodyY - 7, el ? 9 : 7, el ? 6 : 5, shell);
  rect(ox - face * 5 - 1, bodyY - 10, 5, 2, shellLight);
  rect(ox - face * 3 - 2, bodyY - 7, 3, 2, el ? '#e18a7b' : '#77718e');
  // Ocho patas articuladas: segmentos superiores e inferiores alternan al caminar.
  for (let i = 0; i < 4; i++) {
    const row = i * 2, swing = ((i & 1) ? -step : step) * (b.state === 'leap' ? 2 : 1.5);
    const y = bodyY - 8 + row * 1.35 + (i % 2 ? lift : 0);
    const side = i < 2 ? -1 : 1, sx = ox + side * (5 + (i % 2) * 2);
    const reach = 5 + i * 1.5, kneeX = sx + side * (reach + swing);
    const kneeY = y - 2 + (i % 2 ? swing : -swing);
    const footX = kneeX + side * (4 + i * .5), footY = y + 2 + (wind ? -2 : 0);
    rect(Math.min(sx, kneeX), Math.round(y), Math.max(2, Math.abs(kneeX - sx) + 1), 2, leg);
    rect(Math.round(kneeX), Math.round(kneeY), Math.max(2, Math.abs(footX - kneeX) + 1), 2, leg);
    rect(Math.round(footX - side), Math.round(footY), 2, 1, shellLight);
    rect(Math.round(kneeX - side), Math.round(kneeY - 1), 2, 1, shellLight);
  }
  // Cefalotórax y cabeza.
  oval(ox + face * 4, bodyY - 7, el ? 7 : 6, 5, shellDark);
  oval(ox + face * 4, bodyY - 8, el ? 6 : 5, 4, shell);
  rect(ox + face * 2, bodyY - 11, 6, 2, shellLight);
  // Ojos en dos filas y quelíceros visibles.
  for (let i = 0; i < 3; i++) {
    const ex = ox + face * (5 + (i % 2) * 2);
    rect(ex, bodyY - 10 + Math.floor(i / 2) * 2, 2, 2, eye);
  }
  rect(ox + face * 7 - 1, bodyY - 4, 2, 3, shellDark);
  rect(ox + face * 8, bodyY - 3, 2, 2, el ? '#f0b2a1' : '#c6b6d8');
  rect(ox + face * 5, bodyY - 3, 2, 2, shellLight);
  if (el) {
    // Corona y marcas de veneno de la araña de élite.
    rect(ox - 2, bodyY - 16, 2, 4, '#d7a54b');
    rect(ox + 1, bodyY - 17, 2, 5, '#ffd45b');
    rect(ox - 1, bodyY - 6, 3, 2, '#f2b94b');
    if (b.state === 'shootWind') { ctx.globalAlpha = .7 + .3 * Math.sin(gt * 24); circ(ctx, ox + face * 9, bodyY - 3, 4, '#8be35a'); ctx.globalAlpha = 1; }
  }
}
function drawBossSpider(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y) - Math.round(b.z || 0);
  const angle = ((Number.isFinite(b.face) ? b.face : 0) + TAU) % TAU;
  const horizontal = Math.abs(Math.cos(angle)) >= .72;
    const direction = horizontal ? (Math.cos(angle) >= 0 ? 0 : 4) : (Math.round(angle / TAU * 8) & 7);
  const frame = b.state === 'chase' || b.state === 'lunge' ? (Math.floor((b.anim || 0) * 5) & 7) : 0;
  const sheet = spriteSheets.spiderBoss;
  if (sheet.complete && sheet.naturalWidth >= 8 && sheet.naturalHeight >= 16) {
    const fw = sheet.naturalWidth / 8, fh = sheet.naturalHeight / 16;
    const dw = Math.round(fw * 1.75), dh = Math.round(fh * 1.75);
    ctx.save(); ctx.imageSmoothingEnabled = false;
    if (b.hp > 0 && b.max > 0 && b.hp / b.max <= 0.2) ctx.filter = 'brightness(1.2) saturate(1.4)';
    ctx.drawImage(sheet, direction * fw, frame * fh, fw, fh, ox - Math.round(dw / 2), oy - dh + 8, dw, dh);
    ctx.restore();
    if (b.flash > 0) { ctx.globalAlpha = .35; rect(ox - dw / 2, oy - dh + 8, dw, dh, '#ffffff'); ctx.globalAlpha = 1; }
  } else {
    const rage = b.ph === 2, BD = rage ? '#7a1f1f' : '#2b2733', BL = rage ? '#b33a3a' : '#4a4258';
    rect(ox - 22, oy - 28, 44, 28, BD); rect(ox - 18, oy - 34, 36, 8, BL);
    rect(ox - 12, oy - 30, 6, 5, '#ff4d4d'); rect(ox + 6, oy - 30, 6, 5, '#ff4d4d');
  }
  if (b.state === 'cocoon' || b.state === 'cocoonIn') {
    const k = b.state === 'cocoonIn' ? clamp(1 - b.timer / .8, 0, 1) : 1;
    ctx.globalAlpha = .55 + .35 * k; circ(ctx, ox, oy - 22, Math.round(14 + 25 * k), '#e6e6f0');
    ctx.globalAlpha = .9 * k; for (let i = 0; i < 7; i++) rect(ox - 34 + i * 11, oy - 46 + (i * 5) % 14, 1, 48, '#9a9ab0'); for (let i = 0; i < 5; i++) rect(ox - 32, oy - 42 + i * 11, 64, 1, '#9a9ab0');
    ctx.globalAlpha = 1;
  }
}

/* ---------- Menús: muerte, confirmaciones, mazmorra ---------- */
let pendingLoad = 0, enterAfterSave = false, descendAfterSave = false;
function latestSlot() {
  let best = 0, bt = -1;
  for (let n = 1; n <= 3; n++) { const d = readSlot(n); if (d && d.t > bt) { bt = d.t; best = n; } }
  return best;
}
function showDeath() { ovOrigin = 'death'; openOverlay('Has muerto...', '', 'x'); showView('death'); }
function doLoad(n) {
  if (!loadGame(n)) return false;
  if (ovOrigin === 'menu') { closeOverlayOnly(); hideMenu(); } else resumeFromOverlay();
  fx.phase = 2; fx.t = 0; return true;
}
function askDungeon() {
  if (paused) return;
  dunNext = startDungeon; dunTitle = '¿Seguro que quieres bajar a la mazmorra?'; dunMsg = '';
  ovOrigin = 'dungeon'; openOverlay(dunTitle, dunMsg, 'x'); showView('dun');
}
let descNext = null, descTitle = '¿Quieres guardar la partida antes de continuar?';
function askDescend() { // piso 5 limpio: ofrece guardar antes de bajar al piso 6
  if (paused) return;  descNext = goDown; descTitle = '¿Quieres guardar la partida antes de continuar?'; ovOrigin = 'dungeon'; openOverlay(descTitle, '', 'x'); showView('desc');
}
function showDescView() { $('ovTitle').textContent = descTitle; $('ovMsg').textContent = ''; showView('desc'); }
$('dsConfirm').addEventListener('click', () => showSlots('save', false, false, true));
$('dsNo').addEventListener('click', () => { resumeFromOverlay(); if (descNext) descNext(); });
function askExitDungeon() {
  if (paused) return;
  ovOrigin = 'dungeon'; openOverlay('¿Seguro que quieres salir de la mazmorra?', '', 'x'); showView('exit');
}
$('exConfirm').addEventListener('click', () => { resumeFromOverlay(); exitDungeon(); });
$('exNo').addEventListener('click', () => resumeFromOverlay());
function dunTrack() { if (dun.kind) return dun.floor === 5 && !(dun.kind === 'desert' ? sphinxDead : yetiDead) ? 'boss' : 'dungeon'; if (dun.sub) return dun.floor === 5 && !krakenDead ? 'boss' : 'dungeon'; return dun.floor === 10 ? (bossDefeated ? 'cave' : 'boss') : 'dungeon'; }
function showDunView() { $('ovTitle').textContent = dunTitle; $('ovMsg').textContent = dunMsg; showView('dun'); }
$('dtRespawn').addEventListener('click', () => {
  const n = latestSlot();
  if (n && doLoad(n)) return;
  resetGame(); resumeFromOverlay(); setTrack('cabin'); fx.phase = 2; fx.t = 0;
});
$('dtMenu').addEventListener('click', () => goMenu());
$('lcYes').addEventListener('click', () => { if (!doLoad(pendingLoad)) { showSlots('load'); $('ovMsg').textContent = 'No se pudo cargar esa partida'; } });
$('lcNo').addEventListener('click', () => showSlots('load'));
$('dnSave').addEventListener('click', () => showSlots('save', false, true));
$('dnGo').addEventListener('click', () => { resumeFromOverlay(); (dunNext || startDungeon)(); });
$('dnNo').addEventListener('click', () => resumeFromOverlay());

/* ---------- Elder: diálogos nuevos ---------- */
const ELDER_SMITH = '¿Buscas equipo? Antes había un herrero, pero se perdió en la cueva.';
function talkElder() {
  sfx('ui');
  if (!elderMet) { elderMet = true; openDialog('Anciano', ['Bienvenido, viajero... ¿Eres nuevo aquí?']); }
  else if (smithFreed && !elderReward) { elderReward = true; gold += 50; openDialog('Anciano', ['¿Rescataste al herrero? ¡Eres un héroe! Aquí tienes una pequeña recompensa.'], () => { addText(P.x, P.y - 28, '+50 GC', '#ffd23f', 1, { life: 1.4 }); sfx('coin'); }); }
  else { const list = smithFreed ? ELDER_LINES : ELDER_LINES.concat([ELDER_SMITH]); const l = list[elderIdx % list.length]; elderIdx++; openDialog('Anciano', [l]); }
}

/* =====================================================================
   Update general
   ===================================================================== */
function update(dt) {
  gt += dt;
  dayT += dt; if (dayT >= DAY_LEN) { dayT -= DAY_LEN; dayCount++; } // el tiempo corre en todas las zonas
  if (lastGold < 0) lastGold = gold; if (gold > lastGold) stats.gold += gold - lastGold; lastGold = gold;
  if (curZone === 'forest' && !isNight() && boars.some(b => b.type === 'wolf')) boars = boars.filter(b => b.type !== 'wolf'); // los lobos solo salen de noche
  if (cine) { // cinemática del sapo: el mundo se congela salvo cámara y partículas
    updateCine(dt);
    const tx = clamp(P.x - V / 2, 0, Math.max(0, WW - V)), ty = clamp(P.y - 10 - V / 2, 0, Math.max(0, WH - V)), f = 1 - Math.exp(-6 * dt);
    cam.x += (tx - cam.x) * f; cam.y += (ty - cam.y) * f;
    for (const p of parts) { p.life -= dt; p.x += p.vx * dt; p.y += p.vy * dt; p.vy += p.g * dt; const k = Math.exp(-5 * dt); p.vx *= k; p.vy *= k; }
    parts = parts.filter(p => p.life > 0);
    for (const t of texts) { t.life -= dt; t.x += t.vx * dt; t.y += t.vy * dt; t.vy += t.g * dt; if (!t.g) t.vy *= Math.exp(-3 * dt); }
    texts = texts.filter(t => t.life > 0);
    return;
  }
  if (TOAD.flash > 0) TOAD.flash = Math.max(0, TOAD.flash - dt);
  P.atkCd = Math.max(0, P.atkCd - dt); P.dashCd = Math.max(0, P.dashCd - dt);
  P.inv = Math.max(0, P.inv - dt); P.hurtT = Math.max(0, P.hurtT - dt); P.drinkT = Math.max(0, (P.drinkT || 0) - dt);
  atkBuf = Math.max(0, atkBuf - dt); dashBuf = Math.max(0, dashBuf - dt);
  if (aTap) { aTap = false; if (nearInter && !fx.phase && !P.dead && !fishing) { atkBuf = 0; heldA = false; nearInter.fn(); } }
  if (heldA) atkBuf = Math.max(atkBuf, .05);
  const inp = (fishing || P.pullT > 0 || P.dragT > 0) ? NOINP : getInput();
  if (!P.dead) { if (dashBuf > 0) tryDash(inp); if (atkBuf > 0) tryAttack(inp); }
  updatePlayer(dt, inp);
  updateInteract();

  for (const b of boars) updateBoar(b, dt);
  // separación jugador/jabalí y jabalí/jabalí
  for (const b of boars) {
    if (b.dying) continue;
    if (b.state !== 'charge' && b.type !== 'bat' && !P.dead && P.dashT <= 0) {
      const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), m = b.r + P.r;
      if (d < m && d > .01) moveEnt(P, dx / d * (m - d), dy / d * (m - d), P.r);
    }
    for (const o of boars) {
      if (o === b || o.dying) continue;
      const dx = b.x - o.x, dy = b.y - o.y, d = Math.hypot(dx, dy);
      if (d < 14 && d > .01) { const p = (14 - d) * .25; moveEnt(b, dx / d * p, dy / d * p, b.r); }
    }
  }
  boars = boars.filter(b => !(b.dying && b.dyingT <= 0));

  // spawner
  spawnT -= dt;
  if (spawnT <= 0) {
    spawnT = rand(CFG.spawnEvery[0], CFG.spawnEvery[1]) / (curZone === 'swamp' ? 4.5 : curZone === 'ruins' ? 2 : curZone === 'forest' && isNight() ? 1.5 : 1); // pantano: ratio de generación x3 (+50% y luego x2)
    if (curZone === 'forest') { if (isNight()) { if (alive('wolf') <= WOLF_CAP - 2) spawnWolfPack(); } else if (alive('boar') < CFG.maxBoars) spawnEnemy('boar', true); } // de noche no aparecen jabalíes nuevos: salen lobos
    else if (curZone === 'cave') { if (Math.random() < .16 && alive('golem') < 2) spawnEnemy('golem', true); else if (alive('bat') < 4) spawnEnemy('bat', true); }
    else if (curZone === 'swamp') {
      const q = Math.random();
      if (q < .24) { if (aliveNear('bandit') < SWAMP_CAP.bandit) spawnSwamp('bandit', 0, true); }
      else if (q < .55) { if (aliveNear('frog') < SWAMP_CAP.frog) spawnSwamp('frog', 0, true); }
      else if (aliveNear('snake') <= SWAMP_CAP.snake - 2) spawnPack(0, true); // una manada trae 2 o 3 (sin pasar del tope)
      recycleSwamp();
    } else if (curZone === 'ruins') {
      if (Math.random() < .16) { if (alive('vamp') < RUIN_CAP.vamp) spawnSwamp('vamp', 0, true); } // poco común: solo 1 vivo
      else if (aliveNear('rat') <= RUIN_CAP.rat - 3) spawnRatPack(0, true);
      recycleSwamp();
    }
  }

  // cámara con suavizado
  const tx = clamp(P.x - V / 2, 0, Math.max(0, WW - V)), ty = clamp(P.y - 10 - V / 2, 0, Math.max(0, WH - V)), f = 1 - Math.exp(-6 * dt);
  cam.x += (tx - cam.x) * f; cam.y += (ty - cam.y) * f;

  // combo
  if (combo.n > 0) {
    combo.t -= dt; combo.pop = Math.max(0, combo.pop - dt);
    if (combo.ent) { combo.x = combo.ent.x; combo.y = combo.ent.y; }
    if (combo.t <= 0) breakCombo();
  }
  for (const g of ghosts) g.life -= dt; ghosts = ghosts.filter(g => g.life > 0);
  for (const p of parts) { p.life -= dt; p.x += p.vx * dt; p.y += p.vy * dt; p.vy += p.g * dt; const k = Math.exp(-5 * dt); p.vx *= k; p.vy *= k; }
  parts = parts.filter(p => p.life > 0);
  for (const t of texts) { t.life -= dt; t.x += t.vx * dt; t.y += t.vy * dt; t.vy += t.g * dt; if (!t.g) t.vy *= Math.exp(-3 * dt); }
  texts = texts.filter(t => t.life > 0);
  redFlash = Math.max(0, redFlash - dt);
  updateItems(dt); updateSkills(dt); updateQuakes(dt); healCd = Math.max(0, healCd - dt); updatePotions(dt); updateAlchemist(dt); updateMount(dt); updatePet(dt); updateBleedP(dt); updateLibFx(dt); updateThorns(dt); updateAir(dt); updateSubFx(dt); updateFishing(dt); updateFisherEvent(dt); updateAmbient(dt); updateProjs(dt); updateBlackWaves(dt); updateFireFx(dt); updateBurn(dt); updateVolcano(dt); updatePuddles(dt); updateDungeon(dt); updateV12(dt);
}

/* =====================================================================
   Dibujo
   ===================================================================== */
function shadow(x, y, w) {
  ctx.globalAlpha = .26; ctx.fillStyle = '#000';
  ctx.fillRect(Math.round(x - w / 2 + 2), Math.round(y) - 2, w - 4, 1);
  ctx.fillRect(Math.round(x - w / 2), Math.round(y) - 1, w, 2);
  ctx.fillRect(Math.round(x - w / 2 + 2), Math.round(y) + 1, w - 4, 1);
  ctx.globalAlpha = 1;
}

function drawPlayer(x, y, ang, fr, moving, sheathed) {
  const c = Math.cos(ang), s = Math.sin(ang);
  const dir = Math.abs(s) > Math.abs(c) ? (s > 0 ? 'D' : 'U') : 'S', m = c >= 0 ? 1 : -1;
  const walkBob = moving ? Math.round(Math.sin(gt * 18) * .7) : 0;
  const ox = Math.round(x), oy = Math.round(y) + walkBob;
  const r = (a, b, w, h, col) => { const X = (dir === 'S' && m < 0) ? -(a + w) : a; rect(ox + X, oy + b, w, h, col); };
  const HO = APP_HAIR[APPEAR.hair][0], HD = APP_HAIR[APPEAR.hair][1], SK = APP_SKIN[APPEAR.skin], TU = APP_CLOTH[APPEAR.cloth][0], TD = APP_CLOTH[APPEAR.cloth][1], BE = '#7a4a21', BO = '#5a3a22', EY = '#2a1a14', BL = '#dfe6ee', ST = APPEAR.style;
  const l1 = moving && fr ? 1 : 0, l2 = moving && !fr ? 1 : 0;
  const CPE = equip[3] && equip[3].id === 'cape', CP = '#3a6fc4', CPD = '#2a4f94', CPL = '#5b8fe0', fl = moving ? (fr ? 1 : 0) : 0;
  if (CPE && dir === 'D') { r(-8, -9, 16, 9, CP); r(-8, -9, 2, 9, CPD); r(6, -9, 2, 9, CPD); r(-8, -1, 16, 1, CPD); r(-6, -3, 1, 3, CPL); r(5, -3, 1, 3, CPL); } // detrás del jugador
  if (CPE && dir === 'S') { r(-9 - fl, -9, 6 + fl, 9, CP); r(-9 - fl, -9, 6 + fl, 1, CPL); r(-9 - fl, -1, 6 + fl, 1, CPD); r(-8 - fl, -6, 1, 5, CPD); }
  // piernas
  r(-4, -2 - l1, 3, 2 + l1, BO); r(1, -2 - l2, 3, 2 + l2, BO);
  // túnica
  r(-5, -7, 10, 5, TU); r(-5, -3, 10, 1, BE); r(-5, -7, 2, 5, TD);
  // brazos
  r(-7, -7, 2, 3, TU); r(-7, -4, 2, 2, SK); r(5, -7, 2, 3, TU); r(5, -4, 2, 2, SK);
  // armadura equipada (cuero o acero): peto y hombreras sobre la túnica
  const AR = equip[2] ? equip[2].id : null;
  if (AR === 'armor' || AR === 'armor2' || AR === 'armor3') {
    const go = AR === 'armor3', st = AR !== 'armor', B = go ? '#3b2f4a' : st ? '#aeb8c6' : '#8a5a2b', Dk = go ? '#1f1830' : st ? '#6f7a8a' : '#5e3b1b', Lt = go ? '#6a4f8a' : st ? '#e3eaf3' : '#b07a40', Dt = go ? '#b3243a' : st ? '#4a5361' : '#d9b97a', pw = st ? 4 : 3;
    r(-5, -7, 10, 4, B); r(-5, -7, 10, 1, Lt); r(-5, -4, 10, 1, Dk);
    r(-5 - pw, -8, pw, 3, B); r(-5 - pw, -8, pw, 1, Lt); r(-5 - pw, -6, pw, 1, Dk);
    r(5, -8, pw, 3, B); r(5, -8, pw, 1, Lt); r(5, -6, pw, 1, Dk);
    if (dir === 'D') { r(3, -6, 2, 2, Dk); if (st) { r(0, -7, 1, 4, Lt); r(-4, -5, 3, 1, Dk); r(1, -5, 3, 1, Dk); r(-4, -6, 1, 1, Dt); r(3, -6, 1, 1, Dt); } else { r(0, -7, 1, 4, Dk); r(-1, -6, 3, 1, Dt); r(-1, -4, 3, 1, Dt); } }
    else if (dir === 'U') { r(0, -7, 1, 4, Dk); r(3, -6, 2, 2, Dk); if (st) { r(-4, -5, 3, 1, Dk); r(1, -5, 3, 1, Dk); } else r(-3, -5, 6, 1, Dt); }
    else { r(-5, -6, 3, 3, Dk); if (st) r(1, -6, 3, 1, Lt); else r(1, -5, 3, 1, Dt); }
  }
  if (CPE && dir === 'U') { r(-6, -9, 12, 8, CP); r(-6, -9, 12, 1, CPL); r(-6, -2, 12, 1, CPD); r(-6, -9, 2, 8, CPD); r(4, -9, 2, 8, CPD); r(-1, -8, 1, 6, CPD); r(2, -7, 1, 5, CPD); } // sobre la armadura, por la espalda
  if (CPE && dir === 'S') { r(-5, -8, 3, 3, CP); r(-5, -8, 3, 1, CPL); }
  if (CPE && dir === 'D') { r(-4, -8, 8, 1, CPL); r(-1, -8, 2, 2, '#d9b97a'); } // cuello y broche
  if (dir === 'D') {
    r(-4, -13, 8, 6, SK); r(-5, -16, 10, 4, HO); r(-5, -13, 2, 3, HO); r(3, -13, 2, 3, HO); r(-4, -13, 3, 1, HD);
    r(-3, -10, 1, 2, EY); r(2, -10, 1, 2, EY);
    if (ST === 1) { r(-6, -13, 2, 9, HO); r(4, -13, 2, 9, HO); r(-6, -5, 2, 1, HD); r(4, -5, 2, 1, HD); }
    if (ST === 2) { r(-4, -18, 2, 2, HO); r(-1, -19, 2, 3, HO); r(2, -18, 2, 2, HO); }
    if (sheathed) { r(7, -7, 1, 5, BE); r(7, -8, 1, 1, BL); }
  } else if (dir === 'U') {
    r(-5, -16, 10, 9, HO); r(-5, -9, 10, 2, HD); r(-2, -14, 4, 1, HD);
    if (ST === 1) { r(-5, -9, 10, 7, HO); r(-5, -3, 10, 1, HD); }
    if (ST === 2) { r(-4, -18, 2, 2, HO); r(-1, -19, 2, 3, HO); r(2, -18, 2, 2, HO); }
    if (sheathed) { r(-1, -12, 2, 8, BE); r(-1, -13, 2, 1, BL); }
  } else {
    r(-5, -16, 10, 4, HO); r(-5, -13, 5, 6, HO); r(-1, -13, 6, 6, SK); r(-1, -13, 4, 1, HD); r(3, -10, 1, 2, EY);
    if (ST === 1) { r(-5, -13, 4, 10, HO); r(-5, -4, 4, 1, HD); }
    if (ST === 2) { r(-3, -18, 2, 2, HO); r(0, -19, 2, 3, HO); r(3, -18, 2, 2, HO); }
    if (sheathed) { r(-8, -8, 1, 6, BE); r(-8, -9, 1, 1, BL); }
  }
  // escudo de acero equipado: en el brazo, delante del cuerpo
  if (equip[1] && equip[1].id === 'shield') {
    const SD = '#3f4856', SB = '#aeb8c6', SL = '#e3eaf3', SM = '#6f7a8a', SG = '#d9b97a';
    if (dir === 'S') { // de lado: placa estrecha delante del torso
      r(-1, -8, 5, 8, SD); r(0, -7, 3, 6, SB); r(0, -7, 1, 6, SL); r(1, -5, 2, 2, SM); r(1, -5, 1, 1, SL);
    } else {
      const W = [7, 7, 7, 7, 6, 5, 4, 2], cx = dir === 'D' ? -9 : 9, back = dir === 'U';
      W.forEach((w, i) => r(cx - (w >> 1), -12 + i, w, 1, SD));                                          // contorno
      W.forEach((w, i) => { if (i > 0 && i < W.length - 1) r(cx - (w >> 1) + 1, -12 + i, w - 2, 1, back ? SM : SB); });
      if (!back) { r(cx - 3, -11, 1, 4, SL); r(cx - 1, -10, 3, 3, SM); r(cx, -9, 1, 1, SG); }             // brillo y umbo
      else { r(cx - 2, -10, 5, 1, SG); r(cx - 2, -7, 5, 1, SG); }                                          // correas (vista trasera)
    }
  }
}

function drawBoar(b) {
  if ((!b.type || b.type === 'boar') && drawBoarPixor(b)) return;
  if (b.type === 'bat') return drawBat(b);
  if (b.type === 'golem') return drawGolem(b);
  if (b.type === 'spider' || b.type === 'elite') return drawSpider(b);
  if (boarAsleep(b)) drawZzz(b);
  if (b.type === 'boss') return drawBossSpider(b);
  if (b.type === 'wolf') return drawWolf(b);
  if (V12DR[b.type]) return V12DR[b.type](b);
  if (b.type === 'meteor') return drawMeteor(b);
  if (b.type === 'fireel') return drawFireEl(b);
  if (b.type === 'obsgolem') return drawObsGolem(b);
  if (b.type === 'titan') return drawTitan(b);
  if (b.type === 'crystal') return drawCrystal(b);
  if (b.type === 'frog') return drawFrog(b);
  if (b.type === 'snake') return drawSnake(b);
  if (b.type === 'bandit') return drawBandit(b);
  if (b.type === 'rat') return drawRat(b);
  if (b.type === 'vamp') return drawVamp(b);
  if (b.type === 'wizard') return drawWizard(b);
  if (b.type === 'crab') return drawCrab(b);
  if (b.type === 'puffer') return drawPuffer(b);
  if (b.type === 'squid') return drawSquid(b);
  if (b.type === 'shark') return drawShark(b);
  if (b.type === 'kraken') return drawKraken(b);
  if (b.type === 'spectre' || b.type === 'darkspectre') return drawSpectre(b);
  const m = Math.cos(b.face) >= 0 ? 1 : -1, ox = Math.round(b.x), oy = Math.round(b.y);
  const r = (a, bb, w, h, c) => { const X = m < 0 ? -(a + w) : a; rect(ox + X, oy + bb, w, h, c); };
  const FU = '#7a4a2b', FD = '#5c3520', FL = '#9a6238', SN = '#d39b8a', TK = '#fff3d6', BR = '#2f1c10', HF = '#2a1a12';
  const fr = Math.floor(b.anim) & 1, angry = b.state === 'charge' || b.state === 'windup';
  const wob = (b.state === 'recover') ? (Math.floor(b.t * 20) & 1) : 0;
  // patas
  r(6, -4 - fr, 3, 4 + fr, FD); r(2, -4 - (1 - fr), 3, 4 + (1 - fr), FU);
  r(-8, -4 - (1 - fr), 3, 4 + (1 - fr), FD); r(-4, -4 - fr, 3, 4 + fr, FU);
  r(6, -1, 3, 1, HF); r(-8, -1, 3, 1, HF);
  // cuerpo
  r(-11, -13 + wob, 19, 9, FU); r(-9, -13 + wob, 15, 2, FL); r(-9, -5 + wob, 17, 2, FD); r(-12, -12 + wob, 2, 7, FD);
  r(-9, -15 + wob, 3, 2, BR); r(-5, -16 + wob, 3, 3, BR); r(-1, -15 + wob, 3, 2, BR); r(3, -14 + wob, 3, 1, BR);
  r(-14, -13, 2, 1, BR); r(-15, -14, 1, 2, BR);
  // cabeza
  r(7, -12 + wob, 6, 8, FU); r(13, -9 + wob, 3, 4, SN); r(15, -8 + wob, 1, 1, FD);
  r(12, -6 + wob, 3, 1, TK); r(14, -7 + wob, 1, 1, TK); r(7, -14 + wob, 3, 3, FD);
  r(9, -11 + wob, 3, 1, FD);
  r(10, -10 + wob, 1, 1, angry ? '#ff2b2b' : '#111111');
}

function drawSlash() {
  if (P.atkT < 0) return;
  const u = clamp(P.atkT / CFG.slashT, 0, 1), e = 1 - Math.pow(1 - u, 2);
  const sweep = 2.5, s0 = P.atkDir - sweep / 2 * P.atkSide, cur = s0 + sweep * P.atkSide * e;
  const cx = P.x, cy = P.y - 8, n = 16;
  for (let i = 0; i <= n; i++) {
    const t = i / n, a = s0 + (cur - s0) * t, th = 1 + Math.round(t * 3);
    ctx.globalAlpha = .25 + .75 * t * (1 - u * .5);
    for (let k = 0; k < th; k++) { const rr = 17 + k * 2; rect(cx + Math.cos(a) * rr - 1, cy + Math.sin(a) * rr - 1, 2, 2, fireOn() ? (t > .7 ? '#ffe07a' : '#ff6a1a') : (t > .7 ? '#ffffff' : '#bfe8ff')); }
  }
  ctx.globalAlpha = 1;
  for (let rr = 6; rr <= 22; rr += 2) rect(cx + Math.cos(cur) * rr - 1, cy + Math.sin(cur) * rr - 1, 2, 2, rr < 9 ? '#8b5a2b' : rr > 19 ? (fireOn() ? '#ffd23f' : '#ffffff') : (fireOn() ? '#ff8a3d' : '#dfe6ee'));
}

function drawBoarOverlay(b) {
  const x = Math.round(b.x), y = Math.round(b.y) - (V12OFF[b.type] !== undefined ? V12OFF[b.type] : b.type === 'bat' ? 14 : b.type === 'golem' ? 10 : b.type === 'boss' ? 14 : b.type === 'elite' ? 2 : b.type === 'bandit' ? 6 : b.type === 'vamp' ? 10 : b.type === 'kraken' ? 34 : b.type === 'wizard' ? 16 : b.type === 'shark' ? 10 : (b.type === 'puffer' || b.type === 'squid') ? 8 : b.type === 'crab' ? 8 : (b.type === 'spectre' || b.type === 'darkspectre') ? 6 : b.type === 'titan' ? 34 : b.type === 'obsgolem' ? 10 : b.type === 'fireel' ? 4 : 0);
  if (b.dying) return;
  if (b.hp < b.max) {
    rect(x - 12, y - 24, 24, 4, '#14100e'); rect(x - 11, y - 23, 22, 2, '#5a1a1a');
    rect(x - 11, y - 23, Math.round(22 * b.ghost), 2, '#f6e7c1');
    rect(x - 11, y - 23, Math.round(22 * b.hp / b.max), 2, '#e8463b');
  }
  if (b.state === 'windup') drawText('!', x, y - 30 - (Math.floor(b.t * 14) & 1), 2, '#ff3b30');
  if (b.markT > 0) drawText('X', x + 14, y - 18, 1, '#ff3b30');
  if (b.state === 'confused') {
    for (let i = 0; i < 3; i++) { const a = b.t * 5 + i * 2.09; rect(x + Math.cos(a) * 9 - 1, y - 18 + Math.sin(a) * 3, 2, 2, i === 0 ? '#ffffff' : '#ffd23f'); }
  }
  // indicador sutil de backstab
  const d = Math.hypot(b.x - P.x, b.y - P.y);
  if (d < 90 && !P.dead && backstabValid(b)) {
    const win = P.dashT > 0 || (gt - P.dashEndAt) <= CFG.backWindow;
    if (win || P.dashCd <= 0) {
      const pulse = win ? (Math.floor(gt * 12) & 1) : 0, cy = y - 29, col = win ? '#ffd23f' : '#ffffff';
      ctx.globalAlpha = win ? 1 : .4;
      rect(x - 1, cy - 2 - pulse, 3, 1, col); rect(x - 2, cy - 1 - pulse, 5, 1, col); rect(x - 3, cy - pulse, 7, 1, col);
      rect(x - 2, cy + 1 - pulse, 5, 1, col); rect(x - 1, cy + 2 - pulse, 3, 1, col);
      ctx.globalAlpha = 1;
    }
  }
}

function render() {
  const TS = curMap.tspr || treeSprites;
  const sx = shake > .2 ? Math.round((Math.random() * 2 - 1) * shake) : 0, sy = shake > .2 ? Math.round((Math.random() * 2 - 1) * shake) : 0;
  const cx = Math.round(cam.x), cy = Math.round(cam.y);
  ctx.setTransform(RENDER_SCALE, 0, 0, RENDER_SCALE, (-cx + sx) * RENDER_SCALE, (-cy + sy) * RENDER_SCALE);
  ctx.fillStyle = '#1a2a1c'; ctx.fillRect(cx - 8, cy - 8, V + 16, V + 16);
  // suelo
  if (curZone === 'cabin') ctx.drawImage(cabinBG, 0, 0);
  else if (curZone === 'house') ctx.drawImage(houseImg(), 0, 0);
  else for (let ty = Math.floor(cy / 32); ty <= Math.floor((cy + V) / 32); ty++)
    for (let tx = Math.floor(cx / 32); tx <= Math.floor((cx + V) / 32); tx++) {
      if (tx < 0 || ty < 0 || tx >= WW / 32 || ty >= WH / 32) continue;
      ctx.drawImage((curMap.tileFn ? curMap.tileFn(tx) : curTiles)[(((tx * 73856093) ^ (ty * 19349663)) >>> 0) % 3], tx * 32, ty * 32);
    }
  for (const f of curMap.floor) if (f.pre) f.draw(f.x, f.y);
  for (const d of decor) if (d.x > cx - 6 && d.x < cx + V + 6 && d.y > cy - 6 && d.y < cy + V + 6) drawDecor(d);
  for (const f of curMap.floor) if (!f.pre) f.draw(f.x, f.y);
  for (const sh of shocks) drawShock(sh);
  for (const sm of smashes) drawSmash(sm);
  drawGroundFx(); drawSpiderFx();

  // lista visible
  const vis = [];
  for (const t of trees) if (t.x > cx - 30 && t.x < cx + V + 30 && t.y > cy && t.y < cy + V + 60 && !t.noDraw && !t.gone) vis.push({ k: 't', y: t.y, o: t });
  for (const b of boars) vis.push({ k: 'b', y: b.y, o: b });
  for (const it of items) vis.push({ k: 'i', y: it.y, o: it });
  vis.push({ k: 'p', y: P.y, o: P });
  if (groveLan.connected) for (const player of Object.values(groveLan.players)) if (player && player.zone === curZone) vis.push({ k: 'remote', y: player.y, o: player });
  if (curZone === 'forest' && (alchStage === 1 || alchWalking)) vis.push({ k: 'n', y: ALCH.y, o: ALCH });
  if (mountEnt) vis.push({ k: 'n', y: mountEnt.y, o: mountEnt });
  if (P.mount) { RIDE.x = P.x; RIDE.y = P.y; vis.push({ k: 'n', y: P.y - .2, o: RIDE }); }
  if (pet && !P.mount) vis.push({ k: 'n', y: pet.y, o: pet });
  vis.sort((a, b) => a.y - b.y);
  // sombras
  for (const v of vis) {
    if (v.k === 't') { if (!(v.o.hideShadow && v.o.hideShadow())) shadow(v.o.x, v.o.y, v.o.sw || 20); }
    else if (v.k === 'b') { if (!v.o.dying) shadow(v.o.x, v.o.y, v.o.type === 'golem' ? 30 : v.o.type === 'bat' ? 10 : v.o.type === 'frog' ? 14 : v.o.type === 'snake' ? 16 : v.o.type === 'bandit' ? 14 : v.o.type === 'rat' ? 12 : v.o.type === 'wolf' ? 16 : v.o.type === 'meteor' ? 9 : v.o.type === 'fireel' ? 12 : v.o.type === 'obsgolem' ? 24 : v.o.type === 'titan' ? 40 : v.o.type === 'crystal' ? 10 : v.o.type === 'vamp' ? 18 : v.o.type === 'kraken' ? 26 : v.o.type === 'wizard' ? 22 : v.o.type === 'shark' ? 14 : (v.o.type === 'puffer' || v.o.type === 'squid' || v.o.type === 'crab') ? 8 : (v.o.type === 'spectre' || v.o.type === 'darkspectre') ? 10 : 26); }
    else if (v.k === 'i') shadow(v.o.x, v.o.y, 8);
    else if (v.k === 'n') shadow(v.o.x, v.o.y, v.o.sw || 12);
    else if (v.k === 'remote') shadow(v.o.x, v.o.y, 12);
    else shadow(P.x, P.y, 12);
  }
  // fantasmas del dash
  for (const g of ghosts) { ctx.globalAlpha = g.life / .2 * .45; TINT = '#8fe3ff'; drawPlayer(g.x, g.y, g.ang, 0, false, false); TINT = null; }
  ctx.globalAlpha = 1;

  const ents = [P].concat(boars.filter(b => !b.dying));
  for (const v of vis) {
    if (v.k === 't') {
      const t = v.o; let occ = false;
      if (t.draw) { t.draw(t); continue; }
      if (t.spr) {
        if (t.fade && P.y < t.y && Math.abs(P.x - t.x) < t.fade && P.y > t.y - 100) ctx.globalAlpha = .55;
        ctx.drawImage(t.spr, Math.round(t.x - t.ox), Math.round(t.y - t.oy)); ctx.globalAlpha = 1; continue;
      }
      for (const e of ents) if (e.y < t.y && Math.abs(e.x - t.x) < 17 && e.y > t.y - 44 && e.y - 16 < t.y - 10) { occ = true; break; }
      if (occ) ctx.globalAlpha = .5;
      if (t.wob > 0) {
        const k = t.wob / .5, sk = Math.sin(t.wob * 38) * .09 * k * t.wdir;
        ctx.save(); ctx.translate(Math.round(t.x), Math.round(t.y)); ctx.transform(1, 0, sk, 1, 0, 0);
        ctx.drawImage(TS[t.v], -20, -46); ctx.restore();
      } else ctx.drawImage(TS[t.v], Math.round(t.x - 20), Math.round(t.y - 46));
      ctx.globalAlpha = 1;
    } else if (v.k === 'i') {
      drawItem(v.o);
    } else if (v.k === 'n') {
      v.o.draw(v.o);
    } else if (v.k === 'b') {
      const b = v.o;
      if (b.dying) {
        const k = 1 - b.dyingT / .55;
        ctx.save(); ctx.translate(Math.round(b.x), Math.round(b.y)); ctx.scale(1 + k * .25, Math.max(.05, 1 - k)); ctx.translate(-Math.round(b.x), -Math.round(b.y));
        ctx.globalAlpha = 1 - k; TINT = k < .25 ? '#ffffff' : null; drawBoar(b); TINT = null; ctx.restore(); ctx.globalAlpha = 1;
      } else {
        TINT = b.flash > 0 ? '#ffffff' : null; drawBoar(b); TINT = null;
      }
    } else if (v.k === 'remote') {
      const old = { skin: APPEAR.skin, hair: APPEAR.hair, cloth: APPEAR.cloth, style: APPEAR.style };
      Object.assign(APPEAR, v.o.appearance || {});
      drawPlayer(v.o.x, v.o.y, v.o.ang || 0, v.o.anim || 0, !!v.o.moving, true);
      Object.assign(APPEAR, old);
      ctx.save(); ctx.font = 'bold 6px sans-serif'; ctx.textAlign = 'center'; ctx.lineWidth = 1.5; ctx.strokeStyle = '#101a14'; ctx.fillStyle = '#ffffff';
      const tag = String(v.o.name || 'Invitado').slice(0,18); ctx.strokeText(tag, v.o.x, v.o.y - 27); ctx.fillText(tag, v.o.x, v.o.y - 27); ctx.restore();
    } else {
      if (P.hurtT > 0 && (Math.floor(gt * 16) & 1)) ctx.globalAlpha = .35;
      if (P.dead) ctx.globalAlpha = .6;
      TINT = P.hurtT > .8 ? '#ff7b6e' : null;
      drawPlayer(P.x, P.y - (P.mount ? 7 : 0), P.ang, Math.floor(P.anim) & 1, !P.mount && P.speed > 8 && P.dashT <= 0, P.atkT < 0);
      if (groveCharacterName) { ctx.save(); ctx.font = 'bold 6px sans-serif'; ctx.textAlign = 'center'; ctx.lineWidth = 1.5; ctx.strokeStyle = '#101a14'; ctx.fillStyle = '#ffffff'; const ownTag = String(groveCharacterName).slice(0,18); ctx.strokeText(ownTag, P.x, P.y - (P.mount ? 34 : 27)); ctx.fillText(ownTag, P.x, P.y - (P.mount ? 34 : 27)); ctx.restore(); }
      TINT = null; ctx.globalAlpha = 1; if (inWater()) drawSwimFx(P.x, P.y); drawFireSword(P.x, P.y - (P.mount ? 7 : 0), P.ang);
    }
  }
  drawSlash();
  for (const b of boars) drawBoarOverlay(b);
  drawPrompt();
  drawChestGlow();
  drawDrink();
  drawProjs(); drawThorns();

  // partículas
  for (const p of parts) { ctx.globalAlpha = clamp(p.life / p.max * 1.5, 0, 1); rect(p.x, p.y, p.s, p.s, p.c); }
  ctx.globalAlpha = 1;
  // textos
  for (const t of texts) { ctx.globalAlpha = clamp(t.life / t.max * 2.5, 0, 1); drawText(t.str, t.x, t.y, t.sc, t.color); }
  ctx.globalAlpha = 1;
  // combo
  if (combo.n >= 2) {
    const base = combo.n >= 10 ? 3 : 2, sc = combo.pop > 0 ? base + 1 : base, col = comboColor(combo.n);
    const x = Math.round(combo.x), y = Math.round(combo.y) - 40;
    drawText('x' + combo.n, x, y, sc, col);
    const w = 20, f = clamp(combo.t / CFG.comboTime, 0, 1);
    rect(x - w / 2 - 1, y + 3 * sc / 2 + 5, w + 2, 4, '#0e0a08'); rect(x - w / 2, y + 3 * sc / 2 + 6, Math.round(w * f), 2, col);
  }
  // destello al recibir daño
  ctx.setTransform(RENDER_SCALE, 0, 0, RENDER_SCALE, 0, 0);
  drawScreenFx();
  if (redFlash > 0) { ctx.fillStyle = `rgba(255,40,30,${redFlash / .25 * .28})`; ctx.fillRect(0, 0, V, V); }
}

/* =====================================================================
   HUD
   ===================================================================== */
const hpFill = $('hpFill'), hpGhostEl = $('hpGhost'), hpText = $('hpText'), bA = $('bA'), bD = $('bD'), xpFill = $('xpFill'), xpLbl = $('xpLbl'), bInvBtn = $('bInv'), potionEl = $('potion'), potionT = $('potionT'), poisonEl = $('poison'), poisonTe = $('poisonT');
let aReady = true, dReady = true;
function pulseBtn(el) { el.classList.remove('pulse'); void el.offsetWidth; el.classList.add('pulse'); }
function updateHUD(dtR) {
  const f = P.hp / P.max;
  hpGhost += (f - hpGhost) * (1 - Math.exp(-3 * dtR)); if (hpGhost < f) hpGhost = f;
  hpFill.style.width = (f * 100) + '%'; hpGhostEl.style.width = (hpGhost * 100) + '%';
  hpFill.classList.toggle('low', f <= .3 && f > 0);
  hpText.textContent = Math.ceil(P.hp);
  const pa = 1 - P.atkCd / CFG.atkCd, pd = 1 - P.dashCd / (P.dashCdMax || CFG.dashCd);
  bA.style.setProperty('--p', pa); bD.style.setProperty('--p', pd);
  bA.classList.toggle('cd', pa < 1); bD.classList.toggle('cd', pd < 1);
  if (!aReady && pa >= 1) pulseBtn(bA); if (!dReady && pd >= 1) pulseBtn(bD);
  aReady = pa >= 1; dReady = pd >= 1;
  const need = xpNeed(P.lvl), prev = P.lvl > 1 ? xpNeed(P.lvl - 1) : 0, lbl = 'Nv. ' + P.lvl + ' · ' + Math.floor(P.xp) + '/' + need;
  xpFill.style.width = clamp((P.xp - prev) / (need - prev) * 100, 0, 100) + '%';
  if (lbl !== xpLblTxt) { xpLblTxt = lbl; xpLbl.textContent = lbl; }
  bInvBtn.classList.toggle('pts', canSpendSP() || upg.heart === 1 || upg.core === 1 || upg.spell === 1 || upg.lung === 1 || upg.fur === 1 || upg.wis === 1); // PH por gastar o mejoras permanentes por consumir
  potionEl.classList.toggle('on', healCd > 0);
  for (const id of POT_IDS) { const el = pbadgeEls[id], cd = potCd[id], bf = potBuff[id], on = cd > 0 || bf > 0; el.classList.toggle('on', on); el.classList.toggle('gray', bf <= 0 && cd > 0); if (on) { const t = String(Math.ceil(bf > 0 ? bf : cd)); if (el.lastChild.textContent !== t) el.lastChild.textContent = t; } }
  bQ.classList.toggle('cdg', !!quickId && !!ITEMS[quickId].pot && potCd[quickId] > 0);
  updateBubbles(); updateFreezeHud(); $('bleed').classList.toggle('on', P.bleedT > 0); if (P.bleedT > 0) $('bleedT').textContent = String(Math.ceil(P.bleedT));
  poisonEl.classList.toggle('on', P.poisonT > 0);
  $('burn').classList.toggle('on', P.burnT > 0); if (P.burnT > 0) $('burnT').textContent = String(Math.ceil(P.burnT));
  if (P.poisonT > 0) { const pt = String(Math.ceil(P.poisonT)); if (pt !== poisonTxt) { poisonTxt = pt; poisonTe.textContent = pt; } }
  if (healCd > 0) { const tt = String(Math.ceil(healCd)); if (tt !== potionTxt) { potionTxt = tt; potionT.textContent = tt; } }
  for (let i = 0; i < 3; i++) {
    const id = slotH[i], el = hBtns[i]; let ready = true;
    if (!id) { el.style.setProperty('--p', 1); el.classList.remove('cd'); }
    else {
      const act = skActive(id), on = act >= 0, p = on ? act : 1 - (cds[id] || 0) / Math.max(.01, skCd(id));
      el.style.setProperty('--p', p); el.classList.toggle('cd', p < 1 && !on); ready = p >= 1 || on;
    }
    if (!hReady[i] && ready && id) pulseBtn(el);
    hReady[i] = ready;
  }
}

/* =====================================================================
   Objetos, habilidades e inventario
   ===================================================================== */
const ITEMS = {
  apple: { name: 'Manzana', heal: 30, cd: 5, buy: 10, desc: 'Recupera 30 HP · espera 5 s' },
  potion: { name: 'Poción de Vitalidad', heal: 100, cd: 20, buy: 30, desc: 'Recupera 100 HP · espera 20 s' },
  sword: { name: 'Espada de madera', kind: 'equip', slot: 'weapon', atk: 3, buy: 50, dur: 100, stack: false, desc: '+3 ATK (daño base)' },
  armor: { name: 'Armadura de cuero', kind: 'equip', slot: 'armor', def: 2, buy: 60, dur: 50, stack: false, desc: '+2 DEF (daño recibido)' },
  map: { name: 'Mapa', kind: 'map', stack: false, desc: 'Muestra tu ubicación actual.' },
  sword2: { name: 'Espada de Acero', kind: 'equip', slot: 'weapon', atk: 5, buy: 300, dur: 300, stack: false, desc: '+5 ATK (daño base)' },
  armor2: { name: 'Armadura de Acero', kind: 'equip', slot: 'armor', def: 5, buy: 350, dur: 200, stack: false, desc: '+5 DEF (daño recibido)' },
  amulet: { name: 'Amuleto de Vida', kind: 'equip', slot: 'acc', hp: 15, buy: 250, stack: false, desc: '+15 HP Máx' },
  cape: { name: 'Capa de Explorador', kind: 'equip', slot: 'cape', dashCd: .2, buy: 250, dur: 300, stack: false, desc: '-20% enfriamiento del Dash' },
  shield: { name: 'Escudo de Acero', kind: 'equip', slot: 'offhand', def: 3, block: .15, buy: 400, dur: 200, stack: false, desc: '+3 DEF · 15% de bloquear (recibes 50% del daño)' },
  sword3: { name: 'Espada Sanguinaria', kind: 'equip', slot: 'weapon', atk: 7, buy: 500, fang: 2, dur: 300, bleedSword: .2, stack: false, desc: '+7 ATK · 20% de aplicar Sangrado' },
  armor3: { name: 'Armadura Gótica', kind: 'equip', slot: 'armor', def: 8, buy: 600, fang: 3, dur: 250, bleedArmor: .2, stack: false, desc: '+8 DEF · 20% de aplicar Sangrado a quien te ataque' },
  ring: { name: 'Anillo Sanguíneo', kind: 'equip', slot: 'acc', killHeal: 3, buy: 300, fang: 1, stack: false, desc: 'Al derrotar a un enemigo, cura +3 HP (se acumula con dos anillos)' },
  fang: { name: 'Colmillo de Vampiro', kind: 'mat', sell: 80, desc: 'Material de crafteo' },
  antidote: { name: 'Antídoto', kind: 'pot', pot: 1, bd: 5, buy: 50, desc: 'Inmune al veneno por 5 s · espera 10 s' },
  fireproof: { name: 'Poción Ignífuga', kind: 'pot', pot: 1, bd: 5, buy: 100, desc: 'Inmune al fuego por 5 s · espera 10 s' },
  strength: { name: 'Poción de Fuerza', kind: 'pot', pot: 1, bd: 60, buy: 800, desc: '+3 ATK por 1 minuto · espera 10 s' },
  luck: { name: 'Poción de Suerte', kind: 'pot', pot: 1, bd: 60, buy: 800, desc: '+20% de XP de los enemigos por 1 minuto · espera 10 s' },
  whistleBoar: { name: 'Silbato de Jabalí', kind: 'whistle', mount: 'boar', stack: false, buy: 700, desc: 'Llamas a un jabalí de montura.' },
  whistleSlime: { name: 'Silbato de Slime', kind: 'whistle', mount: 'slime', stack: false, buy: 1000, desc: 'Llamas a un slime de montura.' },
  rod1: { name: 'Caña Básica', kind: 'rod', rod: 1, stack: false, buy: 200, desc: '60% Común · 30% Raro · 10% Épico' },
  rod2: { name: 'Caña Reforzada', kind: 'rod', rod: 2, stack: false, buy: 500, desc: '45% Común · 35% Raro · 20% Épico' },
  rod3: { name: 'Caña Épica', kind: 'rod', rod: 3, stack: false, buy: 1000, desc: '60% Raro · 30% Épico · 10% Legendario' },
  bait: { name: 'Cebo', kind: 'mat', buy: 10, desc: 'Se consume 1 por cada lanzamiento de caña' },
  sardine: { name: 'Sardina', heal: 10, cd: 10, sell: 20, desc: 'Recupera 10 HP · espera 10 s' },
  anchovy: { name: 'Anchoa', heal: 10, cd: 10, sell: 15, desc: 'Recupera 10 HP · espera 10 s' },
  trout: { name: 'Trucha', heal: 15, cd: 10, sell: 25, desc: 'Recupera 15 HP · espera 10 s' },
  salmon: { name: 'Salmón', heal: 20, cd: 10, sell: 50, desc: 'Recupera 20 HP · espera 10 s' },
  tuna: { name: 'Atún', heal: 20, cd: 10, sell: 60, desc: 'Recupera 20 HP · espera 10 s' },
  fpuffer: { name: 'Pez Globo', heal: -20, cd: 10, sell: 70, desc: 'Quita 20 HP si te lo comes · espera 10 s' },
  swordfish: { name: 'Pez Espada', kind: 'equip', slot: 'weapon', atk: 3, stack: false, sell: 120, desc: '+3 ATK' },
  moonfish: { name: 'Pez Luna', kind: 'mat', sell: 10, desc: 'Quizás es mejor atraparlo de noche' },
  moonfishN: { name: 'Pez Luna', kind: 'mat', glow: 1, sell: 160, desc: 'Está en su forma reluciente' },
  rainbow: { name: 'Pez Arcoíris', kind: 'mat', sell: 300, desc: 'Un pez legendario de mil colores' },
  golden: { name: 'Pez Dorado', kind: 'mat', sell: 500, desc: 'Un pez legendario que brilla como el oro' }
};
const ICON = {
  map: '<svg viewBox="0 0 12 10" shape-rendering="crispEdges"><rect x="0" y="1" width="12" height="8" fill="#e9d9a6"/><rect x="0" y="1" width="12" height="1" fill="#a08a4a"/><rect x="0" y="8" width="12" height="1" fill="#a08a4a"/><rect x="4" y="2" width="1" height="6" fill="#c9b57a"/><rect x="8" y="2" width="1" height="6" fill="#c9b57a"/><g fill="#c23a1d"><rect x="2" y="6" width="2" height="1"/><rect x="5" y="4" width="2" height="1"/><rect x="9" y="3" width="1" height="1"/><rect x="10" y="5" width="1" height="1"/></g></svg>',
  apple: '<svg viewBox="0 0 8 8" shape-rendering="crispEdges"><rect x="3" y="0" width="1" height="2" fill="#5a3a22"/><rect x="4" y="1" width="2" height="1" fill="#3fae4a"/><rect x="1" y="2" width="6" height="1" fill="#d94b3d"/><rect x="0" y="3" width="8" height="3" fill="#d94b3d"/><rect x="1" y="6" width="6" height="1" fill="#d94b3d"/><rect x="2" y="7" width="4" height="1" fill="#b5352a"/><rect x="1" y="3" width="1" height="2" fill="#ff9a8f"/></svg>',
  vit: '<svg viewBox="0 0 7 6" shape-rendering="crispEdges"><g fill="#ff4d4d"><rect x="1" y="0" width="2" height="1"/><rect x="4" y="0" width="2" height="1"/><rect x="0" y="1" width="7" height="2"/><rect x="1" y="3" width="5" height="1"/><rect x="2" y="4" width="3" height="1"/><rect x="3" y="5" width="1" height="1"/></g><rect x="1" y="1" width="1" height="1" fill="#ffd0c8"/></svg>',
  sed: '<svg viewBox="0 0 8 8" shape-rendering="crispEdges"><g fill="#d6202a"><rect x="3" y="0" width="2" height="2"/><rect x="2" y="2" width="4" height="2"/><rect x="1" y="4" width="6" height="2"/><rect x="2" y="6" width="4" height="1"/></g><rect x="2" y="4" width="1" height="2" fill="#ff9a9a"/></svg>',
  dsh: '<svg viewBox="0 0 11 8" shape-rendering="crispEdges"><g fill="#9fe9ff" opacity=".6"><rect x="0" y="1" width="3" height="1"/><rect x="0" y="3" width="3" height="2"/><rect x="0" y="6" width="3" height="1"/></g><g fill="#4fd8ff"><rect x="3" y="3" width="4" height="2"/><rect x="7" y="1" width="1" height="6"/><rect x="8" y="2" width="1" height="4"/><rect x="9" y="3" width="1" height="2"/></g></svg>',
  shk: '<svg viewBox="0 0 16 16"><g fill="none" stroke="#ff9a3d"><circle cx="8" cy="8" r="7" stroke-width="1" opacity=".55"/><circle cx="8" cy="8" r="4.5" stroke-width="1.6"/></g><circle cx="8" cy="8" r="2" fill="#ffd23f"/></svg>',
  fil: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><rect x="1" y="9" width="2" height="2" fill="#8b5a2b"/><rect x="2" y="7" width="3" height="1" fill="#c9a227"/><g fill="#dfe6ee"><rect x="3" y="6" width="2" height="2"/><rect x="4" y="5" width="2" height="2"/><rect x="5" y="4" width="2" height="2"/><rect x="6" y="3" width="2" height="2"/><rect x="7" y="2" width="2" height="2"/></g><g fill="#ff7a1a"><rect x="8" y="0" width="1" height="3"/><rect x="9" y="1" width="1" height="3"/></g><g fill="#ffd23f"><rect x="7" y="0" width="1" height="2"/><rect x="10" y="2" width="1" height="2"/><rect x="9" y="0" width="1" height="1"/></g></svg>'
};
Object.assign(ICON, {
  potion: '<svg viewBox="0 0 8 10" shape-rendering="crispEdges"><rect x="3" y="0" width="2" height="1" fill="#c9a227"/><rect x="3" y="1" width="2" height="2" fill="#cfe8ff"/><rect x="2" y="3" width="4" height="1" fill="#cfe8ff"/><rect x="1" y="4" width="6" height="5" fill="#d6202a"/><rect x="2" y="9" width="4" height="1" fill="#d6202a"/><rect x="2" y="5" width="1" height="2" fill="#ffb3a8"/><rect x="3" y="6" width="2" height="2" fill="#ff6b6b"/></svg>',
  sword: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#c9a36a"><rect x="3" y="6" width="2" height="2"/><rect x="4" y="5" width="2" height="2"/><rect x="5" y="4" width="2" height="2"/><rect x="6" y="3" width="2" height="2"/><rect x="7" y="2" width="2" height="2"/><rect x="8" y="1" width="2" height="2"/></g><g fill="#e6cf9a"><rect x="5" y="4" width="1" height="1"/><rect x="7" y="2" width="1" height="1"/></g><rect x="2" y="7" width="3" height="1" fill="#6e4521"/><rect x="3" y="8" width="1" height="1" fill="#6e4521"/><rect x="1" y="9" width="2" height="2" fill="#8b5a2b"/></svg>',
  armor: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><rect x="2" y="2" width="8" height="8" fill="#8b5a2b"/><rect x="0" y="2" width="3" height="3" fill="#8b5a2b"/><rect x="9" y="2" width="3" height="3" fill="#8b5a2b"/><rect x="4" y="2" width="4" height="1" fill="#3a2415"/><rect x="2" y="6" width="8" height="1" fill="#5a3a22"/><rect x="5" y="3" width="2" height="7" fill="#a8703a"/></svg>',
  coin: '<svg viewBox="0 0 8 8" shape-rendering="crispEdges"><rect x="2" y="0" width="4" height="8" fill="#ffd23f"/><rect x="1" y="1" width="6" height="6" fill="#ffd23f"/><rect x="0" y="2" width="8" height="4" fill="#ffd23f"/><rect x="2" y="2" width="4" height="4" fill="#c9a227"/><rect x="3" y="3" width="2" height="2" fill="#ffd23f"/><rect x="2" y="1" width="1" height="1" fill="#fff3b0"/></svg>'
});
Object.assign(ICON, {
  breath: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><rect x="5" y="1" width="2" height="10" fill="#7dff7a"/><rect x="1" y="5" width="10" height="2" fill="#7dff7a"/><rect x="5" y="3" width="2" height="6" fill="#d8ffd6"/><rect x="3" y="5" width="6" height="2" fill="#d8ffd6"/></svg>',
  smash: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><rect x="2" y="1" width="8" height="5" fill="#8a93a3"/><rect x="2" y="1" width="8" height="1" fill="#c9d0de"/><rect x="5" y="6" width="2" height="5" fill="#8b5a2b"/><g fill="#ff9a3d"><rect x="0" y="10" width="3" height="1"/><rect x="9" y="10" width="3" height="1"/><rect x="1" y="8" width="1" height="1"/><rect x="10" y="8" width="1" height="1"/></g></svg>',
  dag: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#dfe6ee"><rect x="8" y="1" width="2" height="2"/><rect x="7" y="3" width="2" height="2"/><rect x="6" y="4" width="2" height="2"/><rect x="5" y="5" width="2" height="2"/></g><rect x="3" y="6" width="4" height="1" fill="#8a6a3a" transform="rotate(-45 5 6.5)"/><rect x="2" y="8" width="2" height="2" fill="#5e3b1e"/><rect x="9" y="0" width="1" height="1" fill="#ffffff"/></svg>',
  score: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#3d363f"><rect x="3" y="1" width="6" height="1"/><rect x="2" y="2" width="8" height="1"/><rect x="1" y="3" width="10" height="6"/><rect x="2" y="9" width="8" height="1"/><rect x="3" y="10" width="6" height="1"/></g><g fill="#e8501a"><rect x="4" y="3" width="4" height="6"/><rect x="3" y="4" width="6" height="4"/></g><rect x="5" y="4" width="2" height="4" fill="#ffd23f"/><rect x="2" y="2" width="2" height="1" fill="#6a6070"/></svg>',
  thorns: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#b8e65a"><rect x="4" y="4" width="4" height="4"/><rect x="5" y="1" width="2" height="3"/><rect x="5" y="8" width="2" height="3"/><rect x="1" y="5" width="3" height="2"/><rect x="8" y="5" width="3" height="2"/><rect x="2" y="2" width="2" height="2"/><rect x="8" y="2" width="2" height="2"/><rect x="2" y="8" width="2" height="2"/><rect x="8" y="8" width="2" height="2"/></g><rect x="5" y="5" width="2" height="2" fill="#2d6a38"/></svg>',
  mark: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#ff3b30"><rect x="5" y="0" width="2" height="4"/><rect x="5" y="8" width="2" height="4"/><rect x="0" y="5" width="4" height="2"/><rect x="8" y="5" width="4" height="2"/></g><g fill="none" stroke="#ff3b30" stroke-width="1"><rect x="3.5" y="3.5" width="5" height="5"/></g><rect x="5" y="5" width="2" height="2" fill="#ffd0c8"/></svg>',
  feet: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><rect x="3" y="2" width="4" height="6" fill="#8b5a2b"/><rect x="3" y="7" width="7" height="3" fill="#6e4521"/><rect x="3" y="2" width="4" height="1" fill="#b98046"/><g fill="#e6f4ff"><rect x="0" y="3" width="3" height="1"/><rect x="0" y="6" width="2" height="1"/><rect x="1" y="9" width="3" height="1"/></g></svg>',
  greed: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><rect x="3" y="3" width="6" height="7" fill="#8b5a2b"/><rect x="2" y="5" width="8" height="5" fill="#8b5a2b"/><rect x="4" y="1" width="4" height="2" fill="#a8703a"/><rect x="3" y="3" width="6" height="1" fill="#5a3a22"/><rect x="5" y="6" width="2" height="3" fill="#ffd23f"/><rect x="4" y="7" width="4" height="1" fill="#ffd23f"/></svg>',
  sheart: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#a3202a"><rect x="1" y="2" width="4" height="3"/><rect x="7" y="2" width="4" height="3"/><rect x="0" y="4" width="12" height="3"/><rect x="1" y="7" width="10" height="1"/><rect x="2" y="8" width="8" height="1"/><rect x="3" y="9" width="6" height="1"/><rect x="5" y="10" width="2" height="1"/></g><rect x="2" y="3" width="2" height="2" fill="#e8626a"/><g fill="#1d1a24"><rect x="5" y="4" width="2" height="4"/><rect x="3" y="5" width="6" height="1"/><rect x="4" y="7" width="1" height="2"/><rect x="7" y="7" width="1" height="2"/></g></svg>',
  sword2: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#c9d0de"><rect x="3" y="6" width="2" height="2"/><rect x="4" y="5" width="2" height="2"/><rect x="5" y="4" width="2" height="2"/><rect x="6" y="3" width="2" height="2"/><rect x="7" y="2" width="2" height="2"/><rect x="8" y="1" width="2" height="2"/></g><g fill="#ffffff"><rect x="5" y="4" width="1" height="1"/><rect x="7" y="2" width="1" height="1"/></g><rect x="2" y="7" width="3" height="1" fill="#c9a227"/><rect x="3" y="8" width="1" height="1" fill="#c9a227"/><rect x="1" y="9" width="2" height="2" fill="#5a3a22"/></svg>',
  armor2: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><rect x="2" y="2" width="8" height="8" fill="#8a93a3"/><rect x="0" y="2" width="3" height="3" fill="#a3acbc"/><rect x="9" y="2" width="3" height="3" fill="#a3acbc"/><rect x="4" y="2" width="4" height="1" fill="#3a3f49"/><rect x="2" y="6" width="8" height="1" fill="#5d6169"/><rect x="5" y="3" width="2" height="7" fill="#c9d0de"/></svg>',
  amulet: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#c9a227"><rect x="3" y="0" width="1" height="3"/><rect x="8" y="0" width="1" height="3"/><rect x="4" y="3" width="1" height="1"/><rect x="7" y="3" width="1" height="1"/><rect x="5" y="4" width="2" height="1"/></g><rect x="4" y="5" width="4" height="5" fill="#d6202a"/><rect x="3" y="6" width="6" height="3" fill="#d6202a"/><rect x="5" y="6" width="1" height="2" fill="#ffb3a8"/><rect x="4" y="5" width="4" height="1" fill="#ff6b6b"/></svg>',
  cape: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><rect x="3" y="1" width="6" height="2" fill="#3a7fc9"/><rect x="2" y="3" width="8" height="3" fill="#3a7fc9"/><rect x="1" y="6" width="10" height="3" fill="#285a94"/><rect x="0" y="9" width="12" height="2" fill="#285a94"/><rect x="5" y="1" width="2" height="1" fill="#ffd23f"/><rect x="3" y="3" width="1" height="5" fill="#6aa8e8"/></svg>',
  shield: '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><rect x="2" y="1" width="8" height="5" fill="#8a93a3"/><rect x="3" y="6" width="6" height="2" fill="#8a93a3"/><rect x="4" y="8" width="4" height="2" fill="#8a93a3"/><rect x="5" y="10" width="2" height="1" fill="#8a93a3"/><rect x="2" y="1" width="8" height="1" fill="#c9d0de"/><rect x="5" y="2" width="2" height="7" fill="#5d6169"/><rect x="3" y="4" width="6" height="2" fill="#5d6169"/></svg>'
});
ICON.sword3 = ICON.sword2.replace(/#c9d0de/g, '#d2343c').replace(/#c9a227/g, '#8a1a24');
ICON.armor3 = ICON.armor2.replace(/#8a93a3/g, '#3b2f4a').replace(/#a3acbc/g, '#6a4f8a').replace(/#c9d0de/g, '#b3243a').replace(/#3a3f49/g, '#1f1830').replace(/#5d6169/g, '#2a2140');
ICON.ring = '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#c9a227"><rect x="3" y="5" width="6" height="1"/><rect x="2" y="6" width="1" height="3"/><rect x="9" y="6" width="1" height="3"/><rect x="3" y="9" width="6" height="1"/></g><rect x="5" y="3" width="2" height="3" fill="#d6202a"/><rect x="5" y="3" width="1" height="1" fill="#ffb3a8"/><rect x="4" y="4" width="4" height="1" fill="#a3202a"/></svg>';
ICON.fang = '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#f2eee0"><rect x="3" y="1" width="6" height="2"/><rect x="4" y="3" width="4" height="2"/><rect x="4" y="5" width="3" height="2"/><rect x="5" y="7" width="2" height="2"/><rect x="5" y="9" width="1" height="2"/></g><g fill="#b9b39a"><rect x="3" y="2" width="1" height="1"/><rect x="7" y="4" width="1" height="3"/></g><rect x="3" y="1" width="6" height="1" fill="#ffffff"/></svg>';

const XMARK = (() => { let s = '<g fill="#ff2a2a">'; for (let i = 1; i <= 10; i++) s += '<rect x="' + i + '" y="' + i + '" width="2" height="1"/><rect x="' + (10 - i) + '" y="' + i + '" width="2" height="1"/>'; return s + '</g>'; })();
ICON.antidote = '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#5fd13a"><rect x="5" y="0" width="2" height="1"/><rect x="4" y="1" width="4" height="2"/><rect x="3" y="3" width="6" height="2"/><rect x="2" y="5" width="8" height="3"/><rect x="3" y="8" width="6" height="1"/><rect x="4" y="9" width="4" height="1"/></g><rect x="3" y="5" width="1" height="2" fill="#c9ff9a"/><rect x="8" y="7" width="1" height="1" fill="#2f7a1f"/>' + XMARK + '</svg>';
ICON.fireproof = '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#ff7a1a"><rect x="5" y="0" width="2" height="2"/><rect x="4" y="2" width="4" height="2"/><rect x="4" y="4" width="5" height="1"/><rect x="3" y="5" width="6" height="1"/><rect x="2" y="6" width="8" height="3"/><rect x="3" y="9" width="6" height="1"/><rect x="4" y="10" width="4" height="1"/></g><g fill="#ffd23f"><rect x="5" y="5" width="3" height="1"/><rect x="4" y="6" width="4" height="3"/><rect x="5" y="9" width="2" height="1"/></g><rect x="5" y="7" width="2" height="2" fill="#fff3b0"/>' + XMARK + '</svg>';
ICON.strength = '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#e8501a"><rect x="2" y="3" width="2" height="3"/><rect x="4" y="2" width="2" height="4"/><rect x="6" y="2" width="2" height="4"/><rect x="8" y="3" width="2" height="3"/><rect x="2" y="6" width="8" height="3"/><rect x="0" y="6" width="2" height="3"/><rect x="3" y="9" width="6" height="2"/></g><g fill="#ff8a4a"><rect x="2" y="3" width="2" height="1"/><rect x="4" y="2" width="2" height="1"/><rect x="6" y="2" width="2" height="1"/><rect x="8" y="3" width="2" height="1"/></g><g fill="#a8300c"><rect x="4" y="3" width="1" height="3"/><rect x="6" y="3" width="1" height="3"/><rect x="8" y="4" width="1" height="2"/><rect x="3" y="9" width="6" height="1"/></g></svg>';
ICON.luck = '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#3fae4a"><rect x="2" y="1" width="2" height="4"/><rect x="1" y="2" width="4" height="2"/><rect x="8" y="1" width="2" height="4"/><rect x="7" y="2" width="4" height="2"/><rect x="2" y="7" width="2" height="4"/><rect x="1" y="8" width="4" height="2"/><rect x="8" y="7" width="2" height="4"/><rect x="7" y="8" width="4" height="2"/><rect x="4" y="4" width="4" height="4"/></g><g fill="#7dff7a"><rect x="2" y="2" width="1" height="1"/><rect x="8" y="2" width="1" height="1"/><rect x="2" y="8" width="1" height="1"/><rect x="8" y="8" width="1" height="1"/></g><rect x="5" y="5" width="2" height="2" fill="#2d6a38"/></svg>';
const HUDI = { antidote: ICON.antidote, fireproof: ICON.fireproof, strength: ICON.strength, luck: ICON.luck };
const potionSvg = (liq, hi, dk) => '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><rect x="5" y="0" width="2" height="1" fill="#8b5a2b"/><rect x="5" y="1" width="2" height="3" fill="#cfe8ff"/><rect x="4" y="4" width="4" height="1" fill="#cfe8ff"/><rect x="2" y="5" width="8" height="5" fill="' + liq + '"/><rect x="3" y="10" width="6" height="1" fill="' + liq + '"/><rect x="2" y="9" width="8" height="1" fill="' + dk + '"/><rect x="3" y="6" width="1" height="3" fill="' + hi + '"/></svg>';
ICON.antidote = potionSvg('#3a7fc9', '#a8d4ff', '#27579a');
ICON.fireproof = potionSvg('#f2c230', '#fff3a8', '#b88a14');
ICON.whistleBoar = '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><rect x="0" y="1" width="1" height="4" fill="#b3243a"/><rect x="1" y="1" width="4" height="1" fill="#b3243a"/><rect x="1" y="4" width="6" height="5" fill="#d9a35e"/><rect x="2" y="3" width="4" height="1" fill="#d9a35e"/><rect x="7" y="5" width="4" height="3" fill="#a8703a"/><rect x="3" y="5" width="2" height="2" fill="#2a1a14"/><rect x="1" y="4" width="6" height="1" fill="#fff3d6"/><rect x="2" y="9" width="4" height="1" fill="#8a5a2b"/></svg>';
ICON.whistleSlime = ICON.whistleBoar.replace(/#b3243a/g, '#2f8a2a').replace(/#d9a35e/g, '#7ed957').replace(/#a8703a/g, '#58b83a').replace(/#8a5a2b/g, '#3fae3a').replace(/#fff3d6/g, '#c9ffb0');
ICON.spell = '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><rect x="1" y="1" width="10" height="10" fill="#2a1442"/><rect x="2" y="2" width="8" height="8" fill="#7a3fb0"/><rect x="1" y="1" width="1" height="10" fill="#14081f"/><rect x="5" y="3" width="2" height="6" fill="#ffd23f"/><rect x="3" y="5" width="6" height="2" fill="#ffd23f"/><rect x="5" y="5" width="2" height="2" fill="#fff3b0"/></svg>';

const fishSvg = (b, bl, f, ex) => '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><rect x="9" y="3" width="3" height="2" fill="' + f + '"/><rect x="9" y="7" width="3" height="2" fill="' + f + '"/><rect x="8" y="5" width="2" height="2" fill="' + f + '"/><rect x="2" y="3" width="7" height="6" fill="' + b + '"/><rect x="1" y="4" width="1" height="4" fill="' + b + '"/><rect x="2" y="7" width="7" height="2" fill="' + bl + '"/><rect x="4" y="2" width="3" height="1" fill="' + f + '"/><rect x="2" y="5" width="1" height="1" fill="#101018"/>' + (ex || '') + '</svg>';
ICON.sardine = fishSvg('#7fa3c9', '#dfe9f5', '#4a6a8f'); ICON.anchovy = fishSvg('#7b8a6a', '#cfd8b8', '#4f5a42'); ICON.trout = fishSvg('#9a9a5a', '#e8e6b0', '#6a6a3a', '<rect x="4" y="4" width="1" height="1" fill="#3a3a1a"/><rect x="6" y="5" width="1" height="1" fill="#3a3a1a"/>');
ICON.salmon = fishSvg('#f08a6a', '#ffd0b8', '#c85a3a'); ICON.tuna = fishSvg('#3a5a9a', '#b8c8e8', '#1f3566', '<rect x="5" y="4" width="1" height="3" fill="#c0392b"/>');
ICON.swordfish = fishSvg('#4a7ac0', '#cfe0f8', '#2a4a80', '<rect x="0" y="5" width="2" height="1" fill="#cfd6e6"/>');
ICON.fpuffer = '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><rect x="3" y="3" width="6" height="6" fill="#e8c94a"/><rect x="2" y="4" width="8" height="4" fill="#e8c94a"/><rect x="3" y="7" width="6" height="2" fill="#fff3b0"/><rect x="5" y="1" width="2" height="2" fill="#7a5a1a"/><rect x="1" y="2" width="2" height="1" fill="#7a5a1a"/><rect x="9" y="2" width="2" height="1" fill="#7a5a1a"/><rect x="0" y="6" width="2" height="1" fill="#7a5a1a"/><rect x="10" y="6" width="2" height="1" fill="#7a5a1a"/><rect x="5" y="9" width="2" height="2" fill="#7a5a1a"/><rect x="4" y="4" width="1" height="2" fill="#101018"/><rect x="7" y="4" width="1" height="2" fill="#101018"/></svg>';
const moonSvg = (b, c) => '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><rect x="3" y="2" width="6" height="8" fill="' + b + '"/><rect x="2" y="3" width="8" height="6" fill="' + b + '"/><rect x="9" y="4" width="3" height="4" fill="' + c + '"/><rect x="4" y="1" width="3" height="1" fill="' + c + '"/><rect x="3" y="5" width="1" height="1" fill="#101018"/><rect x="5" y="3" width="2" height="2" fill="' + c + '"/></svg>';
ICON.moonfish = moonSvg('#9aa8c0', '#7a88a0'); ICON.moonfishN = moonSvg('#fff3a0', '#ffd23f');
ICON.rainbow = fishSvg('#ff6b6b', '#6bd0ff', '#b07aff', '<rect x="3" y="3" width="5" height="1" fill="#ffd23f"/><rect x="3" y="4" width="5" height="1" fill="#7dff7a"/><rect x="4" y="6" width="4" height="1" fill="#b07aff"/>');
ICON.golden = fishSvg('#f2c230', '#fff0a0', '#d9a63a', '<rect x="4" y="3" width="1" height="1" fill="#fff"/>');
const rodSvg = c => '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="' + c + '"><rect x="1" y="10" width="2" height="1"/><rect x="2" y="9" width="2" height="1"/><rect x="3" y="8" width="2" height="1"/><rect x="4" y="7" width="2" height="1"/><rect x="5" y="6" width="2" height="1"/><rect x="6" y="5" width="2" height="1"/><rect x="7" y="4" width="2" height="1"/><rect x="8" y="3" width="2" height="1"/></g><rect x="9" y="2" width="1" height="1" fill="' + c + '"/><rect x="10" y="3" width="1" height="6" fill="#e8e8f0"/><rect x="9" y="9" width="3" height="2" fill="#e8463b"/><rect x="3" y="6" width="3" height="3" fill="#5a6470"/></svg>';
ICON.rod1 = rodSvg('#8b5a2b'); ICON.rod2 = rodSvg('#4fb0e8'); ICON.rod3 = rodSvg('#d9a63a');
ICON.bait = '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#e8869a"><rect x="2" y="7" width="3" height="2"/><rect x="4" y="5" width="3" height="2"/><rect x="6" y="3" width="3" height="2"/><rect x="8" y="4" width="2" height="2"/></g><g fill="#c85a76"><rect x="3" y="8" width="1" height="1"/><rect x="5" y="6" width="1" height="1"/><rect x="7" y="4" width="1" height="1"/></g><rect x="9" y="4" width="1" height="1" fill="#101018"/></svg>';
ICON.lung = '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><rect x="5" y="0" width="2" height="4" fill="#d9a0b0"/><g fill="#ff8aa8"><rect x="1" y="4" width="4" height="6"/><rect x="2" y="3" width="3" height="1"/><rect x="2" y="10" width="2" height="1"/><rect x="7" y="4" width="4" height="6"/><rect x="7" y="3" width="3" height="1"/><rect x="8" y="10" width="2" height="1"/></g><g fill="#d0607e"><rect x="1" y="4" width="1" height="6"/><rect x="10" y="4" width="1" height="6"/></g><rect x="3" y="5" width="1" height="1" fill="#ffd0dc"/><rect x="8" y="5" width="1" height="1" fill="#ffd0dc"/><rect x="5" y="4" width="2" height="1" fill="#d9a0b0"/></svg>';
const pbadgeEls = {};
(function () { const c = $('pbadges'); for (const id of POT_IDS) { const d = document.createElement('div'); d.className = 'pbadge'; d.innerHTML = HUDI[id] + '<span></span>'; c.appendChild(d); pbadgeEls[id] = d; } $('statusCol').appendChild($('bleed')); $('statusCol').appendChild(c); })();
const SYM = {
  weapon: '<svg class="sym" viewBox="0 0 12 12" shape-rendering="crispEdges" fill="#fff"><rect x="3" y="6" width="2" height="2"/><rect x="4" y="5" width="2" height="2"/><rect x="5" y="4" width="2" height="2"/><rect x="6" y="3" width="2" height="2"/><rect x="7" y="2" width="2" height="2"/><rect x="8" y="1" width="3" height="2"/><rect x="2" y="7" width="3" height="1"/><rect x="1" y="9" width="2" height="2"/></svg>',
  offhand: '<svg class="sym" viewBox="0 0 12 12" shape-rendering="crispEdges" fill="#fff"><rect x="2" y="1" width="8" height="5"/><rect x="3" y="6" width="6" height="2"/><rect x="4" y="8" width="4" height="2"/><rect x="5" y="10" width="2" height="1"/></svg>',
  armor: '<svg class="sym" viewBox="0 0 12 12" shape-rendering="crispEdges" fill="#fff"><rect x="0" y="2" width="3" height="3"/><rect x="9" y="2" width="3" height="3"/><rect x="3" y="2" width="6" height="9"/></svg>',
  cape: '<svg class="sym" viewBox="0 0 12 12" shape-rendering="crispEdges" fill="#fff"><rect x="3" y="1" width="6" height="2"/><rect x="2" y="3" width="8" height="3"/><rect x="1" y="6" width="10" height="3"/><rect x="0" y="9" width="12" height="2"/></svg>',
  acc: '<svg class="sym" viewBox="0 0 12 12" shape-rendering="crispEdges" fill="#fff"><rect x="4" y="4" width="4" height="1"/><rect x="3" y="5" width="1" height="3"/><rect x="8" y="5" width="1" height="3"/><rect x="4" y="8" width="4" height="1"/><rect x="5" y="1" width="2" height="2"/><rect x="4" y="3" width="4" height="1"/></svg>'
};
const SLOT_TYPES = ['weapon', 'offhand', 'armor', 'cape', 'acc', 'acc'];
function countItem(id) { let c = 0; for (const s of inv) if (s && s.id === id) c += s.n; return c; }
function addItem(id, n) {
  const ok = addItemRaw(id, n);
  if (ok && id === 'fang' && !fangSeen) { fangSeen = true; sfx('levelup'); toast('Obtuviste un Colmillo de Vampiro'); }
  return ok;
}
function addItemRaw(id, n) {
  for (const s of inv) if (s && s.id === id && ITEMS[id].stack !== false) { s.n += n; refreshQuick(); return true; }
  const i = inv.indexOf(null); if (i < 0) return false;
  inv[i] = { id, n }; if (ITEMS[id].dur) inv[i].dur = ITEMS[id].dur; refreshQuick(); return true;
}
function removeItem(id) {
  for (let i = 0; i < inv.length; i++) { const s = inv[i]; if (s && s.id === id) { s.n--; if (s.n <= 0) inv[i] = null; return true; } }
  return false;
}
function useItem(id) {
  const def = ITEMS[id];
  if (def && def.pot) return usePotion(id);
  if (def && def.kind === 'rod') return 'rod';
  if (def && def.kind === 'whistle') return useWhistle(def.mount);
  if (!def || !def.heal || P.dead || countItem(id) <= 0) return 'none';
  if (healCd > 0) return 'cd';
  if (P.hp >= P.max && def.heal > 0) return 'full';
  healCd = def.cd || CFG.healCd; removeItem(id); P.hp = def.heal < 0 ? Math.max(1, P.hp + def.heal) : Math.min(P.max, P.hp + def.heal); // cooldown global compartido
  addText(P.x, P.y - 22, (def.heal < 0 ? '' : '+') + def.heal, def.heal < 0 ? '#ff5a5a' : '#7dff7a', 2);
  spark(P.x, P.y - 8, id === 'potion' ? 16 : 8, id === 'potion' ? '#ff6b6b' : '#7dff7a', 60, -Math.PI / 2, 2.5);
  if (id === 'potion') { P.drinkT = .8; P.drinkCol = null; sfx('drink'); if (alchStage === 0) startAlchemist(); } else sfx('heal');
  refreshQuick(); return 'ok';
}
const bQ = $('bQ'), qIcon = $('qIcon'), qCount = $('qCount');
function refreshQuick() {
  const c = quickId ? countItem(quickId) : 0;
  bQ.classList.toggle('filled', !!quickId);
  bQ.classList.toggle('empty0', !!quickId && c === 0);
  qIcon.innerHTML = quickId ? ICON[quickId] : '';
  qCount.textContent = quickId ? String(c) : '';
}

/* ---------- Habilidades (11, con niveles hasta 3) ---------- */
const VIT_HP = [0, 15, 20, 35], FEET = [0, .1, .15, .2], GREED = [0, .1, .15, .2], DASH_DMG = [0, 10, 15, 20], BURN_DMG = [0, 5, 6, 7], SHK_DMG = [0, 15, 20, 30], SHK_R = 67.5 /* 90 -25% */, SMASH_R = 60 /* 48 +25% */, DAG_DMG = [0, 10, 15, 15], DAG_CD = [0, 5, 5, 3];
const MARK_MULT = [0, .3, .6, .6], MARK_CD = [0, 10, 10, 8], BREATH_CD = [0, 30, 25, 20];
const SKILLS = {
  vit: { name: 'Vitalidad', type: 'p', max: 3, costs: [1, 1, 2], req: null, d: l => '+' + VIT_HP[l] + ' HP máx permanente (al subirla te curas la diferencia).' },
  feet: { name: 'Pies Ligeros', type: 'p', max: 3, costs: [1, 1, 1], req: null, d: l => '+' + Math.round(FEET[l] * 100) + '% de velocidad de movimiento.' },
  greed: { name: 'Codicia del Explorador', type: 'p', max: 3, costs: [1, 1, 1], req: 'feet', d: l => '+' + Math.round(GREED[l] * 100) + '% de GC al derrotar enemigos.' },
  breath: { name: 'Aliento Curativo', type: 'a', max: 3, costs: [3, 2, 2], req: 'sed', cd: [0, 30, 25, 20], d: l => 'Curas 30 HP al instante. Enfriamiento ' + BREATH_CD[l] + ' s.' },
  smash: { name: 'Golpe Demoledor', type: 'a', max: 1, costs: [3], req: 'shk', cd: [0, 20], d: () => 'Golpeas el suelo tras 0.5 s de aviso: 60 de daño en área. Enfriamiento 20 s.' },
  sed: { name: 'Sed de Sangre', type: 'p', max: 1, costs: [2], req: 'vit', d: () => 'Al derrotar a un enemigo tienes un 20% de probabilidad de recuperar el 5% de tu HP máx.' },
  shk: { name: 'Onda de Choque', type: 'a', max: 3, costs: [1, 2, 2], req: 'dsh', cd: [0, 5, 5, 5], d: l => 'Golpeas el suelo y emites una onda circular a tu alrededor: ' + SHK_DMG[l] + ' de daño y empuja a los enemigos. Enfriamiento 5 s.' },
  dsh: { name: 'Dash Ofensivo', type: 'a', max: 3, costs: [1, 1, 1], req: null, cd: [0, 3, 3, 3], d: l => 'Dash que inflige ' + DASH_DMG[l] + ' de daño a lo que atraviesa. Enfriamiento 3 s.' },
  thorns: { name: 'Barrera de Espinas', type: 'a', max: 1, costs: [3], req: 'vit', cd: [0, 20], d: () => 'Durante 5 s reflejas el 50% del daño que recibes. Enfriamiento 20 s.' },
  mark: { name: 'Marca del Cazador', type: 'a', max: 3, costs: [2, 2, 2], req: 'fil', cd: [0, 10, 10, 8], d: l => 'Proyectil veloz en línea recta (se desvía un poco hacia enemigos cercanos): el enemigo recibe +' + Math.round(MARK_MULT[l] * 100) + '% de daño durante 5 s. Enfriamiento ' + MARK_CD[l] + ' s (empieza al terminar el efecto).' },
  dag: { name: 'Daga Arrojadiza', type: 'a', max: 3, costs: [2, 1, 2], req: 'fil', cd: [0, 5, 5, 3], d: l => 'Lanzas una daga en línea recta: ' + DAG_DMG[l] + ' de daño. Enfriamiento ' + DAG_CD[l] + ' s.' },
  fil: { name: 'Filo Ardiente', type: 'a', max: 3, costs: [1, 1, 1], req: 'dsh', cd: [0, 10, 10, 10], d: l => 'Tu arma arde 6 s: tus ataques aplican quemadura (' + BURN_DMG[l] + ' de daño por segundo durante 3 s). Enfriamiento 10 s (empieza al terminar el efecto).' }
};
const SK_ORDER = ['vit', 'feet', 'greed', 'sed', 'thorns', 'shk', 'fil', 'dsh', 'breath', 'smash', 'mark', 'dag'];
const HCOL = { shk: '#ffb347', dsh: '#4fd8ff', fil: '#ff4d2a', breath: '#7dff7a', smash: '#ff9a3d', thorns: '#b8e65a', mark: '#ff3b30', dag: '#c9d0de' };
const OLD_COST = {};
const hBtns = [$('bH1'), $('bH2'), $('bH3')], hFaces = [$('h1Face'), $('h2Face'), $('h3Face')];
const skLv = id => sk[id] | 0;
const skCd = id => (SKILLS[id].cd || [0])[Math.max(1, skLv(id))] || 0;
function skActive(id) { // fracción restante si la habilidad está "activa" (efecto en curso), -1 si no
  if (id === 'fil' && fireT > 0) return fireT / CFG.fireDur;
  if (id === 'thorns' && thornT > 0) return thornT / 5;
  if (id === 'mark') { if (markState) return markState.t / 5; if (projs.some(p => p.kind === 'mark')) return 1; }
  return -1;
}
function refreshHSlots() {
  hBtns[2].classList.toggle('show', upg.spell === 2);
  for (let i = 0; i < 3; i++) {
    const id = slotH[i];
    hFaces[i].innerHTML = id ? ICON[id] : 'H' + (i + 1);
    hBtns[i].style.setProperty('--ring', id ? HCOL[id] : '#4a5d50');
    hBtns[i].classList.toggle('has', !!id);
    hReady[i] = true;
  }
}
function skillState(id) {
  const lv = skLv(id), d = SKILLS[id];
  if (lv >= d.max) return 'max';
  if (lv > 0) return P.sp >= d.costs[lv] ? 'ready' : 'on';
  return (!d.req || skLv(d.req) > 0) && P.sp >= d.costs[0] ? 'ready' : 'locked';
}
function canSpendSP() { return P.sp > 0 && Object.keys(SKILLS).some(id => skillState(id) === 'ready'); } // solo avisa si hay algo en lo que gastar los PH
function unlockSkill(id) { // desbloquea (nivel 1) o mejora (nivel 2-3)
  const d = SKILLS[id], lv = skLv(id);
  if (lv >= d.max || (lv === 0 && d.req && !skLv(d.req)) || P.sp < d.costs[lv]) return false;
  P.sp -= d.costs[lv]; sk[id] = lv + 1;
  if (id === 'vit') { const old = P.max; recalcMax(); P.hp = Math.min(P.max, P.hp + (P.max - old)); }
  sfx('unlock'); return true;
}
function assignSkill(id, slot) {
  if (slotH[slot] === id) slotH[slot] = null;
  else { for (let i = 0; i < 3; i++) if (slotH[i] === id) slotH[i] = null; slotH[slot] = id; }
  refreshHSlots();
}
function castShock() {
  shocks.push({ x: P.x, y: P.y, t: 0, hit: new Set() });
  shake = Math.max(shake, 3); hitstop = Math.max(hitstop, .06); P.atkT = -1; dust(P.x, P.y, 10, '#e8d9a8'); sfx('shock');
}
function castSmash() {
  smashes.push({ x: P.x, y: P.y, t: 0, done: false }); P.lockT = .5; P.atkT = -1; sfx('golemRise');
}
function useSkill(i) {
  if (paused || P.dead) return;
  if (P.mount) { toast('No puedes usar habilidades montado'); return; }
  const id = slotH[i];
  if (!id) { toast('Slot vacío: asigna una habilidad en el inventario'); return; }
  if ((cds[id] || 0) > 0 || skActive(id) >= 0) { sfx('deny'); return; }
  if (P.lockT > 0) return;
  if (id === 'dsh') { if (!skillDash()) return; cds.dsh = skCd('dsh'); }
  else if (id === 'breath') {
    if (P.hp >= P.max) { toast('Vida completa'); return; }
    P.hp = Math.min(P.max, P.hp + 30); addText(P.x, P.y - 22, '+30', '#7dff7a', 2);
    spark(P.x, P.y - 8, 12, '#7dff7a', 60, -Math.PI / 2, 2.5); sfx('heal'); cds.breath = BREATH_CD[skLv('breath')];
  }
  else if (id === 'smash') { castSmash(); cds.smash = 20; }
  else if (id === 'dag') { castDagger(); cds.dag = DAG_CD[Math.max(1, skLv('dag'))]; }
  else if (id === 'shk') { castShock(); cds.shk = 5; }
  else if (id === 'thorns') { thornT = 5; spark(P.x, P.y - 8, 14, '#b8e65a', 70, 0, TAU); sfx('ignite'); }
  else if (id === 'fil') { fireT = CFG.fireDur; if (!inWater()) { spark(P.x, P.y - 10, 14, '#ff8a1f', 90, -Math.PI / 2, TAU); sfx('ignite'); } } // bajo el agua se consume pero no hace nada
  else if (id === 'mark') {
    projs.push({ kind: 'mark', x: P.x + Math.cos(P.ang) * 6, y: P.y - 8 + Math.sin(P.ang) * 6, a: P.ang, life: 1.1 }); sfx('mark');
  }
}
function updateSkills(dt) {
  for (const id in cds) cds[id] = Math.max(0, cds[id] - dt);
  P.lockT = Math.max(0, (P.lockT || 0) - dt); P.slowT = Math.max(0, (P.slowT || 0) - dt);
  if (P.slowT > 0 && Math.random() < dt * 14) parts.push({ x: P.x + rand(-4, 4), y: P.y - rand(0, 4), vx: 0, vy: -6, life: .4, max: .4, c: '#e6e6f0', s: 1, g: 0 });
  if (fireT > 0) {
    fireT -= dt;
    if (fireOn() && Math.random() < dt * 25) parts.push({ x: P.x + rand(-6, 6), y: P.y - rand(4, 16), vx: 0, vy: -22, life: .4, max: .4, c: Math.random() < .5 ? '#ff8a1f' : '#ffd23f', s: 1, g: 0 });
    if (fireT <= 0) { fireT = 0; cds.fil = skCd('fil'); }
  }
  if (thornT > 0) { thornT -= dt; if (thornT <= 0) { thornT = 0; cds.thorns = 20; } }
  if (markState) {
    markState.t -= dt;
    if (markState.target.dying) { markState.target.markT = 0; cds.mark = 0; addText(P.x, P.y - 30, '¡Marca recargada!', '#ff6b6b', 1, { life: 1 }); sfx('unlock'); markState = null; } // lo derrotaste marcado: sin enfriamiento
    else if (markState.t <= 0) { markState.target.markT = 0; cds.mark = MARK_CD[Math.max(1, skLv('mark'))]; markState = null; }
  }
  for (const s of shocks) {
    s.t += dt; const r = SHK_R * Math.min(1, s.t / .4);
    if (curZone === 'forest' && !cine && !s.hit.has('toad') && toadReach(s.x, s.y).d <= r) { s.hit.add('toad'); pokeToad(); }
    for (const b of boars) {
      if (b.dying || s.hit.has(b)) continue;
      if (Math.hypot(b.x - s.x, b.y - s.y) <= r + b.r) { s.hit.add(b); hurtBoar(b, SHK_DMG[Math.max(1, skLv('shk'))], Math.atan2(b.y - s.y, b.x - s.x), 280, '#ff9a3d'); hitCombo(b); }
    }
  }
  shocks = shocks.filter(s => s.t < .45);
  for (const s of smashes) {
    s.t += dt;
    if (!s.done && s.t >= .5) {
      s.done = true; shake = Math.max(shake, 6); hitstop = Math.max(hitstop, .08); dust(s.x, s.y, 14, '#e8d9a8'); sfx('slam');
      if (curZone === 'forest' && !cine && toadReach(s.x, s.y).d <= SMASH_R) pokeToad();
      for (const b of boars) {
        if (b.dying) continue;
        if (Math.hypot(b.x - s.x, b.y - s.y) <= SMASH_R + b.r) { hurtBoar(b, 60, Math.atan2(b.y - s.y, b.x - s.x), 240, '#ff9a3d'); hitCombo(b); }
      }
    }
  }
  smashes = smashes.filter(s => s.t < .75);
}
function drawShock(s) {
  const r = SHK_R * Math.min(1, s.t / .4), a = clamp(1 - s.t / .45, 0, 1);
  for (let k = 0; k < 2; k++) { const rr = r - k * 6; if (rr < 4) continue; ctx.globalAlpha = a * (k ? .6 : 1); ringPts(s.x, s.y, rr, k ? '#ffd23f' : '#ff8a1f', a * (k ? .6 : 1), 3 - k); }
  ctx.globalAlpha = 1;
}
function drawSmash(s) {
  const p = clamp(s.t / .5, 0, 1);
  if (!s.done) { ringPts(s.x, s.y, SMASH_R, '#ff4d2a', .25 + .45 * p, 2); ringPts(s.x, s.y, Math.max(4, SMASH_R * p), '#ffb347', .5, 1); }
  else { const a = clamp(1 - (s.t - .5) / .25, 0, 1); ringPts(s.x, s.y, SMASH_R, '#ffd23f', a, 3); ringPts(s.x, s.y, SMASH_R - 6, '#ff9a3d', a * .7, 2); }
}
function drawThorns() {
  if (thornT <= 0) return;
  const x = Math.round(P.x), y = Math.round(P.y) - 8, r = 12 + (Math.floor(gt * 10) & 1);
  ctx.globalAlpha = .75;
  for (let i = 0; i < 12; i++) { const a = i / 12 * TAU + gt * 2; rect(x + Math.cos(a) * r - 1, y + Math.sin(a) * r - 1, 3, 3, i % 2 ? '#b8e65a' : '#6fa82a'); }
  ctx.globalAlpha = 1;
}

/* ---------- UI del inventario ---------- */
let invTab = 'obj', invSel = -1, invMsg = '', skSel = null, slotEls = [];

function drawInvChar() {
  const pc = $('invChar').getContext('2d'); pc.imageSmoothingEnabled = false;
  const saved = ctx; ctx = pc; TINT = null;
  pc.clearRect(0, 0, 24, 30); shadow(12, 27, 14);
  drawPlayer(12, 26, Math.PI / 2, 0, false, true);
  ctx = saved;
}
function renderInvTabs() {
  $('tabUp').classList.toggle('hidden', invTab !== 'up'); $('tabU').classList.toggle('on', invTab === 'up');
  $('tabObj').classList.toggle('hidden', invTab !== 'obj');
  $('tabSk').classList.toggle('hidden', invTab !== 'sk');
  $('tabO').classList.toggle('on', invTab === 'obj');
  $('tabS').classList.toggle('on', invTab === 'sk');
  $('tabDot').style.display = canSpendSP() ? 'inline-block' : 'none';
  $('tabDotU').style.display = (upg.heart === 1 || upg.core === 1 || upg.spell === 1 || upg.lung === 1 || upg.fur === 1 || upg.wis === 1) ? 'inline-block' : 'none';
}
function renderInvAll() { renderInvTabs(); if (invTab === 'obj') renderInv(); else if (invTab === 'up') renderUpgrades(); else renderSkills(); }

/* -- Objetos + drag & drop (mochila y cofre) -- */
function slotAt(x, y) {
  const el = document.elementFromPoint(x, y);
  const sl = el && el.closest ? el.closest('.slot') : null;
  return sl && sl._a ? { a: sl._a, i: sl._i } : null;
}
// ¿qué pasa si suelto `src` (que viene de fromA[fromI]) sobre a[i]?  -> 'move' | 'merge' | 'swap' | null
function dropMode(src, a, i, fromA, fromI) {
  const dst = a[i];
  if (a === equip) {
    const d = ITEMS[src.id];
    if (!d || d.kind !== 'equip' || d.slot !== SLOT_TYPES[i]) return null;
    return dst ? (fromA === equip ? null : 'swap') : 'move';
  }
  if (!dst) return 'move';
  if (fromA === equip) return null;
  if (dst.id === src.id && ITEMS[src.id].stack !== false) return 'merge';
  return null;
}
function startPress(e, arr, i, els, onTap, refresh) {
  const sx = e.clientX, sy = e.clientY, pid = e.pointerId;
  let dragging = false, ghost = null, timer = 0, lx = sx, ly = sy;
  const moveGhost = (x, y) => { if (ghost) ghost.style.transform = 'translate(' + (x - 25) + 'px,' + (y - 25) + 'px)'; };
  const hover = (x, y) => {
    const t = slotAt(x, y), src = arr[i];
    els.forEach(el => {
      const ok = dragging && t && el._a === t.a && el._i === t.i && !(el._a === arr && el._i === i) && dropMode(src, el._a, el._i, arr, i);
      el.classList.toggle('drop', !!ok);
    });
  };
  const cleanup = () => {
    clearTimeout(timer);
    removeEventListener('pointermove', onMove); removeEventListener('pointerup', onUp); removeEventListener('pointercancel', onCancel);
    if (ghost && ghost.remove) ghost.remove();
    els.forEach(el => { el.classList.remove('drop'); el.classList.remove('dragging'); });
  };
  function onMove(ev) {
    if (ev.pointerId !== pid) return;
    lx = ev.clientX; ly = ev.clientY;
    if (!dragging) { if (Math.hypot(lx - sx, ly - sy) > 12) cleanup(); return; } // se movió antes de 0.2s: cancela
    ev.preventDefault(); moveGhost(lx, ly); hover(lx, ly);
  }
  function onUp(ev) {
    if (ev.pointerId !== pid) return;
    const wasDrag = dragging, tgt = wasDrag ? slotAt(ev.clientX, ev.clientY) : null;
    cleanup();
    if (!wasDrag) { onTap(); return; }
    // equipo: solo acepta la pieza correcta; fuera del panel o destino inválido => vuelve a su sitio
    if (tgt && !(tgt.a === arr && tgt.i === i)) {
      const src = arr[i], mode = dropMode(src, tgt.a, tgt.i, arr, i);
      if (mode === 'move') { tgt.a[tgt.i] = src; arr[i] = null; }
      else if (mode === 'merge') { tgt.a[tgt.i].n += src.n; arr[i] = null; }
      else if (mode === 'swap') { const o = tgt.a[tgt.i]; tgt.a[tgt.i] = src; arr[i] = o; }
      if (mode) {
        sfx(tgt.a === equip ? 'equip' : 'ui'); if (tgt.a === equip || arr === equip) onEquipChange();
        if (arr === inv && invSel === i) invSel = tgt.a === inv && !arr[i] ? tgt.i : -1;
        refreshQuick();
      }
    }
    refresh();
  }
  function onCancel(ev) { if (ev.pointerId === pid) { cleanup(); refresh(); } }
  addEventListener('pointermove', onMove); addEventListener('pointerup', onUp); addEventListener('pointercancel', onCancel);
  timer = setTimeout(() => {
    dragging = true; const el = els.find(x => x._a === arr && x._i === i); if (el) el.classList.add('dragging');
    ghost = document.createElement('div'); ghost.className = 'ghost';
    ghost.innerHTML = ICON[arr[i].id] + (arr[i].n > 1 ? '<b>' + arr[i].n + '</b>' : '');
    document.body.appendChild(ghost); moveGhost(lx, ly); sfx('ui');
    try { navigator.vibrate && navigator.vibrate(8); } catch (_) {}
  }, 200);
}
function renderEquip() {
  const L = $('eqL'), R = $('eqR'); L.innerHTML = ''; R.innerHTML = '';
  for (let i = 0; i < 6; i++) {
    const s = equip[i], d = document.createElement('div');
    d.className = 'slot eq'; d._a = equip; d._i = i;
    if (s) { d.innerHTML = ICON[s.id] + durBar(s); d.addEventListener('pointerdown', e => { e.preventDefault(); startPress(e, equip, i, slotEls, () => unequip(i), renderInv); }); }
    else d.innerHTML = SYM[SLOT_TYPES[i]];
    (i < 3 ? L : R).appendChild(d); slotEls.push(d);
  }
  drawInvChar(); // el personaje del inventario se actualiza al equipar o desequipar
}
function renderInv() {
  const grid = $('invGrid'); grid.innerHTML = ''; slotEls = [];
  inv.forEach((s, i) => {
    const d = document.createElement('div');
    d.className = 'slot' + (i === invSel ? ' sel' : '') + (s && s.id === quickId ? ' asg' : '') + (s && ITEMS[s.id].pot && potCd[s.id] > 0 ? ' cdg' : '') + (s && ITEMS[s.id].glow ? ' glow' : '');
    d._i = i; d._a = inv;
    if (s) {
      d.innerHTML = ICON[s.id] + (s.n > 1 ? '<b>' + s.n + '</b>' : '') + durBar(s);
      d.addEventListener('pointerdown', e => { e.preventDefault(); startPress(e, inv, i, slotEls, () => { invSel = i; invMsg = ''; renderInv(); }, renderInv); });
    }
    grid.appendChild(d); slotEls.push(d);
  });
  renderEquip(); refreshGold();
  const s = inv[invSel], det = $('invDetail');
  if (!s) { det.innerHTML = '<small>' + (invMsg || 'Toca un objeto o mantenlo pulsado para moverlo') + '</small>'; return; }
  const def = ITEMS[s.id], id = s.id, isMap = def.kind === 'map', isEq = def.kind === 'equip', isMat = def.kind === 'mat';
  const one = isMap || isEq || def.kind === 'whistle' || def.kind === 'rod', durTxt = isEq && def.dur ? ' · Durabilidad ' + durOf(s) + '/' + def.dur : '';
  det.innerHTML = '<div class="dn"><span class="di">' + ICON[id] + '</span><div><strong>' + def.name + (one ? '' : ' x' + s.n) + '</strong><br><small>' + def.desc + durTxt + (invMsg ? ' · ' + invMsg : '') + '</small></div></div>' +
    '<div class="db">' + (isMat ? '' : def.kind === 'rod' ? (fishPick ? '<button id="ibRod">Usar caña</button>' : '') + '<button id="ibAsg">' + (quickId === id ? 'Quitar del slot' : 'Asignar') + '</button>' : isMap ? '<button id="ibMap">Mapa</button>' : isEq ? '<button id="ibEq">Equipar</button>' : '<button id="ibUse">' + (def.kind === 'whistle' ? 'Usar' : 'Consumir') + '</button><button id="ibAsg">' + (quickId === id ? 'Quitar del slot' : 'Asignar') + '</button>') + '</div>';
  if (ritualPick) { det.querySelector('.db').innerHTML = '<button id="ibSac">Sacrificar</button>'; $('ibSac').onclick = () => ritualSacrifice(invSel); return; }
  if (isMat) return;
  if (def.kind === 'rod') { const rb = $('ibRod'); if (rb) rb.onclick = () => startFishing(id); $('ibAsg').onclick = () => { quickId = quickId === id ? null : id; invMsg = quickId ? 'Asignada al slot rápido: pulsa A en el muelle para pescar' : ''; refreshQuick(); renderInv(); }; return; }
  if (isMap) { $('ibMap').onclick = () => openMap(); return; }
  if (isEq) { $('ibEq').onclick = () => equipFromBag(invSel); return; }
  $('ibUse').onclick = () => { const r = useItem(id); if (r === 'whistle') { closeInv(); return; } invMsg = r === 'full' ? 'Vida completa' : r === 'cd' ? cdMsg(id) : r === 'norestrict' ? 'No puedes usarlo aquí' : r === 'mounted' ? 'Ya estás montado' : ''; if (!inv[invSel]) invSel = -1; renderInv(); };
  $('ibAsg').onclick = () => { quickId = quickId === id ? null : id; invMsg = quickId ? 'Asignada al slot rápido' : ''; refreshQuick(); renderInv(); };
}

/* -- Cofre de la cabaña (10 slots) -- */
let chEls = [];
function moveStack(from, i) {
  const s = from[i]; if (!s) return;
  const to = from === inv ? chestInv : inv;
  let j = to.findIndex(o => o && o.id === s.id && ITEMS[s.id].stack !== false); if (j < 0) j = to.indexOf(null);
  if (j < 0) { $('chMsg').textContent = 'Sin espacio'; sfx('deny'); return; }
  if (to[j]) to[j].n += s.n; else to[j] = s;
  from[i] = null; $('chMsg').textContent = ''; refreshQuick(); sfx('ui'); renderChest();
}
function fillGrid(grid, arr) {
  grid.innerHTML = '';
  arr.forEach((s, i) => {
    const d = document.createElement('div'); d.className = 'slot'; d._a = arr; d._i = i;
    if (s) {
      d.innerHTML = ICON[s.id] + (s.n > 1 ? '<b>' + s.n + '</b>' : '') + durBar(s);
      d.addEventListener('pointerdown', e => { e.preventDefault(); startPress(e, arr, i, chEls, () => moveStack(arr, i), renderChest); });
    }
    grid.appendChild(d); chEls.push(d);
  });
}
function renderChest() { chEls = []; fillGrid($('chGrid'), chestInv); fillGrid($('chInvGrid'), inv); }
function openChest() {
  if (paused) return;
  chestOpened = true; sfx('chest'); paused = true; clearJoy(); heldA = false; $('chMsg').textContent = '';
  renderChest(); $('chest').classList.add('on');
}
function closeChest() { sfx('chest'); $('chest').classList.remove('on'); paused = false; last = performance.now(); if (typeof groveLan !== 'undefined' && groveLan.connected && groveLan.role === 'guest') groveLan.sendSharedChest(); }
$('chClose').addEventListener('click', closeChest);

/* -- Mapa (ubicación actual) -- */
let mapRaf = 0;
function drawMapView(tm) {
  const c = $('mapCv'), g = c.getContext('2d'); g.imageSmoothingEnabled = false;
  const m = curMap, k = 240 / Math.max(m.W, m.H);
  if (curZone === 'cabin') g.drawImage(cabinBG, 0, 0);
  else if (curZone === 'house') g.drawImage(houseImg(), 0, 0);
  else {
    g.fillStyle = curZone === 'rasgadura' ? '#e6eef7' : (curZone === 'dungeon' && dun.kind === 'desert') ? '#c79a58' : (curZone === 'dungeon' && dun.kind === 'snow') ? '#c5d8e8' : curZone === 'beach' ? '#e3cf94' : (curZone === 'dungeon' && dun.sub) ? '#24444c' : (curZone === 'cave' || curZone === 'dungeon') ? '#1b1e27' : curZone === 'swamp' ? '#2b3324' : (curZone === 'ruins' || curZone === 'library') ? '#241c2e' : curZone === 'volcano' ? '#2a1612' : '#3f7a3a'; g.fillRect(0, 0, 240, 240);
    g.globalAlpha = .1; g.fillStyle = '#000';
    for (let i = 40; i < 240; i += 40) { g.fillRect(i, 0, 1, 240); g.fillRect(0, i, 240, 1); }
    g.globalAlpha = 1;
    for (const t of m.trees) {
      if (t.noDraw || t.gone || ((curZone === 'forest' || curZone === 'village') && t.struct)) continue;
      g.fillStyle = (curZone === 'cave' || curZone === 'dungeon') ? '#6a7180' : curZone === 'swamp' ? '#5a4c38' : (curZone === 'ruins' || curZone === 'library') ? '#6a6880' : curZone === 'volcano' ? '#4a4350' : '#1f4a2a'; g.fillRect(Math.round(t.x * k) - 1, Math.round(t.y * k) - 2, 3, 3);
    }
    if (curZone === 'swamp') for (const q of m.mud) { g.fillStyle = '#4a3622'; g.fillRect(Math.round(q.x * k) - 1, Math.round(q.y * k) - 1, 3, 2); }
    if (curZone === 'forest') {
      let x = Math.round(800 * k), y = Math.round(760 * k);
      g.fillStyle = '#8b5a2b'; g.fillRect(x - 5, y - 6, 10, 6); g.fillStyle = '#a8412e'; g.fillRect(x - 6, y - 9, 12, 3);
      x = Math.round(1320 * k); y = Math.round(520 * k);
      g.fillStyle = '#7a7e86'; g.fillRect(x - 5, y - 6, 10, 6); g.fillStyle = '#0b0d12'; g.fillRect(x - 2, y - 4, 4, 4);
      x = Math.round(OAK.x * k); y = Math.round(OAK.y * k); g.fillStyle = '#2d6a38'; g.fillRect(x - 6, y - 9, 13, 10); g.fillStyle = '#5b3a1e'; g.fillRect(x - 1, y + 1, 3, 3);
      { const vx = Math.round(1490 * k), vy = Math.round(1478 * k); g.fillStyle = '#4a4350'; g.fillRect(vx - 9, vy - 3, 18, 6); g.fillRect(vx - 6, vy - 7, 12, 5); g.fillStyle = '#e8501a'; g.fillRect(vx - 2, vy - 9, 4, 3); g.fillStyle = '#3a3338'; g.fillRect(Math.round(1340 * k), vy + 5, Math.round(250 * k), 4); }
      x = Math.round(20 * k) + 3; y = Math.round(118 * k); g.fillStyle = '#1b2a1c'; g.fillRect(x - 3, y - 4, 6, 8); g.fillStyle = '#a9c4a0'; g.fillRect(x - 1, y - 2, 2, 4);
    } else if (curZone === 'swamp') { const x = Math.round(SW.exit.x * k), y = Math.round(SW.exit.y * k); g.fillStyle = '#bfa06a'; g.fillRect(x - 3, y - 3, 5, 7); g.fillStyle = '#8a4fc7'; g.fillRect(Math.round(RU.x * k) - 3, Math.round(RU.y * k) - 4, 6, 7); g.fillStyle = '#1d1a28'; g.fillRect(Math.round(RU.x * k) - 1, Math.round(RU.y * k) - 1, 2, 4); }
    else if (curZone === 'volcano') { for (const l of m.lava) { g.fillStyle = '#e8501a'; g.fillRect(Math.round(l.x * k) - 2, Math.round(l.y * k) - 2, Math.max(3, Math.round(l.r * k * 1.4)), Math.max(3, Math.round(l.r * k * 1.4))); } if (vol.floor === 5 && titanDead) { const x = Math.round(320 * k), y = Math.round(600 * k); g.fillStyle = '#bff3ff'; g.fillRect(x - 3, y - 3, 6, 5); } }
    else if (curZone === 'ruins') { const x = Math.round(320 * k), y = Math.round(612 * k); g.fillStyle = '#bfa06a'; g.fillRect(x - 3, y - 3, 6, 5); }
    else if (curZone === 'village') { drawVillageIcons(g, k); }
    else if (curZone === 'dungeon') { g.fillStyle = dun.doorOn ? '#7dff7a' : '#4a4958'; g.fillRect(112, 18, 16, 10); if (dun.stairsOn) { g.fillStyle = '#bff3ff'; g.fillRect(192, 194, 8, 8); } g.fillStyle = '#2b2a35'; g.fillRect(112, 222, 16, 6); }
    else { { const dx0 = Math.round(320 * k), dy0 = Math.round(76 * k); g.fillStyle = '#7a7e86'; g.fillRect(dx0 - 6, dy0 - 10, 13, 10); g.fillStyle = '#0b0d12'; g.fillRect(dx0 - 3, dy0 - 7, 7, 7); g.fillStyle = '#d6202a'; g.fillRect(dx0 - 1, dy0 - 5, 3, 2); }
      const x = Math.round(320 * k), y = Math.round(592 * k); g.fillStyle = '#bff3ff'; g.fillRect(x - 3, y - 3, 7, 7); g.fillStyle = '#4fa8c9'; g.fillRect(x - 1, y - 1, 3, 3); }
  }
  drawExtraMap(g, k);
  const px0 = Math.round(P.x * k), py0 = Math.round(P.y * k), on = (Math.floor(tm / 300) & 1);
  g.fillStyle = '#ffffff'; g.fillRect(px0 - 3, py0 - 3, 7, 7); g.fillStyle = on ? '#ff3b30' : '#b5160d'; g.fillRect(px0 - 2, py0 - 2, 5, 5);
}
function mapLoop(t) { if (!$('mapView').classList.contains('on')) return; drawMapView(t); mapRaf = requestAnimationFrame(mapLoop); }
function openMap() { if (curZone === 'rasgadura') { toast('No tienes un registro del mapa de esta zona.'); return; } $('mapTitle').textContent = 'Mapa · ' + (curZone === 'dungeon' && dun.sub ? 'Ruinas Submarinas' : curZone === 'dungeon' && dun.kind ? (dun.kind === 'desert' ? 'Ruinas del Oasis' : 'El Iglú') : ZN[curZone]) + (curZone === 'dungeon' ? ' · Piso ' + dun.floor : ''); $('mapView').classList.add('on'); sfx('ui'); drawMapView(0); mapRaf = requestAnimationFrame(mapLoop); }
function closeMap() { $('mapView').classList.remove('on'); cancelAnimationFrame(mapRaf); }
$('mapClose').addEventListener('click', closeMap);

/* -- Habilidades (árbol con niveles) -- */
const POS = { vit: [55, 28], dsh: [163, 28], feet: [254, 28], sed: [28, 92], thorns: [82, 92], shk: [136, 92], fil: [190, 92], greed: [254, 92], breath: [28, 156], smash: [136, 156], mark: [190, 156], dag: [250, 156] };
const LINKS = [['vit', 'sed'], ['vit', 'thorns'], ['sed', 'breath'], ['dsh', 'shk'], ['shk', 'smash'], ['dsh', 'fil'], ['fil', 'mark'], ['fil', 'dag'], ['feet', 'greed']];
function renderSkills() {
  $('skPts').innerHTML = 'Puntos de habilidad: <b>' + P.sp + '</b>';
  let h = '<svg class="lines" viewBox="0 0 300 190" preserveAspectRatio="none">';
  for (const l of LINKS) {
    const a = l[0], b = l[1], on = skLv(a) > 0;
    h += '<line x1="' + POS[a][0] + '" y1="' + POS[a][1] + '" x2="' + POS[b][0] + '" y2="' + POS[b][1] + '" stroke="' + (on ? '#7dff7a' : '#3d5a45') + '" stroke-width="3" stroke-dasharray="' + (on ? 'none' : '5 4') + '"/>';
  }
  h += '</svg>';
  for (const id of SK_ORDER) {
    const lv = skLv(id), st = skillState(id);
    h += '<div class="skn ' + st + (id === skSel ? ' sel' : '') + '" data-id="' + id + '" style="left:calc(' + (POS[id][0] / 3) + '% - 23px);top:' + (POS[id][1] - 23) + 'px">' + ICON[id] + (lv ? '<i class="lv">' + lv + '</i>' : '') + '</div>';
  }
  $('skTree').innerHTML = h;
  renderSkillDetail();
}
function renderSkillDetail() {
  const det = $('invDetail');
  if (!skSel) { det.innerHTML = '<small>Toca una habilidad para ver sus detalles</small>'; return; }
  const id = skSel, d = SKILLS[id], lv = skLv(id), st = skillState(id);
  const cost = lv < d.max ? d.costs[lv] : 0;
  let h = '<div class="dn"><span class="di">' + ICON[id] + '</span><div><strong>' + d.name + '</strong> <small>(' + (d.type === 'p' ? 'Pasiva' : 'Activa') + (d.max > 1 ? ' · Nv. ' + lv + '/' + d.max : '') + ')</small><br><small>' + d.d(Math.max(1, lv)) + (lv > 0 && lv < d.max ? ' <i>Siguiente: ' + d.d(lv + 1) + '</i>' : '') + '</small></div></div>';
  let note = '', btns = '';
  if (lv === 0) {
    if (d.req && !skLv(d.req)) note = 'Requiere: ' + SKILLS[d.req].name;
    else if (P.sp < cost) note = 'Te faltan ' + (cost - P.sp) + ' PH';
    btns += '<button id="skUnl"' + (st === 'ready' ? '' : ' disabled') + '>Desbloquear (' + cost + ' PH)</button>';
  } else {
    if (lv < d.max) btns += '<button id="skUnl"' + (st === 'ready' ? '' : ' disabled') + '>Mejorar a Nv. ' + (lv + 1) + ' (' + cost + ' PH)</button>';
    if (lv < d.max && P.sp < cost) note = 'Te faltan ' + (cost - P.sp) + ' PH';
    if (d.type === 'a') btns += '<button id="skH1">' + (slotH[0] === id ? 'Quitar de H1' : 'Asignar a H1') + '</button><button id="skH2">' + (slotH[1] === id ? 'Quitar de H2' : 'Asignar a H2') + '</button>' + (upg.spell === 2 ? '<button id="skH3">' + (slotH[2] === id ? 'Quitar de H3' : 'Asignar a H3') + '</button>' : '');
    else if (lv >= d.max) note = 'Nivel máximo · pasiva automática';
  }
  h += '<div class="db">' + btns + '</div>' + (note ? '<small class="warn">' + note + '</small>' : '');
  det.innerHTML = h;
  const u = $('skUnl'); if (u) u.onclick = () => { if (unlockSkill(id)) { renderInvTabs(); renderSkills(); } };
  const b1 = $('skH1'), b2 = $('skH2');
  if (b1) b1.onclick = () => { assignSkill(id, 0); renderSkills(); };
  if (b2) b2.onclick = () => { assignSkill(id, 1); renderSkills(); };
  const b3 = $('skH3'); if (b3) b3.onclick = () => { assignSkill(id, 2); renderSkills(); };
}
$('skTree').addEventListener('click', e => {
  const n = e.target && e.target.closest ? e.target.closest('.skn') : null;
  if (!n) return; skSel = n.getAttribute('data-id'); renderSkills();
});

/* -- Mejoras (Corazón de Araña) -- */
let upSel = false;
const UPG_DEF = {
  heart: { icon: 'sheart', name: 'Corazón de Araña', desc: '+20 HP máx permanente. Las arañas normales te huyen y no atacan (las de élite no). No se puede vender.', hint: 'Algo muy temido lo guarda en lo más profundo de la mazmorra.' },
  lung: { icon: 'lung', name: 'Pulmón de Kraken', desc: '+3 DEF base y permite respirar bajo el agua sin perder burbujas. No se puede vender.', hint: 'Lo guarda el jefe de las Ruinas Submarinas.' },
  spell: { icon: 'spell', name: 'Hechizo de Habilidad', desc: 'Desbloquea permanentemente el tercer slot de habilidad (H3). No se puede vender.', hint: 'Un hechicero lo guarda en una biblioteca prohibida.' },
  core: { icon: 'score', name: 'Núcleo de Magma', desc: 'Inmunidad permanente al fuego (quemaduras y lava) y +3 de daño base permanente. No se puede vender.', hint: 'Arde en el corazón de un volcán, custodiado por un titán.' }
};
function renderUpgrades() {
  const g = $('upGrid'); g.innerHTML = '';
  ['heart', 'spell', 'core', 'lung', '_', 'fur', 'wis', '_', '_', '_'].forEach(k => {
    if (k === '_') { const e = document.createElement('div'); e.className = 'slot'; g.appendChild(e); return; }
    const d = document.createElement('div'); d.className = 'slot' + (upSel === k ? ' sel' : '') + (upg[k] === 0 ? ' shade' : '');
    d.innerHTML = ICON[UPG_DEF[k].icon] + (upg[k] === 2 ? '<b>✓</b>' : ''); d.addEventListener('click', () => { upSel = k; renderUpgrades(); }); g.appendChild(d);
  });
  
  const det = $('invDetail');
  if (!upSel) { det.innerHTML = '<small>Aquí se guardan las mejoras permanentes que consigas. Toca una.</small>'; return; }
  const k = upSel, u = UPG_DEF[k];
  if (upg[k] === 0) { det.innerHTML = '<div class="dn"><span class="di shade">' + ICON[u.icon] + '</span><div><strong>???</strong><br><small>Aún no lo has obtenido. ' + u.hint + '</small></div></div>'; return; }
  det.innerHTML = '<div class="dn"><span class="di">' + ICON[u.icon] + '</span><div><strong>' + u.name + '</strong><br><small>' + u.desc + '</small></div></div><div class="db">' + (upg[k] === 1 ? '<button id="upUse">Consumir</button>' : '<button disabled>Ya consumido</button>') + '</div>';
  const b = $('upUse');
  if (b) b.onclick = () => { upg[k] = 2; const old = P.max; recalcMax(); P.hp = Math.min(P.max, P.hp + (P.max - old)); spark(P.x, P.y - 8, 16, k === 'core' ? '#ff9a3d' : k === 'spell' ? '#b88cff' : '#ff6b6b', 80, 0, TAU); sfx('levelup'); if (k === 'spell') { refreshHSlots(); toast('¡Slot de habilidad H3 desbloqueado!'); } renderUpgrades(); renderInvTabs(); };
}
$('tabU').addEventListener('click', () => { invTab = 'up'; upSel = false; renderInvAll(); });

$('tabO').addEventListener('click', () => { invTab = 'obj'; renderInvAll(); });
$('tabS').addEventListener('click', () => { invTab = 'sk'; renderInvAll(); });

function openInventory() {
  if (paused) return;  paused = true; clearJoy(); heldA = false; invSel = -1; invMsg = ''; invTab = 'obj';
  renderInvAll(); drawInvChar(); $('inv').classList.add('on');
}
function closeInv() { fishPick = false; if (ritualPick) { ritualPick = false; ritualFail('Debes sacrificar algo valioso'); } $('inv').classList.remove('on'); paused = false; last = performance.now(); }
$('invClose').addEventListener('click', closeInv);
$('invX').addEventListener('click', closeInv);

/* =====================================================================
   Guardado y carga (localStorage)
   ===================================================================== */
const SAVE_KEY = n => 'grovebound_save_' + n;
function snapshot() {
  const fb = curZone === 'forest' ? { boars, items } : store.forest;
  const en = o => ({ type: o.type, x: o.x, y: o.y, hp: o.hp });
  return {
    v: 4, t: Date.now(), name: groveCharacterName, lvl: P.lvl, zone: curZone,
    P: { x: P.x, y: P.y, hp: P.hp, xp: P.xp, sp: P.sp, ang: P.ang },
    inv: inv.map(s => s ? { id: s.id, n: s.n, dur: s.dur } : null), chest: chestInv.map(s => s ? { id: s.id, n: s.n, dur: s.dur } : null),
    chestOpened, gold, equip: equip.map(s => s ? { id: s.id, dur: s.dur } : null), elder: { met: elderMet, idx: elderIdx }, house: curHouse,
    upg: { heart: upg.heart, core: upg.core, spell: upg.spell, lung: upg.lung, fur: upg.fur, wis: upg.wis }, smithFreed, bossDefeated, elderReward, fangSeen, smithFangDone, dungeon: curZone === 'dungeon' ? { floor: dun.floor, seed: dun.seed, sub: !!dun.sub, kind: dun.kind || null } : null,
    quickId, sk: Object.assign({}, sk), slotH: slotH.slice(), cds: Object.assign({}, cds),
    fallen: MAPS.forest.trees.reduce((a, t, i) => { if (t.v !== t.v0) a.push(i); return a; }, []),
    forest: { init: curZone === 'forest' ? true : store.forest.init, boars: fb.boars.filter(b => !b.dying).map(en), items: fb.items.map(i => ({ id: i.id, x: i.x, y: i.y })) },
    cave: curZone === 'cave' ? { seed: caveSeed, enemies: boars.filter(b => !b.dying).map(en) } : null,
    swamp: curZone === 'swamp' ? { enemies: boars.filter(b => !b.dying).map(en) } : null, ruins: curZone === 'ruins' ? { enemies: boars.filter(b => !b.dying).map(en) } : null, volcano: curZone === 'volcano' ? { seed: vol.seed } : null, titanDead, toadOpen: TOAD.open, dayT: Math.round(dayT * 10) / 10, stats, qClaimed,
    kills, alch: alchWalking ? 2 : alchStage, runes: { forest: RUNES.forest.on, swamp: RUNES.swamp.on, beach: RUNES.beach.on }, pet: petType, wolf: wolfUnlocked, libOpen, wizDead, mount: P.mount || null, thorn: thornBurned, fisher: fisherFreed, kraken: krakenDead, ritual: ritualOn, sphinx: sphinxDead, yeti: yetiDead
  };
}
function readSlot(n) {
  try { const d = JSON.parse(localStorage.getItem(SAVE_KEY(n))); return d && typeof d.lvl === 'number' ? d : null; } catch (_) { return null; }
}
function saveGame(n) {
  try { localStorage.setItem(SAVE_KEY(n), JSON.stringify(snapshot())); return true; } catch (_) { return false; }
}
const num = (v, d) => (typeof v === 'number' && isFinite(v) ? v : d);
function loadGame(n) {
  const d = readSlot(n); if (!d) return false;
  if (typeof d.name === 'string') { groveCharacterName = d.name.slice(0,18); try { localStorage.setItem('grovebound_player_name', groveCharacterName); } catch (_) {} const nameEl = $('characterName'); if (nameEl) nameEl.value = groveCharacterName; }
  resetGame();
  try {
    sk = {}; let refund = 0;
    for (const k in (d.sk || {})) { const v = d.sk[k]; if (SKILLS[k]) sk[k] = clamp(v === true ? 1 : Math.floor(num(v, 0)), 0, SKILLS[k].max); else if (OLD_COST[k] && v) refund += OLD_COST[k]; }
    P.lvl = Math.max(1, Math.floor(num(d.lvl, 1))); recalcMax();
    inv.fill(null);
    const ld = (s, n) => { const o = { id: s.id, n }; if (ITEMS[s.id].dur) o.dur = clamp(Math.floor(num(s.dur, ITEMS[s.id].dur)), 1, ITEMS[s.id].dur); return o; };
    (d.inv || []).slice(0, 10).forEach((s, i) => { if (s && ITEMS[s.id] && s.n > 0) inv[i] = ld(s, Math.floor(s.n)); });
    chestInv.fill(null); chestOpened = d.chestOpened !== false;
    gold = Math.max(0, Math.floor(num(d.gold, 0))); equip.fill(null);
    (d.equip || []).slice(0, 6).forEach((s, i) => { if (s && ITEMS[s.id] && ITEMS[s.id].kind === 'equip' && ITEMS[s.id].slot === SLOT_TYPES[i]) equip[i] = ld(s, 1); });
    (d.chest || []).slice(0, 10).forEach((s, i) => { if (s && ITEMS[s.id] && s.n > 0) chestInv[i] = ld(s, Math.floor(s.n)); });
    quickId = ITEMS[d.quickId] ? d.quickId : null;
    const owns = id => inv.some(s => s && s.id === id) || chestInv.some(s => s && s.id === id) || equip.some(s => s && s.id === id);
    shopHas.sword = !owns('sword'); shopHas.armor = !owns('armor');
    upg = { heart: clamp(Math.floor(num(d.upg && d.upg.heart, 0)), 0, 2), core: clamp(Math.floor(num(d.upg && d.upg.core, 0)), 0, 2), spell: clamp(Math.floor(num(d.upg && d.upg.spell, 0)), 0, 2), lung: clamp(Math.floor(num(d.upg && d.upg.lung, 0)), 0, 2), fur: clamp(Math.floor(num(d.upg && d.upg.fur, 0)), 0, 2), wis: clamp(Math.floor(num(d.upg && d.upg.wis, 0)), 0, 2) }; smithFreed = !!d.smithFreed; bossDefeated = !!d.bossDefeated; elderReward = !!d.elderReward; titanDead = !!d.titanDead; fangSeen = !!d.fangSeen; smithFangDone = !!d.smithFangDone; dayT = clamp(num(d.dayT, 0), 0, DAY_LEN - .1); dayCount = 0; stats = Object.assign({ kills: {}, dashes: 0, backstabs: 0, spiderDun: 0, fangs: 0, gold: 0 }, d.stats || {}); stats.kills = Object.assign({}, (d.stats && d.stats.kills) || {}); qClaimed = Object.assign({}, d.qClaimed || {}); lastGold = -1; if (bossDefeated && !(stats.kills.boss > 0)) stats.kills.boss = 1; toadSet(!!d.toadOpen); recalcMax();
    elderMet = !!(d.elder && d.elder.met); elderIdx = d.elder ? Math.max(0, Math.floor(num(d.elder.idx, 0))) : 0; curHouse = clamp(Math.floor(num(d.house, 0)), 0, 2); loadV11(d); ritualOn = !!d.ritual; sphinxDead = !!d.sphinx; yetiDead = !!d.yeti;
    slotH = [null, null, null]; (d.slotH || []).slice(0, 3).forEach((id, i) => { if (id && sk[id] && SKILLS[id].type === 'a' && (i < 2 || upg.spell === 2)) slotH[i] = id; });
    cds = {}; for (const k in (d.cds || {})) if (SKILLS[k]) cds[k] = clamp(num(d.cds[k], 0), 0, SKILLS[k].cd || 0);
    if ((d.v || 0) >= 3) (d.fallen || []).forEach(i => { const t = MAPS.forest.trees[i]; if (t && t.v === 1) t.v = 3; });
    const mkEn = o => { const t = ET[o.type] ? o.type : 'boar', b = newBoar(num(o.x, 800), num(o.y, 800), t); b.hp = clamp(num(o.hp, b.max), 1, b.max); return b; };
    const mkIt = o => ({ id: o.id, x: num(o.x, 800), y: num(o.y, 800), z: 0, vz: 0, landed: true, bounce: 1, t: 0 });
    const fo = d.forest || { init: true, boars: d.boars || [], items: d.items || [] }; // compatible con guardados antiguos
    store.forest = { boars: (fo.boars || []).map(mkEn), items: (fo.items || []).filter(o => ITEMS[o.id]).map(mkIt), spawnT: 3, init: fo.init !== false };
    const z = d.zone || 'forest';
    if (z === 'volcano' && d.volcano) { curZone = 'volcano'; buildVolcanoFloor(5, num(d.volcano.seed, 1)); boars = []; items = []; titanDead = true; vol = { floor: 5, seed: num(d.volcano.seed, 1), cleared: true, doorOn: false, spawned: true, corpse: { x: 320, y: 170 } }; }
    else if (z === 'ruins' && d.ruins) { curZone = 'ruins'; useMap(MAPS.ruins); boars = (d.ruins.enemies || []).map(mkEn); items = []; spawnT = 4; blackWaves = []; }
    else if (z === 'swamp' && d.swamp) { curZone = 'swamp'; useMap(MAPS.swamp); boars = (d.swamp.enemies || []).map(mkEn); items = []; spawnT = 4; }
    else if (z === 'cave' && d.cave) { curZone = 'cave'; buildCave(num(d.cave.seed, 1)); boars = (d.cave.enemies || []).map(mkEn); items = []; spawnT = 4; }
    else if (z === 'cabin') { curZone = 'cabin'; useMap(MAPS.cabin); boars = []; items = []; }
    else if (z === 'dungeon' && d.dungeon) {
      curZone = 'dungeon'; const fl = clamp(Math.floor(num(d.dungeon.floor, 1)), 1, 10); buildDungeonFloor(fl, num(d.dungeon.seed, 1), !!d.dungeon.sub, d.dungeon.kind); boars = []; items = [];
      dun = { floor: fl, seed: num(d.dungeon.seed, 1), cleared: true, doorOn: fl < 10, stairsOn: fl === 5 || (fl === 10 && bossDefeated), smith: null, corpse: fl === 10 && bossDefeated ? { x: 120, y: 98 } : null, ev: '', evT: 0, spawned: true };
      dun.sub = !!d.dungeon.sub; dun.kind = d.dungeon.kind === 'desert' || d.dungeon.kind === 'snow' ? d.dungeon.kind : null; if (dun.kind) { dun.doorOn = false; dun.stairsOn = fl === 5; dun.corpse = fl === 5 ? { x: 120, y: 98 } : null; } dun.wl = 0; dun.wlT = 0; dun.airTick = 0; dun.fisher = null; if (dun.sub) { dun.doorOn = fl < 5; dun.stairsOn = fl === 5; } P.air = 10; P.pullT = 0; whirls = [];
    }
    else if (z === 'rasgadura') { curZone = 'rasgadura'; useMap(getRas()); boars = []; items = []; spawnRas(); }
    else if (z === 'beach') { curZone = 'beach'; useMap(MAPS.beach); boars = []; items = []; spawnCrabs(); }
    else if (z === 'library' && d.wizDead) { curZone = 'library'; useMap(MAPS.library); boars = []; items = []; }
    else if (z === 'village') { curZone = 'village'; useMap(MAPS.village); boars = []; items = []; }
    else if (z === 'house') { curZone = 'house'; useMap(houseMap()); syncSmith(); syncAlchHouse(); boars = []; items = []; }
    else { curZone = 'forest'; useMap(MAPS.forest); boars = store.forest.boars; items = store.forest.items; spawnT = 3; }
    const p = d.P || {};
    P.x = clamp(num(p.x, 800), MINX, MAXX); P.y = clamp(num(p.y, 800), MINY, MAXY);
    P.hp = clamp(num(p.hp, P.max), 1, P.max); P.xp = Math.max(0, num(p.xp, 0));
    if ((d.v || 0) < 4) { const pv = P.lvl > 1 ? xpNeed(P.lvl - 1) : 0; P.xp = pv + Math.min(P.xp, Math.max(0, xpNeed(P.lvl) - pv - 1)); } // guardados antiguos: la XP era por nivel
    P.sp = Math.max(0, Math.floor(num(p.sp, 0))) + refund; P.ang = num(p.ang, Math.PI / 2);
    kills = Math.max(0, Math.floor(num(d.kills, 0)));
  } catch (_) { resetGame(); return false; }
  if (MOUNT_NO.includes(curZone)) P.mount = null; mountEnt = null; syncPet();
  graceUntil = gt + CFG.grace; hpGhost = P.hp / P.max; snapCam(); setTrack(curZone === 'dungeon' ? dunTrack() : ZT[curZone]); refreshQuick(); refreshHSlots();
  return true;
}

/* =====================================================================
   Menú principal, pausa, opciones
   ===================================================================== */
let slotsMode = null, arm = null, armTimer = 0, slotMsg = '', exitAfterSave = false, ovOrigin = 'pause', inMenu = true;
let musicOn = true, sfxOn = true;
try { musicOn = localStorage.getItem('grovebound_music') !== '0'; sfxOn = localStorage.getItem('grovebound_sfx') !== '0'; } catch (_) {}
function showView(v) {
  $('ovBtn').style.display = v === 'base' ? '' : 'none';
  $('ovExtra').style.display = v === 'base' ? 'flex' : 'none';
  $('slotsView').style.display = v === 'slots' ? 'block' : 'none';
  [['optView', 'opt'], ['confView', 'conf'], ['lconfView', 'lconf'], ['deathView', 'death'], ['dunView', 'dun'], ['runeView', 'rune'], ['exitView', 'exit'], ['descView', 'desc'], ['bestView', 'best'], ['questView', 'quest']].forEach(p => { $(p[0]).style.display = v === p[1] ? 'flex' : 'none'; });
  $('ovTitle').classList.toggle('big', v === 'lconf' || v === 'death' || v === 'dun' || v === 'conf' || v === 'exit' || v === 'desc' || v === 'quest' || v === 'rune');
}
function resumeFromOverlay() { $('overlay').classList.remove('on'); paused = false; last = performance.now(); ovAction = null; }
function closeOverlayOnly() { $('overlay').classList.remove('on'); }
function openPause() {
  ovOrigin = 'pause'; openOverlay('Pausa', 'Juego en pausa', 'Continuar'); showView('base');
}
function pauseView() {
  slotsMode = null; arm = null; exitAfterSave = false;
  $('ovTitle').textContent = 'Pausa'; $('ovMsg').textContent = 'Juego en pausa'; showView('base');
}
function showConfirm() {
  $('ovTitle').textContent = 'Menú Principal'; $('ovMsg').textContent = '¿Quieres guardar tu partida antes de salir?'; showView('conf');
}
function setArm(type, n) {
  arm = { type, n }; clearTimeout(armTimer);
  armTimer = setTimeout(() => { arm = null; if (slotsMode) renderSlots(); }, 3000);
}
function showSlots(mode, exit, enter, descend) {
  slotsMode = mode; arm = null; slotMsg = ''; exitAfterSave = !!exit; enterAfterSave = !!enter; descendAfterSave = !!descend;
  $('ovTitle').textContent = descend ? 'Guardar y bajar' : enter ? 'Guardar y entrar' : exit ? 'Guardar y salir' : mode === 'save' ? 'Guardar partida' : 'Cargar partida';
  showView('slots'); renderSlots();
}
function renderSlots() {
  let h = '';
  for (let n = 1; n <= 3; n++) {
    const d = readSlot(n);
    const owArm = arm && arm.type === 'ow' && arm.n === n, delArm = arm && arm.type === 'del' && arm.n === n;
    const title = 'Ranura ' + n + ' — ' + (d ? 'Nv. ' + d.lvl : 'Vacía');
    const sub = owArm ? 'Toca de nuevo para sobrescribir' : d ? (ZN[d.zone] || 'Bosque') + ' · ' + new Date(d.t).toLocaleString() : (slotsMode === 'save' ? 'Toca para guardar aquí' : 'Sin partida guardada');
    h += '<div class="srow"><button class="ovb sinfo' + (owArm ? ' arm' : '') + '" data-act="go" data-n="' + n + '"' + (slotsMode === 'load' && !d ? ' disabled' : '') + '>' + title + '<small>' + sub + '</small></button>' +
      '<button class="ovb' + (delArm ? ' arm' : '') + '" data-act="del" data-n="' + n + '"' + (d ? '' : ' disabled') + '>' + (delArm ? '¿Seguro?' : 'Borrar') + '</button></div>';
  }
  $('slotList').innerHTML = h; $('ovMsg').textContent = slotMsg;
}
$('slotList').addEventListener('click', e => {
  const b = e.target && e.target.closest ? e.target.closest('button') : null;
  if (!b || b.disabled) return;
  const n = +b.getAttribute('data-n'), act = b.getAttribute('data-act');
  if (act === 'del') {
    if (arm && arm.type === 'del' && arm.n === n) { arm = null; try { localStorage.removeItem(SAVE_KEY(n)); } catch (_) {} slotMsg = 'Ranura ' + n + ' borrada'; }
    else setArm('del', n);
  } else if (slotsMode === 'save') {
    if (readSlot(n) && !(arm && arm.type === 'ow' && arm.n === n)) setArm('ow', n);
    else {
      arm = null;
      if (saveGame(n)) { if (descendAfterSave) { descendAfterSave = false; resumeFromOverlay(); if (descNext) descNext(); return; } if (enterAfterSave) { enterAfterSave = false; resumeFromOverlay(); (dunNext || startDungeon)(); return; } if (exitAfterSave) { exitAfterSave = false; goMenu(); return; } slotMsg = 'Partida guardada en la ranura ' + n; }
      else slotMsg = 'No se pudo guardar (almacenamiento no disponible)';
    }
  } else {
    if (ovOrigin === 'pause') { pendingLoad = n; $('ovTitle').textContent = '¿Seguro que quieres cargar la partida?'; $('ovMsg').textContent = 'Perderás el progreso que no hayas guardado.'; showView('lconf'); return; }
    if (doLoad(n)) return;
    slotMsg = 'No se pudo cargar esa partida';
  }
  renderSlots();
});
$('ovSave').addEventListener('click', () => { if (!canSaveNow()) { $('ovMsg').textContent = saveBlockMsg(); sfx('deny'); return; } showSlots('save'); });
$('ovLoad').addEventListener('click', () => showSlots('load'));
$('ovOpt').addEventListener('click', () => showOptions());
$('ovMenu').addEventListener('click', showConfirm);
$('cfSave').addEventListener('click', () => { if (!canSaveNow()) { $('ovMsg').textContent = saveBlockMsg(); sfx('deny'); return; } showSlots('save', true); });
$('cfNo').addEventListener('click', () => goMenu());
$('cfCancel').addEventListener('click', pauseView);
$('slotBack').addEventListener('click', () => { if (descendAfterSave) { descendAfterSave = false; showDescView(); } else if (enterAfterSave) { enterAfterSave = false; showDunView(); } else if (exitAfterSave) { exitAfterSave = false; showConfirm(); } else if (ovOrigin === 'menu') closeOverlayOnly(); else pauseView(); });
$('optBack').addEventListener('click', () => { if (ovOrigin === 'menu') closeOverlayOnly(); else pauseView(); });

function refreshOpt() {
  $('optMusic').textContent = 'Música: ' + (musicOn ? 'Sí' : 'No'); $('optSfx').textContent = 'Efectos (SFX): ' + (sfxOn ? 'Sí' : 'No');
}
function showOptions() { $('ovTitle').textContent = 'Opciones'; $('ovMsg').textContent = ''; refreshOpt(); showView('opt'); }
function applyMusicVol() {
  if (!AC || !musicBus) return;
  const t = AC.currentTime; musicBus.gain.cancelScheduledValues(t); musicBus.gain.setValueAtTime(musicBus.gain.value, t);
  musicBus.gain.linearRampToValueAtTime(musicOn ? .2 : 0, t + .3);
}
$('optMusic').addEventListener('click', () => { musicOn = !musicOn; applyMusicVol(); try { localStorage.setItem('grovebound_music', musicOn ? '1' : '0'); } catch (_) {} refreshOpt(); });
$('optSfx').addEventListener('click', () => { sfxOn = !sfxOn; try { localStorage.setItem('grovebound_sfx', sfxOn ? '1' : '0'); } catch (_) {} refreshOpt(); if (sfxOn) sfx('ui'); });

/* ---- Menú principal ---- */
let menuRaf = 0, menuBG = null; const flies = [];
function buildMenuBG() {
  const r = mulberry32(5), W = 180, H = 320;
  const mix = (a, b, t) => a.map((v, i) => Math.round(v + (b[i] - v) * t));
  const top = [10, 12, 38], mid = [40, 44, 92], hor = [176, 92, 96];
  return mk(W, H, g => {
    for (let y = 0; y < 230; y++) { const t = y / 230, c = t < .6 ? mix(top, mid, t / .6) : mix(mid, hor, (t - .6) / .4); px(g, 0, y, W, 1, 'rgb(' + c.join(',') + ')'); }
    for (let i = 0; i < 70; i++) { g.globalAlpha = .3 + r() * .7; px(g, (r() * W) | 0, (r() * 150) | 0, 1, 1, '#ffffff'); } g.globalAlpha = 1;
    circ(g, 132, 62, 15, '#fff2c8'); circ(g, 128, 58, 11, '#fffbe8'); px(g, 134, 66, 3, 2, '#e9dfba'); px(g, 126, 70, 2, 2, '#e9dfba');
    g.globalAlpha = .14; circ(g, 132, 62, 24, '#fff2c8'); g.globalAlpha = 1;
    for (let x = 0; x < W; x++) { const h1 = 210 + Math.sin(x * .05) * 12 + Math.sin(x * .13) * 5; px(g, x, h1, 1, 120, '#232a4d'); }
    for (let i = 0; i < 20; i++) { const x = i * 9 + r() * 5, b = 232 + r() * 6; tri(g, x, b - 36, 36, 9, '#16294a'); }
    for (let i = 0; i < 15; i++) { const x = i * 12 + r() * 6, b = 258 + r() * 6; tri(g, x, b - 56, 56, 13, '#0f2a22'); }
    px(g, 0, 262, W, H - 262, '#0a1a12');
    px(g, 30, 238, 38, 28, '#1a1410'); tri(g, 49, 218, 22, 28, '#120e0b'); px(g, 36, 246, 8, 8, '#ffcf6b'); px(g, 52, 250, 7, 16, '#0d0a08'); px(g, 56, 220, 6, 12, '#120e0b');
    tri(g, 12, 168, 120, 36, '#07110c'); tri(g, 168, 150, 140, 40, '#07110c'); tri(g, 150, 190, 100, 28, '#09160f');
    px(g, 0, 290, W, 30, '#050c08');
    for (let i = 0; i < 40; i++) px(g, (r() * W) | 0, 290 + ((r() * 28) | 0), 1, 3, '#0c2017');
  });
}
function menuLoop(t) {
  if (inMenu) menuRaf = requestAnimationFrame(menuLoop); else return;
  const g = $('menuCv').getContext('2d'); g.imageSmoothingEnabled = false;
  g.drawImage(menuBG, 0, 0);
  const s = t / 1000;
  const flick = .75 + .25 * Math.sin(s * 9) * Math.sin(s * 3.1);
  g.globalAlpha = .25 * flick; px(g, 33, 243, 14, 14, '#ffcf6b'); g.globalAlpha = 1;
  for (const f of flies) {
    const x = f.x + Math.sin(s * f.sp + f.ph) * f.ax, y = f.y + Math.cos(s * f.sp * .8 + f.ph) * f.ay;
    g.globalAlpha = .4 + .6 * Math.abs(Math.sin(s * f.sp * 1.7 + f.ph)); px(g, Math.round(x), Math.round(y), 2, 2, '#e8ff9a'); g.globalAlpha = .18; px(g, Math.round(x) - 1, Math.round(y) - 1, 4, 4, '#e8ff9a');
  }
  g.globalAlpha = 1;
}
function showMenu() {
  inMenu = true; paused = true; clearJoy(); heldA = false;
  $('menu').classList.remove('off'); $('menuMain').style.display = 'flex'; $('bye').style.display = 'none';
  if (!menuBG) { menuBG = buildMenuBG(); const r = mulberry32(9); for (let i = 0; i < 18; i++) flies.push({ x: r() * 180, y: 190 + r() * 110, ax: 6 + r() * 14, ay: 4 + r() * 10, sp: .5 + r() * 1.2, ph: r() * 6 }); }
  setTrack('cabin'); cancelAnimationFrame(menuRaf); menuRaf = requestAnimationFrame(menuLoop);
}
function hideMenu() { inMenu = false; $('menu').classList.add('off'); cancelAnimationFrame(menuRaf); paused = false; last = performance.now(); }
function goMenu() { exitAfterSave = false; $('overlay').classList.remove('on'); $('chest').classList.remove('on'); $('inv').classList.remove('on'); fx.phase = 0; showMenu(); }
$('mNew').addEventListener('click', () => { resetGame(); hideMenu(); setTrack('cabin'); fx.phase = 2; fx.t = 0; });
$('mLoad').addEventListener('click', () => { ovOrigin = 'menu'; openOverlay('Cargar partida', '', 'x'); showSlots('load'); });
$('mOpt').addEventListener('click', () => { ovOrigin = 'menu'; openOverlay('Opciones', '', 'x'); showOptions(); });
$('mQuit').addEventListener('click', () => {
  try { window.close(); } catch (_) {}
  $('menuMain').style.display = 'none'; $('bye').style.display = 'flex';
});
$('byeBack').addEventListener('click', () => { $('bye').style.display = 'none'; $('menuMain').style.display = 'flex'; });

/* =====================================================================
   Audio (Web Audio API): 3 pistas procedurales + efectos
   ===================================================================== */
let AC = null, master = null, musicBus = null, sfxBus = null, trackBus = null, noiseBuf = null, barIdx = 0, nextBar = 0, curTrackName = null, wantTrack = 'cabin';
const mtof = m => 440 * Math.pow(2, (m - 69) / 12);
const PROG = [
  { root: 48, tri: [60, 64, 67] }, { root: 45, tri: [57, 60, 64] }, { root: 41, tri: [57, 60, 65] }, { root: 43, tri: [55, 59, 62] },
  { root: 48, tri: [60, 64, 67] }, { root: 40, tri: [55, 59, 64] }, { root: 41, tri: [57, 60, 65] }, { root: 43, tri: [55, 59, 62] }
];
const MEL = [
  [[0, 76, 1.5], [1.5, 74, .5], [2, 72, 1], [3, 67, 1]], [[0, 69, 1], [1, 72, 1], [2, 76, 2]],
  [[0, 77, 1.5], [1.5, 76, .5], [2, 72, 1], [3, 69, 1]], [[0, 71, 1], [1, 74, 1], [2, 67, 2]],
  [[0, 72, 1], [1, 76, 1], [2, 79, 1.5], [3.5, 76, .5]], [[0, 76, 1], [1, 71, 1], [2, 67, 1], [3, 71, 1]],
  [[0, 72, 1], [1, 77, 1], [2, 76, 1], [3, 72, 1]], [[0, 74, 1], [1, 71, 1], [2, 67, 2]]
];
const TRACKS = {
  dungeon: { bpm: 72, padV: .06, bassV: .12, arp: [0, 2, 1, 2], arpV: .035, arpT: 'sine', melV: .06, melT: 'triangle',
    prog: [{ root: 38, tri: [62, 65, 69] }, { root: 34, tri: [58, 62, 65] }, { root: 31, tri: [58, 62, 67] }, { root: 33, tri: [57, 61, 64] },
      { root: 38, tri: [62, 65, 69] }, { root: 34, tri: [58, 62, 65] }, { root: 31, tri: [58, 62, 67] }, { root: 33, tri: [57, 61, 64] }],
    mel: [[[0, 74, 2], [2, 72, 2]], [[0, 70, 1.5], [2, 69, 2]], [[0, 67, 3]], [[0, 69, 2], [2, 73, 2]], [[0, 77, 2], [2, 76, 1], [3, 74, 1]], [[0, 74, 1], [1, 70, 3]], [[0, 71, 2], [2, 67, 2]], [[0, 69, 1], [1, 73, 1], [2, 76, 2]]] },
  boss: { bpm: 126, padV: .06, padT: 'triangle', padAtt: .1, bassV: .15, bassT: 'sawtooth', arp: [0, 2, 1, 2, 0, 2, 1, 2], arpV: .05, arpT: 'sawtooth', melV: .06, melT: 'square', drums: true,
    prog: [{ root: 33, tri: [57, 60, 64] }, { root: 29, tri: [57, 60, 65] }, { root: 36, tri: [55, 60, 64] }, { root: 31, tri: [55, 59, 62] },
      { root: 33, tri: [57, 60, 64] }, { root: 29, tri: [57, 60, 65] }, { root: 40, tri: [56, 59, 64] }, { root: 40, tri: [56, 59, 64] }],
    mel: [[[0, 81, 1], [1, 79, .5], [1.5, 76, .5], [2, 81, 2]], [[0, 77, 1], [1, 81, .5], [1.5, 79, .5], [2, 77, 2]], [[0, 76, 1], [1, 79, .5], [1.5, 84, .5], [2, 83, 2]], [[0, 79, 1], [1, 76, .5], [1.5, 74, .5], [2, 71, 2]],
      [[0, 81, .5], [.5, 84, .5], [1, 88, 1], [2, 84, 1], [3, 81, 1]], [[0, 77, .5], [.5, 81, .5], [1, 84, 1], [2, 81, 1], [3, 77, 1]], [[0, 76, 1], [1, 80, 1], [2, 83, 1], [3, 88, 1]], [[0, 88, 2], [2, 84, .5], [2.5, 83, .5], [3, 80, 1]]] },
  village: { bpm: 76, padV: .055, bassV: .1, arp: [0, 2, 1, 2], arpV: .045, arpT: 'triangle', melV: .08, melT: 'sine',
    prog: [{ root: 43, tri: [59, 62, 67] }, { root: 38, tri: [57, 62, 66] }, { root: 40, tri: [59, 64, 67] }, { root: 36, tri: [60, 64, 67] },
      { root: 43, tri: [59, 62, 67] }, { root: 38, tri: [57, 62, 66] }, { root: 36, tri: [60, 64, 67] }, { root: 38, tri: [57, 62, 66] }],
    mel: [[[0, 79, 1], [1, 76, 1], [2, 74, 2]], [[0, 74, 1.5], [1.5, 71, .5], [2, 69, 2]], [[0, 71, 1], [1, 76, 1], [2, 74, 1], [3, 71, 1]], [[0, 76, 2], [2, 72, 1], [3, 67, 1]],
      [[0, 79, 1.5], [1.5, 76, .5], [2, 74, 1], [3, 71, 1]], [[0, 69, 1], [1, 74, 1], [2, 78, 2]], [[0, 76, 1], [1, 72, 1], [2, 67, 2]], [[0, 74, 2], [2, 71, 1], [3, 74, 1]]] },
  forest: { bpm: 84, prog: PROG, mel: MEL, arp: [0, 1, 2, 1, 2, 1, 0, 1], padV: .05, bassV: .13, arpV: .04, arpT: 'triangle', melV: .09, melT: 'sine' },
  cabin: { bpm: 66, padV: .06, bassV: .09, arp: [0, 1, 2, 1], arpV: .05, arpT: 'sine', melV: .07, melT: 'triangle',
    prog: [{ root: 48, tri: [60, 64, 67] }, { root: 43, tri: [59, 62, 67] }, { root: 45, tri: [57, 60, 64] }, { root: 41, tri: [57, 60, 65] },
      { root: 48, tri: [60, 64, 67] }, { root: 43, tri: [55, 59, 62] }, { root: 41, tri: [57, 60, 65] }, { root: 43, tri: [55, 59, 62] }],
    mel: [[[0, 76, 2], [2, 72, 2]], [[0, 74, 2], [2, 71, 2]], [[0, 72, 3], [3, 69, 1]], [[0, 69, 2], [2, 72, 2]],
      [[0, 76, 1], [1, 79, 1], [2, 76, 2]], [[0, 74, 2], [2, 67, 2]], [[0, 72, 2], [2, 77, 1], [3, 76, 1]], [[0, 74, 4]]] },
  swamp: { bpm: 46, swamp: true, padV: .055, padAtt: 1.4, bassV: .1, arp: null, melV: .05, melT: 'sine',
    prog: [{ root: 38, tri: [62, 65, 69] }, { root: 34, tri: [58, 62, 65] }, { root: 36, tri: [60, 64, 67] }, { root: 33, tri: [57, 62, 64] },
      { root: 38, tri: [62, 65, 69] }, { root: 31, tri: [58, 62, 67] }, { root: 36, tri: [60, 64, 67] }, { root: 33, tri: [57, 61, 64] }],
    mel: [[[1.5, 74, 2]], [[0, 72, 1.5], [2.5, 69, 1.5]], [[1, 76, 2.5]], [[0, 69, 2], [2.5, 74, 1]], [[1.5, 77, 2]], [[0, 74, 1.5], [2.5, 70, 1.5]], [[1, 72, 3]], [[0, 73, 2], [2.5, 69, 1.5]]] },
  ruins: { bpm: 56, ruins: true, padV: .04, padT: 'sawtooth', padAtt: 1.2, bassV: .12, melV: .05, melT: 'sine', arp: null,
    prog: [{ root: 33, tri: [57, 60, 64] }, { root: 34, tri: [58, 62, 65] }, { root: 29, tri: [53, 57, 60] }, { root: 28, tri: [52, 56, 59] },
      { root: 33, tri: [57, 60, 64] }, { root: 34, tri: [58, 62, 65] }, { root: 26, tri: [50, 53, 57] }, { root: 28, tri: [52, 56, 59] }],
    mel: [[[1, 76, 2.5]], [[0, 74, 1.5], [2, 70, 2]], [[1.5, 72, 2]], [[0, 71, 1], [1, 68, 2.5]], [[1, 81, 2]], [[0, 77, 2], [2.5, 74, 1.5]], [[1, 69, 2.5]], [[0, 68, 1], [1, 71, 1], [2, 76, 2]]] },
  cave: { bpm: 54, padV: .06, bassV: .12, arp: null, pulse: true, drip: true, melV: .06, melT: 'sine',
    prog: [{ root: 33, tri: [57, 60, 64] }, { root: 29, tri: [57, 60, 65] }, { root: 38, tri: [57, 62, 65] }, { root: 40, tri: [56, 59, 62] },
      { root: 33, tri: [57, 60, 64] }, { root: 29, tri: [57, 60, 65] }, { root: 38, tri: [57, 62, 65] }, { root: 40, tri: [56, 59, 62] }],
    mel: [[[1, 76, 3]], [[0, 72, 2], [2, 71, 1.5]], [[1.5, 69, 2.5]], [[0, 68, 1], [1, 71, 1], [2, 76, 2]],
      [[0, 77, 2.5]], [[1, 74, 1], [2, 72, 2]], [[0, 69, 1.5], [2.5, 65, 1.5]], [[0, 68, 2], [2, 71, 1], [3, 68, 1]]] }
};
function note(f, t, d, type, v, att, rel, bus) {
  const o = AC.createOscillator(), g = AC.createGain();
  o.type = type; o.frequency.value = f;
  g.gain.setValueAtTime(0.0001, t); g.gain.linearRampToValueAtTime(v, t + att);
  g.gain.setValueAtTime(v, t + Math.max(att, d)); g.gain.exponentialRampToValueAtTime(0.0001, t + d + rel);
  o.connect(g); g.connect(bus); o.start(t); o.stop(t + d + rel + .05);
}
function scheduleBar(T, i, t0, bus) {
  const BT = 60 / T.bpm, BAR = BT * 4, c = T.prog[i];
  c.tri.forEach(m => note(mtof(m), t0, BAR * .95, T.padT || 'sine', T.padV, T.padAtt || .7, 1.3, bus));
  note(mtof(c.root), t0, BT * 1.8, T.bassT || 'triangle', T.bassV, .03, .4, bus);
  if (!T.pulse) note(mtof(c.root), t0 + BT * 2, BT * 1.6, T.bassT || 'triangle', T.bassV * .8, .03, .4, bus);
  if (T.arp) { const step = BAR / T.arp.length; T.arp.forEach((k, j) => note(mtof(c.tri[k] + 12), t0 + j * step, step * .85, T.arpT, T.arpV, .01, .3, bus)); }
  T.mel[i].forEach(m => note(mtof(m[1]), t0 + m[0] * BT, m[2] * BT * .92, T.melT, T.melV, .05, .4, bus));
  if (T.drip) { const dm = [81, 84, 88, 93]; for (let k = 0; k < 2; k++) if (Math.random() < .7) note(mtof(dm[(Math.random() * 4) | 0]), t0 + Math.random() * BAR, .06, 'sine', .035, .004, .7, bus); }
  if (T.pulse) { [0, .45, 2, 2.45].forEach((b, k) => note(mtof(36), t0 + BT * b, .12, 'sine', k % 2 ? .1 : .16, .01, .25, bus)); }
  if (T.swamp) swampAmb(t0, BAR, bus);
  if (T.ruins) ruinsAmb(t0, BAR, bus);
  if (T.drums) { // percusión épica del jefe
    const kick = tt => { const o = AC.createOscillator(), g = AC.createGain(); o.type = 'sine'; o.frequency.setValueAtTime(130, tt); o.frequency.exponentialRampToValueAtTime(40, tt + .14); g.gain.setValueAtTime(.34, tt); g.gain.exponentialRampToValueAtTime(.0001, tt + .18); o.connect(g); g.connect(bus); o.start(tt); o.stop(tt + .2); };
    const snare = tt => { const s = AC.createBufferSource(), fl = AC.createBiquadFilter(), g = AC.createGain(); s.buffer = noiseBuf; fl.type = 'highpass'; fl.frequency.value = 1500; g.gain.setValueAtTime(.16, tt); g.gain.exponentialRampToValueAtTime(.0001, tt + .12); s.connect(fl); fl.connect(g); g.connect(bus); s.start(tt, Math.random() * .5); s.stop(tt + .14); };
    [0, 1.5, 2].forEach(b => kick(t0 + BT * b)); [1, 3].forEach(b => snare(t0 + BT * b));
  }
}
function ruinsAmb(t0, BAR, bus) { // latido sordo, coros fantasmales y goteras
  const thump = (t, v) => { const o = AC.createOscillator(), g = AC.createGain(); o.type = 'sine'; o.frequency.setValueAtTime(70, t); o.frequency.exponentialRampToValueAtTime(38, t + .25); g.gain.setValueAtTime(.0001, t); g.gain.linearRampToValueAtTime(v, t + .02); g.gain.exponentialRampToValueAtTime(.0001, t + .3); o.connect(g); g.connect(bus); o.start(t); o.stop(t + .32); };
  for (let k = 0; k < 4; k++) { const t = t0 + k * BAR / 4; thump(t, .16); thump(t + .22, .1); }
  if (Math.random() < .6) { const t = t0 + Math.random() * BAR * .5, f = 392 * (Math.random() < .5 ? 1 : 1.189); note(f, t, BAR * .6, 'sine', .02, 1.2, 1.5, bus); note(f * 1.414, t + .2, BAR * .5, 'sine', .014, 1.2, 1.5, bus); }
  for (let k = 0; k < 2; k++) if (Math.random() < .7) note(1200 + Math.random() * 900, t0 + Math.random() * BAR, .25, 'sine', .03, .002, .5, bus);
}
function swampAmb(t0, BAR, bus) { // sapos, grillos e insectos sintetizados
  const croak = (t, f) => {
    for (let k = 0; k < 2; k++) {
      const o = AC.createOscillator(), fl = AC.createBiquadFilter(), g = AC.createGain(), s = t + k * .12;
      o.type = 'sawtooth'; o.frequency.setValueAtTime(f, s); o.frequency.exponentialRampToValueAtTime(f * .62, s + .1);
      fl.type = 'lowpass'; fl.frequency.value = 520;
      g.gain.setValueAtTime(.0001, s); g.gain.linearRampToValueAtTime(.05, s + .015); g.gain.exponentialRampToValueAtTime(.0001, s + .11);
      o.connect(fl); fl.connect(g); g.connect(bus); o.start(s); o.stop(s + .13);
    }
  };
  const nF = 2 + ((Math.random() * 3) | 0);
  for (let k = 0; k < nF; k++) croak(t0 + Math.random() * BAR * .9, 120 + Math.random() * 70);
  for (let k = 0; k < 2; k++) if (Math.random() < .85) { const s0 = t0 + Math.random() * BAR * .8, f = 4300 + Math.random() * 700, n = 6 + ((Math.random() * 6) | 0); for (let j = 0; j < n; j++) note(f, s0 + j * .075, .03, 'sine', .011, .004, .02, bus); }
  for (let k = 0; k < 2; k++) if (Math.random() < .7) {
    const s0 = t0 + Math.random() * BAR * .85, sr = AC.createBufferSource(), fl = AC.createBiquadFilter(), g = AC.createGain();
    sr.buffer = noiseBuf; fl.type = 'bandpass'; fl.frequency.value = 3200 + Math.random() * 2000; fl.Q.value = 8;
    g.gain.setValueAtTime(.0001, s0); g.gain.linearRampToValueAtTime(.02, s0 + .15); g.gain.exponentialRampToValueAtTime(.0001, s0 + .6);
    sr.connect(fl); fl.connect(g); g.connect(bus); sr.start(s0, Math.random() * .5); sr.stop(s0 + .65);
  }
}
function setTrack(name) {
  wantTrack = name;
  if (!AC || name === curTrackName) return;
  const t = AC.currentTime;
  if (trackBus) {
    const old = trackBus; old.gain.cancelScheduledValues(t); old.gain.setValueAtTime(old.gain.value, t); old.gain.linearRampToValueAtTime(0, t + 1.2);
    setTimeout(() => { try { old.disconnect(); } catch (_) {} }, 3500);
  }
  trackBus = AC.createGain(); trackBus.gain.setValueAtTime(0, t); trackBus.gain.linearRampToValueAtTime(1, t + 2); trackBus.connect(musicBus);
  curTrackName = name; barIdx = 0; nextBar = t + .25;
}
function startMusic() {
  const t = AC.currentTime;
  musicBus.gain.setValueAtTime(0, t); musicBus.gain.linearRampToValueAtTime(musicOn ? .2 : 0, t + 4); // entrada suave
  setTrack(wantTrack);
  const tick = () => {
    const T = TRACKS[curTrackName], bar = 240 / T.bpm;
    while (nextBar < AC.currentTime + .9) { scheduleBar(T, barIdx % T.prog.length, nextBar, trackBus); nextBar += bar; barIdx++; }
  };
  tick(); setInterval(tick, 250);
}
function initAudio() {
  if (AC) { if (AC.state === 'suspended') AC.resume(); return; }
  const C = window.AudioContext || window.webkitAudioContext; if (!C) return;
  try { AC = new C(); } catch (_) { return; }
  master = AC.createGain(); master.gain.value = 1; master.connect(AC.destination);
  musicBus = AC.createGain(); musicBus.gain.value = 0; musicBus.connect(master);
  sfxBus = AC.createGain(); sfxBus.gain.value = .6; sfxBus.connect(master);
  const dly = AC.createDelay(1), fb = AC.createGain(), wet = AC.createGain();
  dly.delayTime.value = .34; fb.gain.value = .3; wet.gain.value = .28;
  musicBus.connect(dly); dly.connect(fb); fb.connect(dly); dly.connect(wet); wet.connect(master);
  noiseBuf = AC.createBuffer(1, AC.sampleRate, AC.sampleRate);
  const nd = noiseBuf.getChannelData(0); for (let i = 0; i < nd.length; i++) nd[i] = Math.random() * 2 - 1;
  startMusic();
}
document.addEventListener('pointerdown', initAudio, true);
document.addEventListener('keydown', initAudio, true);

function tone(f0, f1, d, type, v, delay) {
  const t = AC.currentTime + (delay || 0), o = AC.createOscillator(), g = AC.createGain();
  o.type = type; o.frequency.setValueAtTime(f0, t);
  if (f1 !== f0) o.frequency.exponentialRampToValueAtTime(Math.max(20, f1), t + d);
  g.gain.setValueAtTime(v, t); g.gain.exponentialRampToValueAtTime(0.0001, t + d);
  o.connect(g); g.connect(sfxBus); o.start(t); o.stop(t + d + .02);
}
function noise(d, f0, f1, v, type, delay) {
  const t = AC.currentTime + (delay || 0), s = AC.createBufferSource(), fl = AC.createBiquadFilter(), g = AC.createGain();
  s.buffer = noiseBuf; fl.type = type || 'bandpass'; fl.Q.value = 1.2;
  fl.frequency.setValueAtTime(f0, t); fl.frequency.exponentialRampToValueAtTime(Math.max(20, f1), t + d);
  g.gain.setValueAtTime(v, t); g.gain.exponentialRampToValueAtTime(0.0001, t + d);
  s.connect(fl); fl.connect(g); g.connect(sfxBus); s.start(t, Math.random() * .5); s.stop(t + d + .02);
}
const SFX = {
  swing: k => noise(.14, 500, 2200, .25 * k),
  hit: k => { noise(.08, 1500, 300, .45 * k, 'lowpass'); tone(160, 70, .1, 'square', .2 * k); },
  crit: k => { noise(.1, 2000, 300, .5 * k, 'lowpass'); tone(160, 70, .1, 'square', .2 * k); tone(1400, 2200, .14, 'triangle', .2 * k); tone(1800, 2600, .12, 'triangle', .14 * k, .06); },
  backstab: k => { noise(.22, 2500, 200, .55 * k); tone(110, 40, .3, 'sawtooth', .3 * k); tone(900, 1800, .16, 'triangle', .22 * k); },
  hurt: k => { tone(260, 90, .25, 'sawtooth', .3 * k); noise(.12, 800, 200, .4 * k, 'lowpass'); },
  dash: k => noise(.18, 600, 3000, .28 * k),
  dashOff: k => { noise(.22, 800, 5000, .3 * k); tone(500, 1800, .2, 'sawtooth', .12 * k); tone(1200, 2400, .1, 'triangle', .12 * k, .05); },
  alert: k => { tone(500, 900, .12, 'square', .14 * k); tone(700, 1100, .12, 'square', .14 * k, .1); },
  charge: k => tone(120, 70, .25, 'sawtooth', .13 * k),
  screech: k => { tone(2200, 3200, .12, 'square', .07 * k); tone(3000, 2000, .1, 'square', .06 * k, .08); },
  golemRise: k => { tone(90, 150, 1.1, 'sawtooth', .1 * k); noise(1.1, 200, 400, .12 * k, 'lowpass'); },
  slam: k => { tone(70, 25, .6, 'sine', .6 * k); noise(.4, 800, 60, .5 * k, 'lowpass'); },
  boarDie: k => { tone(320, 60, .4, 'square', .2 * k); noise(.2, 600, 100, .3 * k, 'lowpass'); },
  tree: k => { tone(190, 110, .09, 'triangle', .3 * k); noise(.16, 3000, 1000, .18 * k, 'highpass'); },
  appleDrop: k => tone(500, 200, .12, 'sine', .25 * k, .15),
  pickup: k => { tone(660, 880, .08, 'triangle', .25 * k); tone(990, 1320, .1, 'triangle', .22 * k, .07); },
  heal: k => { [523, 659, 784].forEach((f, i) => tone(f, f, .16, 'sine', .22 * k, i * .08)); },
  levelup: k => { [523, 659, 784, 1047].forEach((f, i) => tone(f, f, .22, 'triangle', .24 * k, i * .1)); },
  xp: k => tone(1200, 1500, .05, 'sine', .1 * k),
  unlock: k => { tone(700, 1400, .15, 'triangle', .22 * k); tone(1400, 2100, .2, 'sine', .15 * k, .1); },
  shock: k => { tone(120, 35, .45, 'sine', .5 * k); noise(.35, 1200, 80, .35 * k, 'lowpass'); noise(.2, 3000, 300, .22 * k, 'highpass', .05); },
  ignite: k => { noise(.4, 300, 2500, .3 * k); tone(300, 600, .3, 'sawtooth', .1 * k); noise(.15, 3000, 1500, .18 * k, 'highpass', .2); },
  burn: k => noise(.06, 2000, 1000, .12 * k),
  chest: k => { tone(200, 260, .2, 'sawtooth', .1 * k); noise(.1, 800, 2000, .14 * k); tone(660, 990, .15, 'triangle', .14 * k, .15); },
  bed: k => { [392, 494, 587].forEach((f, i) => tone(f, f, .5, 'sine', .16 * k, i * .25)); tone(220, 200, .9, 'sine', .1 * k); },
  cave: k => { noise(.6, 300, 80, .3 * k, 'lowpass'); tone(90, 50, .7, 'sine', .35 * k); },
  stairs: k => { for (let i = 0; i < 4; i++) tone(300, 250, .05, 'square', .1 * k, i * .1); noise(.45, 400, 1500, .15 * k, 'bandpass', .1); },
  door: k => { tone(150, 100, .15, 'square', .15 * k); noise(.2, 500, 200, .2 * k); },
  ui: k => tone(800, 900, .04, 'square', .1 * k),
  coin: k => { tone(1200, 1600, .08, 'square', .12 * k); tone(1600, 2000, .12, 'square', .12 * k, .07); },
  drink: k => { [320, 400, 480].forEach((f, i) => tone(f, f * 1.3, .12, 'sine', .22 * k, i * .13)); tone(700, 1100, .25, 'triangle', .15 * k, .4); },
  equip: k => { noise(.06, 3000, 1500, .2 * k, 'highpass'); tone(500, 300, .08, 'square', .12 * k); },
  talk: k => tone(260 + Math.random() * 80, 220, .03, 'square', .05 * k),
  web: k => { noise(.12, 2500, 900, .2 * k, 'highpass'); tone(900, 500, .1, 'sine', .1 * k); },
  bite: k => { tone(240, 120, .08, 'sawtooth', .2 * k); noise(.06, 3000, 800, .2 * k); },
  poison: k => noise(.1, 800, 400, .12 * k, 'lowpass'),
  rat: k => tone(1400, 900, .06, 'square', .09 * k),
  vcast: k => { tone(180, 420, .2, 'sawtooth', .13 * k); noise(.2, 2000, 600, .1 * k); },
  bwave: k => { tone(90, 40, .45, 'sine', .3 * k); noise(.4, 800, 100, .2 * k, 'lowpass'); },
  dagger: k => { tone(1800, 900, .08, 'triangle', .12 * k); noise(.08, 4000, 2000, .1 * k, 'highpass'); },
  break: k => { noise(.28, 3200, 500, .22 * k, 'highpass'); tone(320, 70, .32, 'square', .16 * k); tone(180, 50, .25, 'sawtooth', .1 * k, .05); },
  toad: k => { tone(95, 55, .5, 'sawtooth', .28 * k); tone(140, 75, .35, 'square', .1 * k, .12); noise(.4, 500, 120, .2 * k, 'lowpass'); },
  frog: k => { tone(300, 180, .08, 'square', .1 * k); tone(260, 160, .08, 'square', .08 * k, .09); },
  splat: k => { noise(.15, 1200, 300, .22 * k, 'lowpass'); tone(200, 90, .12, 'sine', .18 * k); },
  hiss: k => noise(.28, 5200, 3000, .14 * k, 'highpass'),
  stab: k => { tone(900, 500, .06, 'square', .14 * k); noise(.06, 3000, 1500, .2 * k, 'highpass'); },
  block: k => { tone(900, 700, .06, 'square', .14 * k); noise(.08, 4000, 2000, .2 * k, 'highpass'); },
  mark: k => { tone(1400, 900, .12, 'triangle', .16 * k); tone(2000, 2400, .08, 'sine', .1 * k, .06); },
  deny: k => tone(180, 140, .1, 'square', .15 * k),
  whistle: k => { tone(1500, 2100, .18, 'sine', .22 * k); tone(1800, 2400, .22, 'sine', .2 * k, .18); },
  teleport: k => { tone(300, 1400, .35, 'sine', .2 * k); tone(1400, 300, .3, 'triangle', .14 * k, .25); noise(.3, 800, 4000, .1 * k, 'highpass'); },
  rune: k => { tone(520, 880, .3, 'sine', .22 * k); tone(780, 1320, .3, 'triangle', .16 * k, .1); tone(1040, 1760, .4, 'sine', .12 * k, .2); },
  book: k => { noise(.1, 2500, 800, .22 * k, 'highpass'); tone(300, 220, .08, 'square', .1 * k); },
  spectre: k => { tone(240, 120, .5, 'sine', .18 * k); tone(260, 130, .5, 'sine', .12 * k, .06); noise(.4, 600, 200, .1 * k, 'lowpass'); },
  gameover: k => tone(330, 110, .8, 'sawtooth', .25 * k)
};
function sfx(name, k) {
  if (!AC || !sfxOn || AC.state !== 'running') return;
  const f = SFX[name]; if (f) f(k === undefined ? 1 : k);
}
function sfxAt(name, x, y) {
  const k = 1 - Math.hypot(x - P.x, y - P.y) / 300;
  if (k > .05) sfx(name, k);
}
document.addEventListener('click', e => {
  const t = e.target;
  if (t && t.closest && t.closest('#overlay button, #inv button, #chest button, #shop button, #menu button, #skTree .skn')) sfx('ui');
});

/* =====================================================================
   Bucle principal
   ===================================================================== */
/* =====================================================================
   v1.1 · Alquimista, runas, monturas, mascotas y el Hechicero Oscuro
   ===================================================================== */
const ALCH_STOCK = ['antidote', 'fireproof', 'strength', 'luck'];
function merchantStock() { return SHOP_STOCK.concat(P.lvl >= 10 ? ['whistleBoar', 'whistleSlime'] : []); }
function houseMap() { return curHouse === 0 ? MAPS.smith : curHouse === 1 ? MAPS.alch : MAPS.house; }
function houseImg() { return curHouse === 0 ? (smithFreed ? smithBG : houseBG) : curHouse === 1 ? (alchStage >= 2 ? alchBG : houseBG) : houseBG; }
function syncAlchHouse() { if (MAPS.alch) for (const t of MAPS.alch.trees) if (t.alchDeco) t.r = alchStage >= 2 ? (t.sw > 15 ? 8 : 7) : .5; }
function buildAlch() {
  const m = newMap(240, 240, [62, 178, 98, 172]); MAPS.alch = m; useMap(m);
  addObs(86, 118, { spr: SPR.straw, ox: 14, oy: 14, r: 9, struct: true, sw: 26 });
  addObs(126, 128, { draw: t => { if (alchStage >= 2) drawCauldron(t); }, r: .5, alchDeco: true, hideShadow: () => alchStage < 2, struct: true, sw: 20 });
  addObs(158, 116, { draw: t => { if (alchStage >= 2) drawAlchNPC(t.x, t.y, false, false); }, r: .5, alchDeco: true, hideShadow: () => alchStage < 2, struct: true, sw: 12 });
  m.inter.push({ id: 'alch', x: 158, y: 132, r: 28, cond: () => alchStage >= 2, fn: () => talkAlch() });
  m.inter.push({ id: 'houseDoor', x: 120, y: 172, r: 20, fn: () => exitHouse() });
}
function drawAlchNPC(x, y, flip, bang) {
  x = Math.round(x); y = Math.round(y);
  const br = Math.floor(gt * 1.5) & 1, st = alchWalking && (Math.floor(gt * 8) & 1) ? 1 : 0, m = flip ? -1 : 1;
  rect(x - 6, y - 16 + br, 12, 14, '#2f7a6a'); rect(x - 6, y - 16 + br, 2, 14, '#215a4e'); rect(x - 6, y - 3, 12, 2, '#d9a63a');
  rect(x - 8, y - 14 + br, 2, 6, '#2f7a6a'); rect(x + 6, y - 14 + br, 2, 6, '#2f7a6a'); rect(x - 8, y - 9 + br, 2, 2, '#ffd2a8'); rect(x + 6, y - 9 + br, 2, 2, '#ffd2a8');
  rect(x + 7 * m - 1, y - 13 + br, 3, 4, '#4fcf4f'); rect(x + 7 * m, y - 15 + br, 1, 2, '#cfe8ff');
  rect(x - 4, y - 24 + br, 8, 8, '#ffd2a8'); rect(x - 4, y - 19 + br, 8, 4, '#e8e8f0'); rect(x - 3, y - 22 + br, 1, 2, '#2a1a14'); rect(x + 2, y - 22 + br, 1, 2, '#2a1a14');
  rect(x - 7, y - 26 + br, 14, 3, '#5b2d8a'); rect(x - 4, y - 31 + br, 8, 5, '#5b2d8a'); rect(x - 2, y - 35 + br, 4, 4, '#5b2d8a'); rect(x - 4, y - 26 + br, 8, 1, '#d9a63a');
  rect(x - 4, y - 2, 3, 2 - st, '#3a2415'); rect(x + 1, y - 2, 3, 1 + st, '#3a2415');
  if (bang) drawText('!', x, y - 44 - (Math.floor(gt * 5) & 1), 2, '#ff3b30');
}
function drawCauldron(t) {
  const x = Math.round(t.x), y = Math.round(t.y), f = Math.floor(gt * 6);
  rect(x - 9, y - 2, 18, 3, '#2a1a10'); rect(x - 10, y - 12, 20, 10, '#2f333c'); rect(x - 10, y - 12, 20, 2, '#565c68'); rect(x - 8, y - 14, 16, 3, '#3f8a2a'); rect(x - 4 + (f & 1) * 4, y - 15, 2, 2, '#9bff6a');
  rect(x - 8, y + 1, 3, 2, '#ff7a1a'); rect(x + 5, y + 1, 3, 2, '#ffd23f');
}
function startAlchemist() { alchStage = 1; alchWalking = false; ALCH.x = 858; ALCH.y = 792; toast('Alguien ha llegado junto a tu cabaña'); if (curZone === 'forest') spark(ALCH.x, ALCH.y - 14, 14, '#b88cff', 70, 0, TAU); }
function talkAlchForest() { openDialog('Alquimista', ['¿Eres aventurero? Deberías ver mi catálogo de pociones.'], () => { alchStage = 2; alchWalking = true; syncAlchHouse(); }); }
function talkAlch() { openShop('alch'); }
function updateAlchemist(dt) {
  if (ALCH.col) ALCH.col.r = (alchStage === 1 && !alchWalking) ? 7 : .5;
  if (!alchWalking) return;
  if (curZone !== 'forest') { alchWalking = false; return; }
  const dx = OAK.x - ALCH.x, dy = OAK.y + 20 - ALCH.y, d = Math.hypot(dx, dy);
  if (d < 30) { alchWalking = false; dust(ALCH.x, ALCH.y, 6, '#cfcfe0'); return; }
  ALCH.x += dx / d * 52 * dt; ALCH.y += dy / d * 52 * dt; ALCH.face = dx >= 0 ? 1 : -1;
}
/* ---- Pociones ---- */
const POT_COL = { antidote: '#7ed957', fireproof: '#ff7a1a', strength: '#e8501a', luck: '#7dff7a' };
function usePotion(id) {
  const def = ITEMS[id];
  if (P.dead || countItem(id) <= 0) return 'none';
  if (potCd[id] > 0 || potBuff[id] > 0) return 'cd';
  removeItem(id); potCd[id] = 0; potBuff[id] = def.bd;
  if (id === 'antidote') { P.poisonT = 0; P.poisonN = 0; }
  if (id === 'fireproof') { P.burnT = 0; P.burnN = 0; }
  P.drinkT = .8; P.drinkCol = POT_COL[id]; sfx('drink');
  spark(P.x, P.y - 8, 14, POT_COL[id], 60, -Math.PI / 2, 2.5);
  if (id === 'strength') addText(P.x, P.y - 22, '+3', '#ff9a3d', 2); else if (id === 'luck') addText(P.x, P.y - 22, '+20', '#7dff7a', 2);
  refreshQuick(); return 'ok';
}
function updatePotions(dt) { for (const k of POT_IDS) { if (potBuff[k] > 0) { potBuff[k] -= dt; if (potBuff[k] <= 0) { potBuff[k] = 0; potCd[k] = 10; } } else potCd[k] = Math.max(0, potCd[k] - dt); } }
function cdMsg(id) { return ITEMS[id].pot && potBuff[id] > 0 ? 'Ya está activa (' + Math.ceil(potBuff[id]) + ' s)' : 'Espera ' + Math.ceil(ITEMS[id].pot ? potCd[id] : healCd) + ' s'; }
/* ---- Sangrado del jugador ---- */
function applyBleedP(dmg, dur) {
  if (P.dead) return; dur = dur || 3;
  if (P.bleedT > 0) { P.bleedDmg = Math.max(P.bleedDmg || 0, dmg); P.bleedT = Math.max(P.bleedT, dur); P.bleedN = Math.max(P.bleedN, dur); }
  else { P.bleedDmg = dmg; P.bleedT = dur; P.bleedN = dur; P.bleedTick = 0; }
  toast('¡Sangrado!');
}
function updateBleedP(dt) {
  if (!(P.bleedT > 0)) return; if (P.dead) { P.bleedT = 0; return; }
  P.bleedT -= dt; P.bleedTick -= dt;
  if (P.bleedTick <= 0 && P.bleedN > 0) { P.bleedTick += 1; P.bleedN--; const d = Math.max(1, Math.round(P.bleedDmg)); P.hp = Math.max(0, P.hp - d); addText(P.x, P.y - 22, '-' + d, '#d0202e', 1); redFlash = Math.max(redFlash, .1); sfx('hurt'); checkPlayerDeath(); }
}
/* ---- Runas de teletransporte ---- */
function drawRune(t, k) {
  const R = RUNES[k], x = Math.round(t.x), y = Math.round(t.y), on = R.on, p = on ? .5 + .5 * Math.sin(gt * 3) : 0;
  if (on) { ctx.globalAlpha = .12 + .1 * p; circ(ctx, x, y - 16, 22, '#4fd8ff'); ctx.globalAlpha = 1; }
  rect(x - 10, y - 3, 20, 4, '#2b2f38'); rect(x - 7, y - 30, 14, 28, '#3d4350'); rect(x - 5, y - 34, 10, 5, '#3d4350'); rect(x - 3, y - 37, 6, 4, '#3d4350');
  rect(x - 7, y - 30, 3, 28, '#4b5262'); rect(x + 4, y - 30, 3, 28, '#2f343f');
  const c = on ? '#4fd8ff' : '#59606e';
  rect(x - 1, y - 28, 2, 18, c); rect(x - 4, y - 22, 8, 2, c); rect(x - 3, y - 14, 6, 2, c); rect(x - 1, y - 32, 2, 2, c);
  if (on) { rect(x - 1, y - 20, 2, 2, '#ffffff'); if (Math.random() < .12) parts.push({ x: x + rand(-8, 8), y: y - rand(4, 30), vx: 0, vy: -16, life: .6, max: .6, c: '#bff3ff', s: 1, g: 0 }); }
}
function hitRunes() {
  for (const k in RUNES) {
    const R = RUNES[k]; if (R.zone !== curZone || R.on || P.hitSet.has(R)) continue;
    const dx = R.x - P.x, dy = R.y - 4 - P.y, d = Math.hypot(dx, dy); if (d > 36) continue;
    if (d < 20 || Math.abs(angDiff(P.atkDir, Math.atan2(dy, dx))) <= 1.2) { P.hitSet.add(R); activateRune(k); }
  }
}
function activateRune(k) { const R = RUNES[k]; R.on = true; sfx('rune'); spark(R.x, R.y - 18, 22, '#4fd8ff', 110, 0, TAU); shake = Math.max(shake, 3); toast('¡Runa activada!'); }
function openRuneMenu(k) {
  if (paused) return;
  const others = Object.keys(RUNES).filter(o => o !== k && RUNES[o].on);
  ovOrigin = 'rune'; openOverlay('Runa de Teletransporte', others.length ? 'Elige un destino' : 'No hay más runas activas', 'x');
  $('runeList').innerHTML = others.map(o => '<button class="ovb" data-r="' + o + '">' + RUNES[o].name + '</button>').join('');
  showView('rune');
}
$('runeList').addEventListener('click', e => {
  const b = e.target && e.target.closest ? e.target.closest('button') : null; if (!b) return;
  const R = RUNES[b.getAttribute('data-r')]; if (!R || !R.on) return;
  resumeFromOverlay(); sfx('teleport'); fadeTo(() => enterZone(R.zone, R.x, R.y + 28, { spawn: R.zone === 'swamp' }));
});
$('runeClose').addEventListener('click', () => resumeFromOverlay());
function drawExtraMap(g, k) {
  drawMapV12(g, k);
  for (const key in RUNES) { const R = RUNES[key]; if (R.zone !== curZone) continue; const x = Math.round(R.x * k), y = Math.round(R.y * k); g.fillStyle = R.on ? '#4fd8ff' : '#6a7180'; g.fillRect(x - 2, y - 4, 4, 7); g.fillStyle = R.on ? '#d8f8ff' : '#9aa3b5'; g.fillRect(x - 1, y - 3, 2, 2); }
  if (curZone === 'ruins') { const x = Math.round(632 * k), y = Math.round(209 * k); g.fillStyle = wizDead ? '#4a4958' : '#8a4fc7'; g.fillRect(x - 5, y - 5, 5, 10); g.fillStyle = '#d9a63a'; g.fillRect(x - 4, y - 1, 2, 2); }
  if (curZone === 'library') { const x = Math.round(180 * k), y = Math.round(384 * k); g.fillStyle = wizDead ? '#bff3ff' : '#8a4fc7'; g.fillRect(x - 5, y - 4, 10, 5); }
}
/* ---- Monturas ---- */
function nearEdge() {
  const sx = P.x - cam.x, sy = P.y - cam.y, dl = [sx, V - sx, sy, V - sy], i = dl.indexOf(Math.min(...dl)), dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]];
  return { dx: dirs[i][0], dy: dirs[i][1], x: i === 0 ? cam.x - 14 : i === 1 ? cam.x + V + 14 : clamp(P.x + rand(-30, 30), cam.x + 10, cam.x + V - 10), y: i === 2 ? cam.y - 14 : i === 3 ? cam.y + V + 14 : clamp(P.y + rand(-30, 30), cam.y + 10, cam.y + V - 10) };
}
const mountDraw = o => drawMountSprite(o.kind, o.x, o.y, o.face, o.anim, true);
function useWhistle(kind) {
  if (P.dead) return 'none';
  if (MOUNT_NO.includes(curZone)) return 'norestrict';
  if (P.mount) return 'mounted';
  const e = nearEdge();
  mountEnt = { kind, x: e.x, y: e.y, state: 'come', face: e.dx < 0 ? 1 : -1, anim: 0, sw: 24, draw: mountDraw };
  sfx('whistle'); toast('¡Silbato!'); return 'whistle';
}
function updateMount(dt) {
  const M = mountEnt; if (!M) return;
  if (P.mount) { mountEnt = null; return; }
  const sp = M.kind === 'boar' ? 170 : 140;
  if (M.state === 'leave') { M.x += M.vx * dt; M.y += M.vy * dt; M.anim += dt; if (M.x < cam.x - 50 || M.x > cam.x + V + 50 || M.y < cam.y - 50 || M.y > cam.y + V + 50) mountEnt = null; return; }
  const dx = P.x - M.x, dy = P.y - M.y, d = Math.hypot(dx, dy);
  if (d < 12) { mountUp(); return; }
  M.x += dx / d * sp * dt; M.y += dy / d * sp * dt; M.face = dx >= 0 ? 1 : -1; M.anim += dt;
}
function mountUp() { if (!mountEnt || P.mount) return; P.mount = mountEnt.kind; mountEnt = null; P.atkT = -1; sfx('equip'); toast('¡Montado! A o D para bajar'); }
function dismount() {
  const k = P.mount; if (!k) return; P.mount = null; heldA = false; atkBuf = 0; dashBuf = 0;
  const e = nearEdge(), sp = k === 'boar' ? 170 : 140;
  mountEnt = { kind: k, x: P.x, y: P.y + 2, state: 'leave', vx: e.dx * sp, vy: e.dy * sp, face: e.dx < 0 ? -1 : 1, anim: 0, sw: 24, draw: mountDraw }; sfx('equip');
}
function drawMountSprite(kind, x, y, m, t, mv) {
  const ox = Math.round(x), oy = Math.round(y), f = mv ? (Math.floor(t * 12) & 1) : 0;
  const r = (a, b, w, h, c) => rect(ox + (m < 0 ? -(a + w) : a), oy + b, w, h, c);
  if (kind === 'boar') {
    const FU = '#7a4a2b', FD = '#5c3520', FL = '#9a6238', SN = '#d39b8a', TK = '#fff3d6', SD = '#b3243a', GD = '#d9b97a';
    r(-11, -11, 20, 9, FU); r(-10, -12, 18, 2, FL); r(-10, -3, 18, 1, FD); r(9, -10, 8, 7, FU); r(16, -7, 3, 4, SN); r(15, -5, 2, 2, TK); r(13, -9, 1, 1, '#2a1a14'); r(10, -13, 2, 3, FD);
    r(-6, -13, 12, 2, FD); r(-13, -10, 2, 3, FD);
    r(-5, -14, 10, 3, SD); r(-5, -14, 10, 1, GD); r(-1, -11, 2, 6, SD);
    r(-9, -2, 3, 2 + f, FD); r(-4, -2, 3, 2 + (1 - f), FD); r(2, -2, 3, 2 + f, FD); r(7, -2, 3, 2 + (1 - f), FD);
  } else {
    const sq = Math.round(Math.sin(t * 6) * (mv ? 1.6 : .8)), h = 13 + sq;
    r(-12, -h + 2, 24, h - 3, '#58d24a'); r(-10, -h, 20, 3, '#58d24a'); r(-13, -6, 26, 5, '#3fae3a'); r(-12, -2, 24, 2, '#2f8a2a');
    r(-8, -h + 2, 5, 2, '#c9ffb0'); r(3, -h + 5, 2, 3, '#0a2a0a'); r(8, -h + 5, 2, 3, '#0a2a0a'); r(4, -h + 10, 5, 1, '#2f8a2a');
  }
}
/* ---- Mascotas ---- */
function drawPetSprite(type, x, y, m, t, mv) {
  const ox = Math.round(x), oy = Math.round(y), f = mv ? (Math.floor(t * 12) & 1) : 0;
  const S = type === 'wolf' ? 1.5 : 1;
  const r = S === 1 ? (a, b, w, h, c) => rect(ox + (m < 0 ? -(a + w) : a), oy + b, w, h, c) : (a, b, w, h, c) => rect(ox + Math.round(m < 0 ? -(a + w) * S : a * S), oy + Math.round(b * S), Math.max(1, Math.round(w * S)), Math.max(1, Math.round(h * S)), c);
  switch (type) {
    case 'dog': r(-4, -5, 7, 3, '#b57a3e'); r(-3, -3, 5, 1, '#d9a56a'); r(3, -7, 4, 4, '#b57a3e'); r(3, -8, 2, 2, '#7a4a21'); r(6, -5, 2, 2, '#d9a56a'); r(7, -5, 1, 1, '#2a1a14'); r(5, -6, 1, 1, '#2a1a14'); r(-5, -6 - f, 2, 1, '#b57a3e'); r(-3, -2, 1, 2 - f + 0, '#7a4a21'); r(-1, -2, 1, 1 + f, '#7a4a21'); r(1, -2, 1, 2 - f, '#7a4a21'); r(2, -2, 1, 1 + f, '#7a4a21'); break;
    case 'cat': r(-4, -5, 6, 3, '#e0903a'); r(-3, -5, 1, 3, '#a8601a'); r(2, -7, 4, 3, '#e0903a'); r(2, -9, 1, 2, '#e0903a'); r(5, -9, 1, 2, '#e0903a'); r(5, -6, 1, 1, '#2a1a14'); r(-6, -8 + f, 2, 5, '#e0903a'); r(-3, -2, 1, 2 - f, '#a8601a'); r(0, -2, 1, 1 + f, '#a8601a'); r(1, -2, 1, 2 - f, '#a8601a'); break;
    case 'crow': if (drawPixorSheet(spriteSheets.crow, {x:ox,y:oy,face:m<0?Math.PI:0,anim:t,moving:mv}, 20, 22)) break; r(-3, -5, 6, 3, '#1f1f2a'); r(3, -6, 3, 3, '#1f1f2a'); r(6, -5, 2, 1, '#e0b040'); r(4, -5, 1, 1, '#ffffff'); r(-6, -4, 3, 1, '#2a2a38'); if (f) r(-3, -9, 5, 3, '#2a2a38'); else r(-3, -3, 5, 3, '#2a2a38'); break;
    case 'golem': r(-3, -8, 7, 7, '#26212a'); r(-4, -7, 1, 4, '#3d363f'); r(4, -7, 1, 4, '#3d363f'); r(-2, -9, 5, 2, '#3d363f'); r(1, -6, 2, 1, '#ff7a1a'); r(-1, -4, 1, 2, '#c2410f'); r(-3, -1, 2, 1 + f, '#16121a'); r(1, -1, 2, 2 - f, '#16121a'); break;
    case 'slimeg': { const s = Math.round(Math.sin(t * 6) * (mv ? 1 : .6)); r(-4, -4 - s, 8, 4 + s, '#4fcf4f'); r(-3, -6 - s, 6, 2, '#4fcf4f'); r(-2, -5 - s, 1, 1, '#c9ffb0'); r(-2, -3, 1, 1, '#0a2a0a'); r(1, -3, 1, 1, '#0a2a0a'); r(-4, -1, 8, 1, '#2f8a2a'); break; }
    case 'slimek': { const s = Math.round(Math.sin(t * 6) * (mv ? 1 : .6)); r(-4, -4 - s, 8, 4 + s, '#3a2a55'); r(-3, -6 - s, 6, 2, '#3a2a55'); r(-2, -5 - s, 1, 1, '#9a8ac0'); r(-2, -3, 1, 1, '#ff4a6a'); r(1, -3, 1, 1, '#ff4a6a'); r(-4, -1, 8, 1, '#241838'); break; }
    case 'wolf': { const D = '#2f3440', B = '#4a5160', H = '#5e6676', L = '#6a7282';
      r(-7, -7, 3, 2, D); r(-9, -9 - f, 3, 3, B); r(-10, -10 - f, 2, 2, '#aab3c2');
      r(-6, -7, 11, 4, B); r(-5, -8, 9, 1, H); r(-5, -4, 9, 1, L); r(-6, -4, 11, 1, D); r(4, -6, 2, 3, L); r(3, -8, 3, 3, H);
      r(-5, -3, 2, 3 - f, D); r(-2, -3, 2, 2 + f, D); r(2, -3, 2, 3 - f, D); r(4, -3, 2, 2 + f, D); r(-5, -1 + (1 - f), 2, 1, L); r(4, -1 + f, 2, 1, L);
      r(5, -9, 5, 5, B); r(5, -9, 5, 1, H); r(9, -7, 3, 2, D); r(11, -7, 1, 1, '#0e1016'); r(9, -5, 3, 1, L);
      r(5, -12, 2, 3, D); r(8, -12, 2, 3, '#242832'); r(6, -11, 1, 2, '#8a5a6a'); r(7, -9, 2, 1, D); r(8, -8, 1, 1, '#ffb02a');
      break; }
  }
}
function makePet(type) { return { type, x: P.x - 10, y: P.y + 6, face: 1, anim: 0, cd: 1, atk: 0, moving: false, fly: !!PETS[type].fly, sw: type === 'wolf' ? 12 : 8, draw: o => drawPetSprite(o.type, o.x, o.y - (o.fly ? 9 + Math.sin(o.anim * 5) * 1.5 : 0), o.face, o.anim, o.moving) }; }
function syncPet() { pet = petType && PETS[petType] ? makePet(petType) : null; }
function updatePet(dt) {
  if (!pet) return;
  if (P.mount) { pet.x = P.x - 10; pet.y = P.y + 6; pet.moving = false; return; }
  if (P.dead) { pet.moving = false; return; }
  pet.cd -= dt;
  let tgt = null, bd = 90;
  for (const b of boars) { if (b.dying || b.immune || b.type === 'illus' || b.type === 'meteor' || b.clone || b.type === 'crab' || b.type === 'crystal') continue; if (Math.hypot(b.x - P.x, b.y - P.y) > 140) continue; const d = Math.hypot(b.x - pet.x, b.y - pet.y); if (d < bd) { bd = d; tgt = b; } }
  let gx, gy, sp, stop;
  if (tgt) { gx = tgt.x; gy = tgt.y; sp = 110; stop = tgt.r + 7; }
  else { gx = P.x - Math.cos(P.ang) * 12 + 5; gy = P.y - Math.sin(P.ang) * 8 + 5; stop = 6; sp = Math.min(160, 60 + Math.hypot(gx - pet.x, gy - pet.y) * 1.6); }
  const dx = gx - pet.x, dy = gy - pet.y, d = Math.hypot(dx, dy);
  pet.moving = d > stop;
  if (pet.moving) { const mx = dx / d * sp * dt, my = dy / d * sp * dt; if (pet.fly) { pet.x += mx; pet.y += my; } else moveEnt(pet, mx, my, 3); pet.face = dx >= 0 ? 1 : -1; pet.anim += dt; } else pet.anim += dt * .3;
  if (tgt && bd < tgt.r + 11 && pet.cd <= 0) { pet.cd = 1; petHit(tgt); }
  if (Math.hypot(P.x - pet.x, P.y - pet.y) > 260) { pet.x = P.x - 10; pet.y = P.y + 6; }
}
function petHit(b) {
  hurtBoar(b, 3, Math.atan2(b.y - pet.y, b.x - pet.x), 50, '#ffe9a8');
  if (b.dying) return;
  b.alertT = Math.max(b.alertT, 6); // el enemigo se enfoca en el jugador, no en la mascota
  if (b.type === 'boar' && b.state === 'wander' && !boarAsleep(b)) enterWindup(b);
}
function petCanvas(type) {
  const c = document.createElement('canvas'); c.width = 40; c.height = 40; const g = c.getContext('2d'); g.imageSmoothingEnabled = false;
  const saved = ctx; ctx = g;
  try { if (type === 'wolf') { g.scale(1.2, 1.2); drawPetSprite(type, 15.5, 28, 1, 0, false); } else { g.scale(3.2, 3.2); drawPetSprite(type, 6, 11, 1, 0, false); } } catch (e) { /* sin imagen */ } finally { ctx = saved; g.setTransform(1, 0, 0, 1, 0, 0); }
  return c;
}
function renderPetShop() {
  let h = '';
  for (const id in PETS) {
    const d = PETS[id]; if (d.secret && !wolfUnlocked && petType !== id) continue;
    let btn;
    if (petType === id) btn = '<button class="ovb shpet" data-pet="' + id + '" data-act="return">Devolver' + (d.price ? ' · ' + Math.floor(d.price / 2) + ' GC' : '') + '</button>';
    else if (petType) btn = '<button class="ovb shpet" disabled>Ya tienes</button>';
    else if (d.secret) btn = '<button class="ovb shpet" data-pet="' + id + '" data-act="adopt">Adoptar</button>';
    else btn = '<button class="ovb shpet" data-pet="' + id + '" data-act="buy"' + (gold < d.price ? ' disabled' : '') + '>' + d.price + ' GC</button>';
    h += '<div class="shrow"><span class="di" data-pv="' + id + '"></span><div class="shinfo"><strong>' + d.name + (petType === id ? ' (contigo)' : '') + '</strong><small>' + d.desc + '</small></div>' + btn + '</div>';
  }
  h += '<div class="shrow"><input id="petCode" placeholder="Código secreto" maxlength="24" autocomplete="off" autocapitalize="off" spellcheck="false"><button class="ovb" data-code="1">Aceptar</button></div>';
  $('shBuy').innerHTML = h;
  $('shBuy').querySelectorAll('[data-pv]').forEach(s => s.appendChild(petCanvas(s.getAttribute('data-pv'))));
}
function petAction(id, act) {
  const d = PETS[id]; if (!d) return;
  if (act === 'return') { const rf = Math.floor(d.price / 2); gold += rf; petType = null; pet = null; shMsg = 'Mascota devuelta' + (rf ? ' (+' + rf + ' GC)' : ''); sfx('coin'); }
  else if (petType) { shMsg = 'Ya tienes una mascota'; sfx('deny'); }
  else if (act === 'adopt') { petType = id; syncPet(); shMsg = '¡' + d.name + ' te acompaña!'; sfx('levelup'); }
  else if (gold < d.price) { shMsg = 'No tienes oro suficiente'; sfx('deny'); }
  else { gold -= d.price; petType = id; syncPet(); shMsg = '¡' + d.name + ' te acompaña!'; sfx('coin'); }
  renderShop();
}
function petCode() {
  const v = ($('petCode').value || '').trim().toLowerCase();
  if (v === 'werewolf') { wolfUnlocked = true; shMsg = 'Código aceptado: Lobo desbloqueado'; sfx('unlock'); } else { shMsg = 'Código incorrecto'; sfx('deny'); }
  renderShop();
}
function loadV11(d) {
  alchStage = clamp(Math.floor(num(d.alch, 0)), 0, 2); alchWalking = false; syncAlchHouse();
  for (const k in RUNES) RUNES[k].on = !!(d.runes && d.runes[k]);
  thornBurned = !!d.thorn; fisherFreed = !!d.fisher; krakenDead = !!d.kraken; thornFire = null; syncThorns();
  wolfUnlocked = !!d.wolf; petType = PETS[d.pet] ? d.pet : null; libOpen = !!d.libOpen; wizDead = !!d.wizDead; syncLibDoor();
  P.mount = (d.mount === 'boar' || d.mount === 'slime') ? d.mount : null;
}
/* ---- Biblioteca Oscura ---- */
function buildLibrary() {
  const m = newMap(360, 400, [24, 336, 62, 384], libTiles); MAPS.library = m; useMap(m);
  const shelf = (x, y) => addObs(x, y, { spr: SPR.shelf, ox: 12, oy: 38, r: 11, struct: true, sw: 22 });
  for (let x = 0; x < 360; x += 22) { shelf(x + 11, 52); if (Math.abs(x + 11 - 180) > 30) shelf(x + 11, 398); else LIBGAP.push(addObs(x + 11, 398, { draw: t => { if (!wizDead) ctx.drawImage(SPR.shelf, Math.round(t.x) - 12, Math.round(t.y) - 38); }, r: wizDead ? .5 : 11, struct: true, sw: 22 })); }
  for (let y = 74; y < 392; y += 22) { shelf(10, y); shelf(350, y); }
  addObs(180, 398, { draw: drawLibExit, r: 1, struct: true, sw: 30 });
  for (const x of [156, 204]) addObs(x, 394, { r: 9, struct: true, noDraw: true });
  for (const c of [[100, 190], [260, 190], [100, 290], [260, 290]]) addObs(c[0], c[1], { draw: drawLibTable, r: 10, struct: true, sw: 30 });
  for (const c of [[50, 96], [310, 96], [50, 360], [310, 360]]) addObs(c[0], c[1], { draw: drawCandelabra, r: 3, struct: true, sw: 8 });
  m.floor.push({ x: 0, y: 0, draw: drawLibFloor });
  m.inter.push({ id: 'libExit', x: 180, y: 374, r: 28, cond: () => wizDead, fn: () => exitLibrary() });
  return m;
}
function drawLibFloor() {
  const cy = Math.round(cam.y), hs = (x, y) => (((x * 73856093) ^ (y * 19349663)) >>> 0) % 7;
  for (let y = Math.max(64, Math.floor(cy / 8) * 8); y < Math.min(384, cy + V + 8); y += 8) for (let x = 160; x < 200; x += 8) { const h = hs(x, y); rect(x, y, 8, 8, h === 0 ? '#3c1019' : '#4a1620'); if (x === 160) rect(x, y, 2, 8, '#b08a3a'); if (x === 192) rect(x + 6, y, 2, 8, '#b08a3a'); }
  const p = wizDead ? 0 : .5 + .5 * Math.sin(gt * 2);
  ringPts(180, 172, 44, wizDead ? '#4a3a6a' : '#7a3fb0', .5 + .3 * p, 2); ringPts(180, 172, 32, wizDead ? '#3a2a5a' : '#b06aff', .4 + .3 * p, 1);
  for (let i = 0; i < 6; i++) { const a = i / 6 * TAU + (wizDead ? 0 : gt * .3); rect(180 + Math.cos(a) * 38 - 1, 170 + Math.sin(a) * 38, 3, 3, wizDead ? '#4a3a6a' : '#e0c0ff'); }
}
function drawLibDoor(t) {
  const x = Math.round(t.x), y = Math.round(t.y);
  rect(x - 14, y - 34, 28, 38, '#2a1a14'); rect(x - 12, y - 32, 24, 36, '#4a2f1c'); rect(x - 10, y - 36, 20, 3, '#4a2f1c');
  if (libOpen) { rect(x - 9, y - 30, 18, 34, '#0b0610'); rect(x - 9, y - 30, 18, 2, '#5a3a22'); if (!wizDead) { ctx.globalAlpha = .3; circ(ctx, x, y - 14, 12, '#7a3fb0'); ctx.globalAlpha = 1; } }
  else { rect(x - 9, y - 30, 18, 34, '#5c3b22'); rect(x - 1, y - 30, 2, 34, '#3a2415'); rect(x - 9, y - 22, 18, 2, '#3a3f49'); rect(x - 9, y - 10, 18, 2, '#3a3f49'); ctx.globalAlpha = .4 + .3 * Math.sin(gt * 3); circ(ctx, x, y - 16, 7, '#7a3fb0'); ctx.globalAlpha = 1; rect(x - 2, y - 19, 4, 6, '#d9a63a'); rect(x - 1, y - 16, 2, 2, '#2a1a14'); }
}
function drawLibExit(t) {
  if (!wizDead) return;
  const x = Math.round(t.x), y = Math.round(t.y);
  rect(x - 16, y - 38, 32, 40, '#2a1a14'); rect(x - 13, y - 35, 26, 37, '#5c3b22'); rect(x - 1, y - 35, 2, 37, '#3a2415'); rect(x - 13, y - 24, 26, 2, '#3a3f49'); rect(x - 13, y - 10, 26, 2, '#3a3f49');
  if (!wizDead) { ctx.globalAlpha = .45 + .25 * Math.sin(gt * 3); circ(ctx, x, y - 18, 8, '#7a3fb0'); ctx.globalAlpha = 1; } else { ctx.globalAlpha = .25; circ(ctx, x, y - 18, 14, '#bff3ff'); ctx.globalAlpha = 1; }
}
function drawLibTable(t) {
  const x = Math.round(t.x), y = Math.round(t.y);
  rect(x - 14, y - 10, 28, 7, '#6e4521'); rect(x - 14, y - 10, 28, 2, '#8b5a2b'); rect(x - 12, y - 3, 3, 5, '#4a2f1c'); rect(x + 9, y - 3, 3, 5, '#4a2f1c');
  rect(x - 9, y - 14, 7, 4, '#8a1e32'); rect(x - 2, y - 13, 8, 3, '#2a4a8a'); rect(x + 8, y - 16, 2, 6, '#efe6c8'); rect(x + 8, y - 18, 2, 2, (Math.floor(gt * 6) & 1) ? '#ffd23f' : '#ff9a3d');
}
function drawLibAtmos() {
  ctx.fillStyle = 'rgba(24,8,34,.22)'; ctx.fillRect(0, 0, V, V);
  const px0 = P.x - Math.round(cam.x), py0 = P.y - 8 - Math.round(cam.y), g = ctx.createRadialGradient(px0, py0, 50, px0, py0, 160);
  g.addColorStop(0, 'rgba(6,2,12,0)'); g.addColorStop(1, 'rgba(6,2,12,.6)'); ctx.fillStyle = g; ctx.fillRect(0, 0, V, V);
}
function askLibrary() {
  if (paused) return;
  if (wizDead) { sfx('door'); fadeTo(() => enterZone('library', 180, 316)); return; }
  const have = countItem('fang');
  if (!libOpen && have < 6) { openDialog('Puerta sellada', ['Un sello oscuro cierra esta puerta. Parece exigir 6 Colmillos de Vampiro.', 'Tienes ' + have + '.']); return; }
  dunNext = enterLibrary; dunTitle = libOpen ? '¿Entrar a la biblioteca?' : '¿Ofrecer 6 Colmillos de Vampiro y abrir la puerta?'; dunMsg = 'No habrá salida hasta vencer al Hechicero Oscuro. ¿Guardar antes?';
  ovOrigin = 'ruins'; openOverlay(dunTitle, dunMsg, 'x'); showView('dun');
}
function enterLibrary() { if (!libOpen) { for (let k = 0; k < 6; k++) removeItem('fang'); libOpen = true; } sfx('door'); fadeTo(() => enterZone('library', 180, 316)); }
function exitLibrary() {
  if (!wizDead) { toast('La puerta está sellada'); sfx('deny'); return; }
  sfx('door'); fadeTo(() => enterZone('ruins', 596, 212, { spawn: true }));
}
function onWizardDead(b) {
  wizDead = true; syncLibDoor(); if (upg.spell < 1) { upg.spell = 1; toast('Obtuviste el Hechizo de Habilidad (pestaña Mejoras)'); sfx('levelup'); }
  for (const e of boars) if (e !== b && !e.dying) { e.noXp = true; e.suicide = true; e.hp = 0; e.dying = true; e.dyingT = .55; dust(e.x, e.y, 6, '#b8a8ff'); }
  projs = []; wizWarn = []; shake = Math.max(shake, 10); setTrack('ruins');
}
function updateLibFx(dt) { for (const w of wizWarn) w.t -= dt; wizWarn = wizWarn.filter(w => w.t > 0); }
const shuffleArr = a => a.sort(() => Math.random() - .5);
function wizPhase(b) { const f = b.hp / b.max; return f > 2 / 3 ? 1 : f > 1 / 3 ? 2 : 3; }
const WIZ_SEQ = { 1: ['books', 'shield'], 2: ['rain', 'clones', 'drain', 'clones'], 3: ['books', 'clones', 'shield', 'clones', 'status', 'clones', 'drain', 'clones'] };
function wizBook(b, spread) {
  const ox = b.x, oy = b.y - 18, a = Math.atan2(P.y - 6 - oy, P.x - ox) + (spread || 0), sp = b.ph === 3 ? 235 : 190;
  projs.push({ kind: 'book', x: ox, y: oy, vx: Math.cos(a) * sp, vy: Math.sin(a) * sp, life: 2.8, dmg: (b.ph === 3 ? 60 : 30) * (b.clone ? .5 : 1), sx: ox, sy: oy });
  sfxAt('book', b.x, b.y);
}
function vanishClone(b) { dust(b.x, b.y - 10, 10, '#b8a8ff'); spark(b.x, b.y - 14, 10, '#d9a0ff', 80, 0, TAU); b.noXp = true; b.suicide = true; b.hp = 0; b.dying = true; b.dyingT = .3; b.immune = false; sfxAt('spectre', b.x, b.y); }
function wizClones(b) {
  for (let i = 0; i < 2; i++) {
    let x = b.x + (i ? 40 : -40), y = b.y + 12;
    for (let t = 0; t < 30; t++) { const a = Math.random() * TAU, d = 40 + Math.random() * 40, cx = clamp(b.x + Math.cos(a) * d, MINX + 20, MAXX - 20), cy = clamp(b.y + Math.sin(a) * d, MINY + 30, MAXY - 20); if (!treeNear(cx, cy, 16)) { x = cx; y = cy; break; } }
    const c = newBoar(x, y, 'wizard'); c.clone = true; c.orig = b; c.init = true; c.state = 'idle'; c.timer = .6 + i * .6; c.ph = b.ph; c.hp = b.hp; c.max = b.max; c.mhp = b.hp; c.step = b.step + i + 1; c.tp = 99; c.minions = []; c.queue = []; c.pend = []; c.beamT = 0; c.shots = 0; c.rays = 0; c.vt = 0; c.face = b.face; c.shield = false;
    boars.push(c); dust(x, y - 8, 8, '#b8a8ff'); spark(x, y - 14, 10, '#d9a0ff', 80, 0, TAU);
  }
  sfxAt('teleport', b.x, b.y);
}
function wizTeleport(b) {
  for (let i = 0; i < 30; i++) {
    const x = rand(MINX + 30, MAXX - 30), y = rand(MINY + 40, MAXY - 40), d = Math.hypot(x - P.x, y - P.y);
    if (d < 100 || d > 240 || treeNear(x, y, 18)) continue;
    spark(b.x, b.y - 14, 14, '#b06aff', 90, 0, TAU); b.x = x; b.y = y; spark(x, y - 14, 14, '#e0c0ff', 90, 0, TAU); sfxAt('teleport', x, y); break;
  }
  b.tp = b.ph === 3 ? 3 : 5;
  for (const c of boars) { if (!c.clone || c.orig !== b || c.dying) continue;
    for (let i = 0; i < 30; i++) { const x = rand(MINX + 30, MAXX - 30), y = rand(MINY + 40, MAXY - 40), d = Math.hypot(x - P.x, y - P.y); if (d < 90 || d > 240 || treeNear(x, y, 18) || Math.hypot(x - b.x, y - b.y) < 40) continue; spark(c.x, c.y - 14, 10, '#b06aff', 80, 0, TAU); c.x = x; c.y = y; spark(x, y - 14, 10, '#e0c0ff', 80, 0, TAU); break; } }
}
function wizSummon(b) {
  const dk = b.ph === 3, tp = dk ? 'darkspectre' : 'spectre'; b.minions = [];
  for (let i = 0; i < 2; i++) {
    const a = (i ? 1 : -1) * 1.1 + Math.PI / 2, sx = clamp(b.x + Math.cos(a) * 34, MINX + 10, MAXX - 10), sy = clamp(b.y + Math.sin(a) * 34, MINY + 10, MAXY - 10);
    const s = newBoar(sx, sy, tp); boars.push(s); b.minions.push(s); dust(sx, sy, 8, dk ? '#7a4aa0' : '#cfe3ff');
  }
  sfxAt('spectre', b.x, b.y);
}
function wizMarks(n) { const out = []; for (let i = 0; i < n; i++) { const a = Math.random() * TAU, d = i === 0 ? 0 : 28 + Math.random() * 60; out.push({ x: clamp(P.x + Math.cos(d ? a : 0) * d, MINX + 10, MAXX - 10), y: clamp(P.y + Math.sin(d ? a : 0) * d, MINY + 10, MAXY - 10) }); } return out; }
function wizAim(b) { b.ray = { a: Math.atan2(P.y - 6 - (b.y - 16), P.x - b.x) }; }
function rayHit(b) { const ox = b.x, oy = b.y - 16, a = b.ray.a, c = Math.cos(a), s = Math.sin(a), px = P.x - ox, py = (P.y - 6) - oy, t = clamp(px * c + py * s, 0, 320); return Math.hypot(px - c * t, py - s * t) < 7; }
function fireStatus(ang, col, sp) {
  const sx = P.x + Math.cos(ang) * 190, sy = P.y + Math.sin(ang) * 190, a = Math.atan2(P.y - 6 - sy, P.x - sx);
  projs.push({ kind: 'status', x: sx, y: sy, vx: Math.cos(a) * 165 * sp, vy: Math.sin(a) * 165 * sp, life: 2.6, eff: col, sx, sy });
}
function updateWizard(b, dt) {
  if (!b.init) { b.init = true; b.state = 'idle'; b.timer = 2; b.ph = 1; b.step = 0; b.tp = 3; b.minions = []; b.shield = false; b.face = Math.PI / 2; b.queue = []; b.pend = []; b.beamT = 0; b.shots = 0; b.rays = 0; b.vt = 0; }
  if (b.clone) { const o = b.orig; if (!o || o.dying || o.hp <= 0) { vanishClone(b); return; } if (b.hp < b.mhp - .01) { vanishClone(b); return; } b.hp = o.hp; b.mhp = b.hp; b.ph = o.ph; }
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx);
  b.tp -= dt; b.beamT = Math.max(0, b.beamT - dt);
  const np = b.clone ? b.ph : wizPhase(b);
  if (np > b.ph && !b.shield) {
    b.ph = np; b.state = 'recover'; b.timer = 1.4; b.marks = null; b.ray = null; b.queue = []; b.pend = []; b.step = 0;
    spark(b.x, b.y - 16, 24, '#d9a0ff', 140, 0, TAU); shake = Math.max(shake, 5); sfxAt('bwave', b.x, b.y); toast('El Hechicero se enfurece · Fase ' + b.ph);
  }
  const P3 = b.ph === 3, sp = P3 ? 1.35 : 1, dm = P3 ? 2 : 1;
  if (b.shield && b.minions.every(m => m.dying || m.hp <= 0)) { b.shield = false; spark(b.x, b.y - 14, 18, '#8fd8ff', 120, 0, TAU); sfxAt('break', b.x, b.y); if (b.state === 'shielded') { b.state = 'recover'; b.timer = 1.2 / sp; } }
  b.immune = b.shield;
  if (!b.clone && !P.dead && b.state !== 'stagger' && d < 46 && b.tp <= 0) wizTeleport(b);
  switch (b.state) {
    case 'idle': {
      turnFace(b, toP, 3 * sp, dt); b.timer -= dt;
      if (b.timer <= 0 && !P.dead) {
        const seq = WIZ_SEQ[b.ph]; let a = seq[b.step % seq.length]; b.step++;
        if (b.clone) for (let g = 0; g < 8 && (a === 'shield' || a === 'clones'); g++) { a = seq[b.step % seq.length]; b.step++; }
        if (a === 'books') { b.state = 'books'; b.shots = P3 ? 6 : 3; b.vt = .15; }
        else if (a === 'shield') { b.state = 'shieldCast'; b.timer = .5 / sp; }
        else if (a === 'clones') { if (boars.some(c => c.clone && c.orig === b && !c.dying)) { b.state = 'recover'; b.timer = .3; } else { b.state = 'cloneCast'; b.timer = .7; sfxAt('vcast', b.x, b.y); } }
        else if (a === 'rain') { b.state = 'rainWind'; b.timer = 1; b.marks = wizMarks(3); sfxAt('vcast', b.x, b.y); }
        else if (a === 'drain') { b.state = 'drainWind'; b.rays = 3; b.timer = .3; wizAim(b); sfxAt('vcast', b.x, b.y); }
        else if (a === 'status') { b.state = 'status'; b.queue = shuffleArr(['poison', 'burn', 'bleed']); b.pend = []; b.vt = .2; }
      }
      break;
    }
    case 'books':
      turnFace(b, toP, 5 * sp, dt); b.vt -= dt;
      if (b.vt <= 0) { wizBook(b, P3 ? (b.shots % 2 ? .14 : -.14) : 0); b.shots--; b.vt = P3 ? .2 : .26; if (b.shots <= 0) { b.state = 'recover'; b.timer = 1 / sp; } }
      break;
    case 'cloneCast':
      b.timer -= dt; turnFace(b, toP, 4, dt);
      if (b.timer <= 0) { wizClones(b); b.state = 'recover'; b.timer = 1 / sp; }
      break;
    case 'shieldCast':
      b.timer -= dt; turnFace(b, toP, 4, dt);
      if (b.timer <= 0) { b.shield = true; b.immune = true; wizSummon(b); b.state = 'shielded'; b.vt = 1.2; }
      break;
    case 'shielded':
      turnFace(b, toP, 3 * sp, dt); b.vt -= dt;
      if (b.vt <= 0) { wizBook(b, 0); b.vt = 1.9 / sp; }
      break;
    case 'rainWind':
      b.timer -= dt; turnFace(b, toP, 3, dt);
      if (b.timer <= 0) { for (const mk of b.marks) { boom(mk.x, mk.y, 26, '#ff7a1a'); if (!P.dead && P.inv <= 0 && Math.hypot(P.x - mk.x, P.y - 4 - mk.y) < 26 + P.r) hurtPlayer(50 * (b.clone ? .5 : 1), mk.x, mk.y, 220); } b.marks = null; b.state = 'recover'; b.timer = 1.1 / sp; }
      break;
    case 'drainWind':
      b.timer -= dt;
      if (b.timer <= 0) {
        b.beamT = .12; sfxAt('bwave', b.x, b.y);
        if (!P.dead && P.inv <= 0 && rayHit(b)) { const h = 40 * dm * (b.clone ? .5 : 1); hurtPlayer(h, b.x, b.y - 16, 160, { ignoreDef: true }); if (!b.clone) { b.hp = Math.min(b.max, b.hp + h); addText(b.x, b.y - 40, '+' + h, '#7bff9a', 1, { life: .9 }); } }
        b.rays--; b.state = 'drainGap'; b.timer = .2;
      }
      break;
    case 'drainGap':
      b.timer -= dt;
      if (b.timer <= 0) { if (b.rays > 0) { b.state = 'drainWind'; b.timer = .3; wizAim(b); } else { b.ray = null; b.state = 'recover'; b.timer = 1 / sp; } }
      break;
    case 'status':
      b.vt -= dt;
      if (b.vt <= 0 && b.queue.length) { const col = b.queue.shift(), ang = Math.random() * TAU; b.pend.push({ t: .5, ang, col }); wizWarn.push({ ang, col, t: .5 }); b.vt = .6 / sp; sfxAt('vcast', b.x, b.y); }
      for (const q of b.pend) { q.t -= dt; if (q.t <= 0) { fireStatus(q.ang, q.col, sp); q.done = true; } }
      b.pend = b.pend.filter(q => !q.done);
      if (!b.queue.length && !b.pend.length) { b.state = 'recover'; b.timer = 1.1 / sp; }
      break;
    case 'recover':
      b.timer -= dt; turnFace(b, toP, 2, dt);
      if (b.timer <= 0) { b.state = 'idle'; b.timer = .25 / sp; }
      break;
    case 'stagger':
      b.timer -= dt;
      if (b.timer <= 0) { b.state = 'idle'; b.timer = .4; b.marks = null; b.ray = null; b.queue = []; b.pend = []; }
      break;
  }
}
function updateSpectre(b, dt) {
  const dk = b.type === 'darkspectre'; b.anim += dt * 6; b.atkCd -= dt;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx);
  if (b.state === 'recover' || b.state === 'stagger') { b.timer -= dt; if (b.timer <= 0) b.state = 'chase'; return; }
  b.state = 'chase'; if (P.dead) return;
  turnFace(b, toP, 2.4, dt);
  const sp = dk ? 54 : 46; moveEnt(b, Math.cos(b.face) * sp * dt, Math.sin(b.face) * sp * dt, b.r);
  if (d < b.r + P.r + 4 && P.inv <= 0 && b.atkCd <= 0) { hurtPlayer(dk ? 80 : 40, b.x, b.y, 200); b.atkCd = 1.2; b.state = 'recover'; b.timer = .6; }
}
function drawSpectre(b) {
  const dk = b.type === 'darkspectre', ox = Math.round(b.x), oy = Math.round(b.y - 6 + Math.sin(b.t * 3) * 2), W = dk ? '#3a2a5a' : '#cfe3ff', Wd = dk ? '#241a3a' : '#9fb8e0', EY = dk ? '#ff2a3a' : '#0e1a2a', k = Math.floor(b.t * 4);
  ctx.globalAlpha = dk ? .92 : .8;
  rect(ox - 5, oy - 15, 10, 4, W); rect(ox - 6, oy - 11, 12, 8, W); rect(ox - 6, oy - 11, 2, 8, Wd);
  for (let i = 0; i < 4; i++) rect(ox - 6 + i * 3, oy - 3, 3, 2 + (((i + k) & 1) ? 2 : 0), W);
  rect(ox - 3, oy - 12, 2, 3, EY); rect(ox + 1, oy - 12, 2, 3, EY); rect(ox - 1, oy - 8, 2, 2, EY);
  rect(ox - 8, oy - 9 + (k & 1), 2, 5, W); rect(ox + 6, oy - 9 + ((k + 1) & 1), 2, 5, W);
  ctx.globalAlpha = 1;
}
function drawWizard(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y), bob = Math.floor(gt * 1.6) & 1, ph = b.ph || 1;
  const cast = b.shield || ['books', 'rainWind', 'drainWind', 'drainGap', 'status', 'shieldCast', 'cloneCast'].includes(b.state);
  const RB = ph === 3 ? '#4a1a5e' : '#3a2a6e', RD = ph === 3 ? '#2a0e38' : '#221a46', TR = '#d9a63a', SK = '#cdb9a0';
  rect(ox - 9, oy - 26 + bob, 18, 26, RB); rect(ox - 9, oy - 26 + bob, 3, 26, RD); rect(ox + 6, oy - 26 + bob, 3, 26, RD); rect(ox - 9, oy - 3, 18, 2, TR); rect(ox - 1, oy - 24 + bob, 2, 22, TR);
  rect(ox - 11, oy - 24 + bob - (cast ? 6 : 0), 3, 10, RB); rect(ox + 8, oy - 24 + bob - (cast ? 6 : 0), 3, 10, RB); rect(ox - 11, oy - 15 + bob - (cast ? 6 : 0), 3, 2, SK); rect(ox + 8, oy - 15 + bob - (cast ? 6 : 0), 3, 2, SK);
  rect(ox - 5, oy - 34 + bob, 10, 9, RD); rect(ox - 3, oy - 31 + bob, 6, 5, SK); rect(ox - 3, oy - 27 + bob, 6, 4, '#e8e8f0');
  rect(ox - 2, oy - 30 + bob, 1, 1, ph === 3 ? '#ff4ad8' : '#b8f0ff'); rect(ox + 1, oy - 30 + bob, 1, 1, ph === 3 ? '#ff4ad8' : '#b8f0ff');
  rect(ox - 9, oy - 35 + bob, 18, 3, RD); rect(ox - 6, oy - 40 + bob, 12, 5, RB); rect(ox - 3, oy - 45 + bob, 6, 5, RB); rect(ox - 1, oy - 48 + bob, 3, 3, RB); rect(ox - 6, oy - 36 + bob, 12, 1, TR);
  const bx = ox + Math.cos(gt * 2) * 16, by = oy - 22 + Math.sin(gt * 2) * 5; rect(bx - 3, by - 2, 6, 5, '#7a3fb0'); rect(bx - 2, by - 1, 4, 3, '#efe6c8');
  if (cast) { ctx.globalAlpha = .4; circ(ctx, ox - 10, oy - 24 + bob - 6, 5, ph === 3 ? '#ff4ad8' : '#b06aff'); circ(ctx, ox + 10, oy - 24 + bob - 6, 5, ph === 3 ? '#ff4ad8' : '#b06aff'); ctx.globalAlpha = 1; }
  rect(ox - 4, oy - 2, 3, 2, '#14081f'); rect(ox + 1, oy - 2, 3, 2, '#14081f');
}
function drawWizFx() {
  for (const b of boars) {
    if (b.type !== 'wizard' || b.dying) continue;
    if (b.state === 'rainWind' && b.marks) for (const mk of b.marks) { const pr = 1 - b.timer; ringPts(mk.x, mk.y, 26, '#ff4d2a', .3 + .5 * pr, 2); ringPts(mk.x, mk.y, Math.max(3, 26 * pr), '#ffd23f', .5, 1); }
    if ((b.state === 'drainWind' || b.beamT > 0) && b.ray) {
      const c = Math.cos(b.ray.a), s = Math.sin(b.ray.a), ox = b.x, oy = b.y - 16;
      if (b.beamT > 0) { for (let i = 1; i <= 26; i++) { rect(Math.round(ox + c * i * 12) - 1, Math.round(oy + s * i * 12) - 1, 3, 3, i & 1 ? '#ffffff' : '#e84aff'); } }
      else { ctx.globalAlpha = .35 + .5 * (1 - b.timer / .3); for (let i = 1; i <= 26; i++) if (i % 2) rect(Math.round(ox + c * i * 12), Math.round(oy + s * i * 12), 2, 2, '#e84aff'); ctx.globalAlpha = 1; }
    }
    if (b.shield) { ctx.globalAlpha = .22 + .1 * Math.sin(gt * 4); circ(ctx, Math.round(b.x), Math.round(b.y) - 18, 24, '#8fd8ff'); ctx.globalAlpha = 1; ringPts(b.x, b.y - 16, 22, '#cfeeff', .7, 1); }
  }
}
function drawWizHud() {
  const wz = boars.find(b => b.type === 'wizard' && !b.clone && !b.dying);
  if (wz) {
    ctx.fillStyle = '#0e0a08'; ctx.fillRect(48, 6, 144, 9); ctx.fillStyle = '#2a1442'; ctx.fillRect(50, 8, 140, 5);
    ctx.fillStyle = wz.shield ? '#8fd8ff' : wz.ph === 3 ? '#ff4ad8' : wz.ph === 2 ? '#b06aff' : '#8a5ad0'; ctx.fillRect(50, 8, Math.round(140 * wz.hp / wz.max), 5);
    ctx.fillStyle = '#0e0a08'; ctx.fillRect(50 + 93, 8, 1, 5); ctx.fillRect(50 + 46, 8, 1, 5);
  }
  for (const w of wizWarn) {
    if (Math.floor(w.t * 14) & 1) continue;
    const x = clamp(V / 2 + Math.cos(w.ang) * (V / 2 - 8), 8, V - 8), y = clamp(V / 2 + Math.sin(w.ang) * (V / 2 - 8), 8, V - 8);
    ctx.fillStyle = '#0e0a08'; ctx.fillRect(Math.round(x) - 6, Math.round(y) - 6, 12, 12); ctx.fillStyle = w.col === 'poison' ? '#7ed957' : w.col === 'burn' ? '#ff7a1a' : '#e8463b'; ctx.fillRect(Math.round(x) - 5, Math.round(y) - 5, 10, 10);
    drawText('!', x, y, 1, '#ffffff');
  }
}

/* =====================================================================
   v1.1 (2) · La Playa, el Mar, Ruinas Submarinas, Kraken y Pesca
   ===================================================================== */
const SWIM = .65;
const seaX = y => 400 + Math.round(18 * Math.sin(y / 55));
const onPier = (x, y) => x >= 330 && x <= 540 && y >= 298 && y <= 336;
function inWater() {
  if (curZone === 'beach') return !onPier(P.x, P.y) && P.x > seaX(P.y) + 4;
  if (curZone === 'dungeon' && dun.sub) return dun.wl > .35;
  return false;
}
function directHit(n, col) {
  if (P.dead) return; n = Math.max(1, Math.round(n - defBonus())); P.hp = Math.max(0, P.hp - n);
  addText(P.x, P.y - 22, '-' + n, col || '#ff5a5a', 2); redFlash = Math.max(redFlash, .25); sfx('hurt'); shake = Math.max(shake, 3); checkPlayerDeath();
}
const fireOn = () => fireT > 0 && !inWater();
function drawFireSword(x, y, ang) {
  if (!fireOn() || P.atkT >= 0) return;
  const c = Math.cos(ang), s = Math.sin(ang), dir = Math.abs(s) > Math.abs(c) ? (s > 0 ? 'D' : 'U') : 'S', m = c >= 0 ? 1 : -1, f = Math.floor(gt * 12) & 1;
  const hx = Math.round(x) + (dir === 'D' ? 7 : dir === 'U' ? -1 : (m > 0 ? -8 : 7)), hy = Math.round(y) + (dir === 'U' ? -13 : dir === 'D' ? -8 : -9);
  ctx.globalAlpha = .35; circ(ctx, hx, hy - 3, 6, '#ff7a1a'); ctx.globalAlpha = 1;
  rect(hx, hy + 1, 1, 5, '#ff6a1a'); rect(hx - 1, hy - 3 - f, 3, 3, '#ff8a1f'); rect(hx, hy - 5 - f, 1, 3, '#ffd23f'); rect(hx - 2, hy - 1, 5, 1, '#ffe07a');
}
function drawSwimFx(x, y) {
  x = Math.round(x); y = Math.round(y);
  ctx.globalAlpha = .62; rect(x - 9, y - 9, 18, 10, curZone === 'beach' ? '#2a86c4' : '#1f6aa8'); ctx.globalAlpha = 1;
  const f = Math.floor(gt * 4) & 1; rect(x - 10 + f, y - 9, 20 - 2 * f, 1, '#bfe8ff'); rect(x - 7, y + 1, 14, 1, '#7fc4ee'); rect(x - 4 - f * 3, y + 3, 8, 1, 'rgba(255,255,255,.5)');
}
/* ---- Muro de espinas (bosque) ---- */
function drawThorn(t) {
  if (thornBurned) return;
  const x = Math.round(t.x), y = Math.round(t.y), p = thornFire ? thornFire.t / 1.6 : 0;
  rect(x - 8, y - 18, 16, 20, '#2f3a1c'); rect(x - 6, y - 20, 12, 4, '#3b4a22'); rect(x - 7, y - 14, 3, 14, '#1f2812');
  for (let i = 0; i < 6; i++) rect(x - 9 + (i * 5) % 17, y - 20 + (i * 7) % 18, 2, 2, '#c9b890');
  rect(x - 3, y - 22, 2, 4, '#c9b890'); rect(x + 4, y - 21, 2, 3, '#c9b890');
  if (thornFire) { ctx.globalAlpha = .5 + .5 * Math.sin(gt * 20); rect(x - 7, y - 24 - Math.round(p * 6), 14, 18, '#ff7a1a'); rect(x - 4, y - 20, 8, 12, '#ffd23f'); ctx.globalAlpha = 1; }
}
function hitThorns() {
  if (curZone !== 'forest' || thornBurned || thornFire) return;
  for (const t of THORNS) {
    if (P.hitSet.has(t)) continue;
    const dx = t.x - P.x, dy = t.y - 6 - P.y, d = Math.hypot(dx, dy); if (d > 34) continue;
    if (d < 18 || Math.abs(angDiff(P.atkDir, Math.atan2(dy, dx))) <= 1.2) {
      P.hitSet.add(t); spark(t.x, t.y - 12, 6, '#a0b070', 70, 0, TAU);
      if (fireOn()) { thornFire = { t: 0 }; sfx('ignite'); shake = Math.max(shake, 2); }
      else { sfx('hit'); if (gt > thornMsgT) { thornMsgT = gt + 2.5; openDialog('Muro de espinas', ['Las espinas resisten el acero. Necesitas algo más... caliente.']); } }
      break;
    }
  }
}
function updateThorns(dt) {
  if (!thornFire) return;
  thornFire.t += dt;
  if (curZone === 'forest' && Math.random() < .7) { const t = THORNS[(Math.random() * THORNS.length) | 0]; parts.push({ x: t.x + rand(-6, 6), y: t.y - rand(2, 20), vx: rand(-10, 10), vy: -rand(20, 50), life: .5, max: .5, c: Math.random() < .5 ? '#ff7a1a' : '#ffd23f', s: 2, g: 0 }); }
  if (thornFire.t >= 1.6) { thornFire = null; thornBurned = true; syncThorns(); sfx('boom'); toast('¡El muro de espinas se ha quemado! El paso a la playa está abierto'); }
}
function syncThorns() { for (const t of THORNS) t.r = thornBurned ? .5 : 8; }
function enterBeach() { sfx('stairs'); fadeTo(() => enterZone('beach', 40, 320, { spawn: true })); }
/* ---- La Playa ---- */
function drawPalm(t) {
  const x = Math.round(t.x), y = Math.round(t.y), sw = Math.round(Math.sin(gt * 1.2 + t.x) * 1);
  rect(x - 1, y - 26, 3, 26, '#8b5a2b'); rect(x, y - 24, 1, 22, '#a8703a');
  for (const a of [[-12, -2], [-8, -6], [8, -6], [12, -2], [0, -9]]) { rect(x + a[0] / 2 + sw - 2, y - 28 + a[1], Math.abs(a[0]) / 2 + 3, 3, '#2f8a3a'); rect(x + a[0] + sw - 2, y - 27 + a[1], 4, 2, '#4fb04f'); }
  rect(x - 2, y - 27, 5, 3, '#6a3f1c');
}
function drawFishStall(t) {  const x = Math.round(t.x), y = Math.round(t.y), open = fisherFreed;
  rect(x - 22, y - 22, 44, 22, '#6e4521'); rect(x - 22, y - 22, 44, 3, '#8b5a2b'); rect(x - 20, y - 4, 40, 6, '#4a2f1c');
  for (let i = 0; i < 8; i++) rect(x - 24 + i * 6, y - 36, 6, 14, i & 1 ? '#f2f0e4' : (open ? '#2a86c4' : '#7a8794'));
  rect(x - 24, y - 24, 48, 3, '#3a2415'); rect(x - 22, y - 36, 2, 36, '#4a2f1c'); rect(x + 20, y - 36, 2, 36, '#4a2f1c');
  if (open) {
    rect(x - 16, y - 12, 10, 4, '#7fa3c9'); rect(x - 15, y - 15, 8, 3, '#dfe9f5'); rect(x + 4, y - 12, 10, 5, '#a8703a'); rect(x + 6, y - 16, 2, 5, '#cfd6e6'); rect(x + 10, y - 16, 2, 5, '#cfd6e6');
    drawFisherman(x, y - 2, false);
  } else { rect(x - 10, y - 10, 20, 3, '#3a2415'); rect(x - 14, y - 16, 3, 3, '#5a4a3a'); }
}
function drawFisherman(x, y, flip) {
  x = Math.round(x); y = Math.round(y); const br = Math.floor(gt * 1.5) & 1;
  rect(x - 6, y - 16 + br, 12, 14, '#d9a63a'); rect(x - 6, y - 16 + br, 2, 14, '#b88a14'); rect(x - 4, y - 6, 8, 2, '#7a5a1a');
  rect(x - 4, y - 24 + br, 8, 8, '#e2b48a'); rect(x - 3, y - 20 + br, 6, 3, '#d8d8e0');
  rect(x - 3, y - 22 + br, 1, 2, '#2a1a14'); rect(x + 2, y - 22 + br, 1, 2, '#2a1a14');
  rect(x - 8, y - 27 + br, 16, 3, '#f2f0e4'); rect(x - 5, y - 31 + br, 10, 5, '#f2f0e4'); rect(x - 5, y - 27 + br, 10, 1, '#2a86c4');
  rect(x - 4, y - 2, 3, 2, '#3a2415'); rect(x + 1, y - 2, 3, 2, '#3a2415');
  rect(x + (flip ? -10 : 8), y - 28 + br, 1, 24, '#8b5a2b');
}
function drawPierPost(t) { const x = Math.round(t.x), y = Math.round(t.y); rect(x - 2, y - 8, 4, 10, '#6e4521'); rect(x - 2, y - 8, 4, 2, '#8b5a2b'); rect(x - 1, y - 9, 2, 1, '#c9b890'); }
function drawSubArch(t) {
  const x = Math.round(t.x), y = Math.round(t.y);
  rect(x - 20, y - 32, 40, 34, '#5a6470'); rect(x - 20, y - 32, 40, 3, '#7a8794'); rect(x - 14, y - 26, 28, 28, '#0a1620'); rect(x - 10, y - 30, 20, 4, '#5a6470');
  rect(x - 20, y - 22, 6, 24, '#6a7684'); rect(x + 14, y - 22, 6, 24, '#4a5460');
  for (let i = 0; i < 5; i++) rect(x - 18 + i * 8, y - 34, 4, 3, i % 2 ? '#2f8a6a' : '#3fae8a');
  ctx.globalAlpha = .35 + .25 * Math.sin(gt * 3); circ(ctx, x, y - 12, 9, '#4fd8ff'); ctx.globalAlpha = 1;
  rect(x - 14, y + 1, 28, 3, 'rgba(255,255,255,.35)');
}
function drawFern(t) {
  const x = Math.round(t.x), y = Math.round(t.y), sw = Math.round(Math.sin(gt * 1.5 + t.x * .3)), G = ['#2f8a3a', '#3fae4a', '#6fd65f'];
  rect(x - 1, y - 4, 3, 4, '#256b2e');
  for (const f of [[-9, -6, 7, 0], [-7, -10, 6, 1], [-3, -14, 6, 2], [2, -11, 6, 1], [4, -7, 7, 0]]) { rect(x + f[0] + sw, y + f[1], f[2], 2, G[f[3]]); rect(x + f[0] + (f[0] < 0 ? f[2] - 2 : 0) + sw, y + f[1] + 2, 2, 3, G[0]); }
  rect(x - 1, y - 9, 2, 5, '#4fbf4f');
}
function drawBeachFloor() {
  const cx = Math.round(cam.x), cy = Math.round(cam.y);
  // mar
  for (let y = Math.max(0, cy - 4); y < Math.min(640, cy + V + 4); y += 2) {
    const sx = seaX(y); rect(sx, y, 640 - sx, 2, '#2a86c4');
    rect(sx - 3, y, 3, 2, '#eaf6ff'); rect(sx - 8, y, 5, 2, '#f1e2a8');
  }
  for (let y = Math.max(0, Math.floor(cy / 14) * 14); y < Math.min(640, cy + V + 14); y += 14) for (let x = 0; x < 260; x += 26) {
    const wx = seaX(y) + 12 + x + Math.round(Math.sin(gt * 1.3 + y * .2 + x) * 5); if (wx > 630 || wx < cx - 20 || wx > cx + V + 20) continue; rect(wx, y, 10, 1, '#5fb4e8');
  }
  rect(seaX(0) + 40, 0, 600, 640, 'rgba(10,50,110,.12)');
  // conchas y piedras (decoración fija)
  const r = mulberry32(9001);
  for (let i = 0; i < 46; i++) { const x = 30 + r() * 340, y = 40 + r() * 580, k = (r() * 3) | 0; if (x > 280 && x < 360 && y > 270 && y < 360) continue; if (x < cx - 6 || x > cx + V + 6 || y < cy - 6 || y > cy + V + 6) continue; if (k === 0) { rect(x, y, 3, 2, '#f2c0b8'); rect(x, y, 3, 1, '#fde0da'); } else if (k === 1) { rect(x, y, 2, 2, '#ffd23f'); rect(x - 1, y, 4, 1, '#ffd23f'); } else rect(x, y, 4, 3, '#9aa3b0'); }
  // algas y peces decorativos
  for (let i = 0; i < 18; i++) { const ay = 50 + ((i * 193) % 570), ax = seaX(ay) + 18 + ((i * 131) % Math.max(20, 600 - seaX(ay))); if (ax > cx + V + 10 || ay < cy - 20 || ay > cy + V + 20 || ax < cx - 10) continue; const sw = Math.round(Math.sin(gt * 2 + i) * 2); for (let k = 0; k < 4; k++) rect(ax + sw * (k / 3), ay - k * 4, 2, 4, i % 2 ? '#2f8a4a' : '#3fae5a'); }
  for (let i = 0; i < 22; i++) {
    const sp = 10 + (i % 5) * 4, fy = 54 + i * 25 + Math.sin(gt * .8 + i * 1.7) * 7, base = seaX(fy) + 16, span = 622 - base - 8, ph = (gt * sp + i * 83.7) % span, left = i & 1, fx = left ? base + span - ph : base + ph;
    if (fx < cx - 10 || fx > cx + V + 10 || fy < cy - 10 || fy > cy + V + 10) continue;
    const c = ['#ffb347', '#7fd0ff', '#ff8a8a', '#c9a0ff'][i % 4]; if (left) { rect(fx, fy, 5, 3, c); rect(fx + 5, fy, 2, 1, c); rect(fx + 5, fy + 2, 2, 1, c); rect(fx, fy, 1, 1, '#101018'); } else { rect(fx, fy, 5, 3, c); rect(fx - 2, fy, 2, 1, c); rect(fx - 2, fy + 2, 2, 1, c); rect(fx + 4, fy, 1, 1, '#101018'); }
  }
  // muelle
  for (let x = 330; x < 540; x += 10) for (let y = 300; y < 334; y += 6) { rect(x, y, 10, 6, ((x / 10 + y / 6) & 1) ? '#8b5a2b' : '#7a4a21'); rect(x, y, 10, 1, '#6a3f1c'); }
}
function drawBeachBack() { const cx = Math.round(cam.x), cy = Math.round(cam.y); void cx; void cy; }
function buildBeach() {
  const m = newMap(640, 640, [18, 622, 46, 622], beachTiles); MAPS.beach = m; useMap(m);
  for (const p of [[70, 120], [150, 80], [90, 470], [200, 540], [250, 150], [60, 330], [310, 520]]) addObs(p[0], p[1], { draw: drawPalm, r: 5, struct: true, sw: 14 });
  addObs(292, 304, { draw: drawFishStall, r: 4, struct: true, sw: 48 }); for (const dx of [-20, 20]) addObs(292 + dx, 304, { r: 8, struct: true, noDraw: true });
  m.inter.push({ id: 'fishShop', x: 292, y: 322, r: 26, fn: () => talkFishShop() });
  for (const p of [[336, 336], [440, 336], [536, 336], [440, 298], [536, 298]]) addObs(p[0], p[1], { draw: drawPierPost, r: 2.5, struct: true, sw: 6 });
  m.inter.push({ id: 'fishSpot', x: 528, y: 316, r: 24, fn: () => startFishPick() });
  { const R = RUNES.beach; addObs(R.x, R.y, { draw: t => drawRune(t, 'beach'), r: 9, struct: true, sw: 20 }); m.inter.push({ id: 'runeB', x: R.x, y: R.y + 16, r: 28, cond: () => R.on, fn: () => openRuneMenu('beach') }); }
  addObs(590, 112, { draw: drawSubArch, r: 14, struct: true, sw: 44 });
  m.inter.push({ id: 'subArch', x: 590, y: 136, r: 28, fn: () => askSub() });
  { const sx = y => 400 + Math.round(18 * Math.sin(y / 55)), rr = mulberry32(606), fern = (x, y) => addObs(x + rr() * 3 - 1.5, y + rr() * 2 - 1, { draw: drawFern, r: 6, struct: true, sw: 14 });
    for (let x = 20; x < sx(44) - 6; x += 12) fern(x, 44);
    for (let x = 20; x < sx(628) - 6; x += 12) fern(x, 628);
    for (let y = 56; y < 616; y += 12) if (y < 292 || y > 348) fern(20, y); }
  m.floor.push({ x: 0, y: 0, draw: drawBeachFloor });
  m.touch.push({ id: 'beachExit', x: 14, y: 320, r: 24, armed: true, fn: () => { sfx('stairs'); fadeTo(() => enterZone('forest', 1548, 640, {})); } });
  return m;
}
function talkFishShop() { if (paused) return; if (!fisherFreed) { openDialog('Puesto del puerto', ['El puesto está vacío y cubierto de polvo. Parece que alguien lo abandonó a toda prisa.']); return; } openShop('fish'); }
/* ---- Cangrejos ---- */
function spawnCrabs() { for (let n = 0, t = 0; n < 9 && t < 200; t++) { const x = 40 + Math.random() * 330, y = 60 + Math.random() * 540; if (x > seaX(y) - 20 || (x > 270 && x < 360 && y > 270 && y < 360) || treeNear(x, y, 16)) continue; boars.push(newBoar(x, y, 'crab')); n++; } }
function updateCrab(b, dt) {
  b.anim += dt * 8; b.t += dt; b.timer = (b.timer || 0) - dt;
  if (b.state === 'stagger' || b.state === 'recover') { b.timer -= 0; if (b.timer <= 0) b.state = 'wander'; return; }
  b.state = 'wander';
  const dP = Math.hypot(P.x - b.x, P.y - b.y);
  if (b.timer <= 0) { b.dir = Math.random() < .75 ? (Math.random() < .5 ? 0 : Math.PI) : Math.random() * TAU; b.mv = Math.random() < .6; b.timer = rand(.6, 1.8); if (dP < 24 && !P.dead) { b.dir = Math.atan2(b.y - P.y, b.x - P.x); b.mv = true; } }
  if (b.mv) { const x2 = b.x + Math.cos(b.dir) * 26 * dt; if (x2 < seaX(b.y) - 6) moveEnt(b, Math.cos(b.dir) * 26 * dt, Math.sin(b.dir) * 26 * dt, b.r); else b.dir += Math.PI; }
  b.face = Math.cos(b.dir || 0) >= 0 ? 0 : Math.PI;
}
function drawCrab(b) {
  if (drawPixorSheet(spriteSheets.crab, b, 24, 24)) return;
  const ox = Math.round(b.x), oy = Math.round(b.y), f = Math.floor(b.anim) & 1;
  rect(ox - 4, oy - 3, 8, 4, '#d6452a'); rect(ox - 3, oy - 4, 6, 1, '#ef6a4a'); rect(ox - 2, oy - 6, 1, 2, '#d6452a'); rect(ox + 1, oy - 6, 1, 2, '#d6452a'); rect(ox - 2, oy - 7, 1, 1, '#101018'); rect(ox + 1, oy - 7, 1, 1, '#101018');
  rect(ox - 7, oy - 4 - f, 3, 2, '#ef6a4a'); rect(ox + 4, oy - 4 - (1 - f), 3, 2, '#ef6a4a');
  for (let i = 0; i < 3; i++) { rect(ox - 5 - f, oy + 1, 1, 1 + (i & 1), '#a8301a'); rect(ox + 4 + f, oy + 1, 1, 1 + (i & 1), '#a8301a'); }
}
/* ---- Ruinas Submarinas ---- */
function askSub() {
  if (paused) return;
  dunNext = startSub; dunTitle = '¿Entrar a las Ruinas Submarinas?'; dunMsg = 'Solo podrás salir en el piso 5 si derrotas al jefe. ¿Guardar antes?';
  ovOrigin = 'beach'; openOverlay(dunTitle, dunMsg, 'x'); showView('dun');
}
function startSub() { sfx('cave'); fadeTo(() => enterZone('dungeon', 120, 192, { floor: 1, seed: (Math.random() * 1e9) | 0, fresh: true, sub: true })); }
function drawCoral(t) {
  const x = Math.round(t.x), y = Math.round(t.y), c = t.col || '#d6527a', d = '#8a2a4a';
  rect(x - 9, y - 3, 18, 5, '#2a4a52'); rect(x - 7, y - 13, 4, 11, c); rect(x - 2, y - 18, 4, 16, c); rect(x + 3, y - 11, 4, 9, c);
  rect(x - 8, y - 14, 2, 2, d); rect(x - 3, y - 19, 2, 2, d); rect(x + 4, y - 12, 2, 2, d); rect(x - 6, y - 12, 1, 8, '#ff9ab8');
}
function drawFisherCage(t) {
  const x = Math.round(t.x), y = Math.round(t.y), open = dun.fisher && dun.fisher.free;
  rect(x - 12, y - 2, 24, 3, '#4a4f58');
  if (!open) { rect(x - 12, y - 28, 24, 2, '#6a727e'); for (let i = 0; i < 6; i++) rect(x - 11 + i * 4, y - 27, 1, 26, '#8a929e'); if (dun.fisher) drawFisherman(x, y - 2, false); }
  else { rect(x - 12, y - 28, 3, 26, '#6a727e'); rect(x + 9, y - 28, 3, 26, '#6a727e'); rect(x - 12, y - 28, 24, 2, '#4a4f58'); }
}
function buildSubFloor(floor, seed) {
  const r = mulberry32(seed), m = newMap(240, 240, [26, 214, 56, 214], subTiles); MAPS.dungeon = m; useMap(m);
  const avoid = [{ x: 120, y: 192, r: 48 }, { x: 120, y: 64, r: 46 }, { x: 196, y: 198, r: 32 }];
  if (floor === 5) avoid.push({ x: 120, y: 96, r: 56 }, { x: 204, y: 76, r: 34 });
  const nR = floor === 5 ? 0 : 5 + ((r() * 3) | 0), cols = ['#d6527a', '#e8863a', '#9a6ad6', '#3fae8a'];
  for (let n = 0, tries = 0; n < nR && tries < 500; tries++) {
    const x = 42 + r() * 156, y = 72 + r() * 128; if (avoid.some(a => Math.hypot(x - a.x, y - a.y) < a.r) || treeNear(x, y, 36)) continue;
    addObs(x, y, { draw: drawCoral, col: cols[(r() * cols.length) | 0], r: 8, struct: true, sw: 20 }); n++;
  }
  if (floor === 5) { addObs(204, 76, { draw: drawFisherCage, r: 11, struct: true, sw: 26 }); }
  m.floor.push({ x: 0, y: 0, draw: drawSubDeco });
  m.inter.push({ id: 'dDown', x: 120, y: 66, r: 28, cond: () => dun.doorOn, fn: () => goDown() });
  m.inter.push({ id: 'dUp', x: 196, y: 198, r: 28, cond: () => dun.stairsOn, fn: () => askExitDungeon() });
  return m;
}
function drawSubDeco() {
  const cx = Math.round(cam.x), cy = Math.round(cam.y), r = mulberry32(555);
  for (let i = 0; i < 30; i++) { const x = 30 + r() * 180, y = 60 + r() * 150, k = (r() * 3) | 0; if (k === 0) { rect(x, y, 3, 2, '#f2c0b8'); } else if (k === 1) { rect(x, y, 4, 3, '#4a6a74'); } else { rect(x, y, 1, 3, '#3fae5a'); rect(x + 1, y + 1, 1, 3, '#2f8a4a'); } }
  rect(106, 54, 28, 14, '#0a1620'); rect(104, 52, 32, 3, '#6a7684'); rect(104, 52, 3, 16, '#6a7684'); rect(133, 52, 3, 16, '#4a5460');
  if (dun.doorOn) { ctx.globalAlpha = .4 + .2 * Math.sin(gt * 4); circ(ctx, 120, 62, 12, '#7dff7a'); ctx.globalAlpha = 1; }
  if (dun.stairsOn) { rect(188, 194, 16, 10, '#8a929e'); rect(190, 192, 12, 3, '#bff3ff'); rect(192, 196, 8, 6, '#4fd8ff'); }
  for (let i = 0; i < 6; i++) { const ax = 40 + (i * 37) % 160, sw = Math.round(Math.sin(gt * 2 + i) * 2); for (let k = 0; k < 4; k++) rect(ax + sw * (k / 3), 214 - k * 4, 2, 4, i % 2 ? '#2f8a4a' : '#3fae5a'); }
  if (dun.fisher && dun.fisher.free && dun.ev === 'walk') drawFisherman(dun.fisher.x, dun.fisher.y, dun.fisher.flip);
  void cx; void cy;
}
function spawnSubFloor() {
  const f = dun.floor;
  const place = type => { for (let i = 0; i < 90; i++) { const x = 44 + Math.random() * 152, y = 72 + Math.random() * 84; if (Math.hypot(x - 120, y - 192) < 80 || treeNear(x, y, 16) || boars.some(b => Math.hypot(b.x - x, b.y - y) < 22)) continue; boars.push(newBoar(x, y, type)); spark(x, y - 6, 5, '#bfe8ff', 40, 0, TAU); return; } boars.push(newBoar(120 + rand(-30, 30), 110, type)); };
  if (f === 5) {
    if (krakenDead) { dun.cleared = true; dun.stairsOn = true; dun.wlT = 0; dun.wl = 0; }
    else { boars.push(newBoar(120, 96, 'kraken')); if (!fisherFreed) dun.fisher = { x: 204, y: 78, free: false, flip: false }; }
  } else {
    const cnt = [[2, 1, 0], [3, 2, 0], [5, 3, 1], [6, 3, 2]][f - 1];
    for (let i = 0; i < cnt[0]; i++) place('puffer'); for (let i = 0; i < cnt[1]; i++) place('squid'); for (let i = 0; i < cnt[2]; i++) place('shark');
  }
  dun.spawned = true;
}
function updateAir(dt) {
  if (!(curZone === 'dungeon' && dun.sub)) return;
  const sp = .55 * dt; dun.wl += clamp(dun.wlT - dun.wl, -sp, sp);
  if (P.dead) return;
  if (dun.wl > .35) { if (upg.lung === 2) P.air = 10; else { P.air = Math.max(0, P.air - dt / 5.5); if (P.air <= 0) { dun.airTick -= dt; if (dun.airTick <= 0) { dun.airTick = 1; directHit(10, '#6ab8ff'); } } else dun.airTick = 0; } }
  else P.air = Math.min(10, P.air + dt * 3.5);
}
const bubbleEls = []; (function () { const c = $('bubbles'); for (let i = 0; i < 10; i++) { const d = document.createElement('i'); c.appendChild(d); bubbleEls.push(d); } })();
function updateBubbles() {
  const on = curZone === 'dungeon' && dun && dun.sub; const c = $('bubbles'); if (c.style.display !== (on ? 'flex' : 'none')) c.style.display = on ? 'flex' : 'none';
  if (!on) return; const full = Math.ceil(P.air - 1e-6); for (let i = 0; i < 10; i++) { const o = i < full; if (bubbleEls[i]._o !== o) { bubbleEls[i]._o = o; bubbleEls[i].className = o ? 'on' : ''; } }
}
function drawSubScreen() {
  if (curZone === 'dungeon' && dun.sub && dun.wl > .01) { ctx.fillStyle = 'rgba(20,90,150,' + (.3 * dun.wl).toFixed(3) + ')'; ctx.fillRect(0, 0, V, V); ctx.globalAlpha = .12 * dun.wl; for (let i = 0; i < 5; i++) { const x = (i * 57 + gt * 8) % (V + 40) - 20; ctx.fillStyle = '#bfe8ff'; ctx.fillRect(x, 0, 10, V); } ctx.globalAlpha = 1; }
  if (inkT > 0) { ctx.fillStyle = 'rgba(8,6,14,' + Math.min(1, inkT * 1.3).toFixed(3) + ')'; ctx.fillRect(0, 0, V, V); }
}
function updateSubFx(dt) {
  inkT = Math.max(0, inkT - dt); mountLock = Math.max(0, mountLock - dt);
  if (curZone === 'dungeon' && dun.sub && dun.wl > .3 && Math.random() < .35) parts.push({ x: cam.x + rand(0, V), y: cam.y + V + 4, vx: rand(-4, 4), vy: -rand(18, 36), life: 2.6, max: 2.6, c: 'rgba(200,235,255,.7)', s: 1, g: 0 });
  if (P.pullT > 0) {
    const k = boars.find(b => b.type === 'kraken' && !b.dying);
    if (!k) P.pullT = 0; else { const dx = k.x - P.x, dy = k.y - P.y, d = Math.hypot(dx, dy); P.pullT -= dt; if (d < 46) P.pullT = 0; else moveEnt(P, dx / d * 210 * dt, dy / d * 210 * dt, P.r); P.ang = Math.atan2(dy, dx); }
  }
  for (const w of whirls) {
    w.t -= dt; const dx = w.x - P.x, dy = w.y - P.y, d = Math.hypot(dx, dy);
    if (!P.dead && d < 80 && d > 1) moveEnt(P, dx / d * 52 * dt, dy / d * 52 * dt, P.r);
    if (!P.dead && d < 9) { w.t = 0; hurtPlayer(30, w.x, w.y, 120); spark(w.x, w.y, 10, '#bfe8ff', 90, 0, TAU); sfx('splash'); }
  }
  whirls = whirls.filter(w => w.t > 0);
}
function drawSubFx() {
  for (const w of whirls) { const a = gt * 6, fade = Math.min(1, w.t); ctx.globalAlpha = .75 * fade; for (let k = 0; k < 22; k++) { const rr = 4 + k * 1.5, an = a - k * .5; rect(Math.round(w.x + Math.cos(an) * rr) - 1, Math.round(w.y + Math.sin(an) * rr * .7) - 1, 2, 2, k % 2 ? '#e8f6ff' : '#4fb0e8'); } ctx.globalAlpha = 1; ringPts(w.x, w.y, 80, '#7fc4ee', .12, 1); }
  for (const b of boars) {
    if (b.dying) continue;
    if (b.type === 'kraken' && b.state === 'slam') ringPts(b.x, b.y, 72, '#ff4d2a', .3 + .5 * (1 - b.timer / .6), 2);
    if (b.type === 'puffer' && b.state === 'inflate') ringPts(b.x, b.y - 4, 12, '#9bff6a', .4, 1);
    if (b.type === 'squid' && b.state === 'windup') ringPts(b.x, b.y, 10, '#c9a0ff', .6, 1);
    if (b.type === 'shark' && b.state === 'windup') ringPts(b.x, b.y, 16, '#ff4d2a', .3 + .5 * (1 - b.timer / .45), 2);
  }
}
/* ---- Enemigos del mar ---- */
function updatePuffer(b, dt) {
  b.anim += dt * 5; b.cd = (b.cd || 0) - dt; b.timer = (b.timer || 0) - dt;
  if (b.state === 'stagger' || b.state === 'recover') { if (b.timer <= 0) b.state = 'wander'; return; }
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy);
  if (b.state === 'inflate') {
    b.immune = true;
    if (!b.fired && b.timer <= .65) { b.fired = true; const o = Math.random() * TAU; for (let i = 0; i < 8; i++) { const a = o + i * Math.PI / 4; projs.push({ kind: 'spike', x: b.x, y: b.y - 4, vx: Math.cos(a) * 125, vy: Math.sin(a) * 125, life: 1.8, sx: b.x, sy: b.y }); } sfxAt('bwave', b.x, b.y); }
    if (b.timer <= 0) { b.state = 'wander'; b.immune = false; b.cd = 1; b.timer = 0; }
    return;
  }
  b.state = 'wander'; b.immune = false;
  if (b.timer <= 0) { b.dir = Math.random() * TAU; b.mv = Math.random() < .7; b.timer = rand(1.2, 2.8); }
  if (b.mv) { moveEnt(b, Math.cos(b.dir) * 22 * dt, Math.sin(b.dir) * 22 * dt, b.r); b.face = b.dir; } 
  if (!P.dead && d < 62 && b.cd <= 0) { b.state = 'inflate'; b.timer = 1; b.fired = false; b.immune = true; b.face = Math.atan2(dy, dx); sfxAt('alert', b.x, b.y); }
}
function updateSquid(b, dt) {
  b.anim += dt * 4; b.cd = (b.cd || 1.5) - dt; b.jet = (b.jet || 0) - dt; b.vx = b.vx || 0; b.vy = b.vy || 0;
  if (b.state === 'stagger' || b.state === 'recover') { b.timer -= dt; if (b.timer <= 0) b.state = 'wander'; b.vx *= .9; b.vy *= .9; return; }
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx);
  const k = Math.pow(.04, dt); b.vx *= k; b.vy *= k; moveEnt(b, b.vx * dt, b.vy * dt, b.r);
  if (b.state === 'windup') { b.timer -= dt; turnFace(b, toP, 6, dt); if (b.timer <= 0) { projs.push({ kind: 'ink', x: b.x, y: b.y - 4, vx: Math.cos(toP) * 200, vy: Math.sin(toP) * 200, life: 1.6, sx: b.x, sy: b.y }); sfxAt('book', b.x, b.y); b.state = 'wander'; b.cd = 2.6; } return; }
  b.state = 'wander'; turnFace(b, toP, 3, dt);
  if (b.jet <= 0) { const away = d < 120 ? toP + Math.PI + rand(-.7, .7) : toP + rand(-1.2, 1.2); b.vx = Math.cos(away) * 120; b.vy = Math.sin(away) * 120; b.jet = rand(1.1, 1.8); b.pulse = .3; }
  if (!P.dead && b.cd <= 0 && d < 190) { b.state = 'windup'; b.timer = .45; }
}
function updateShark(b, dt) {
  b.anim += dt * 6; b.timer = (b.timer || 0) - dt; b.t += dt;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx);
  if (b.state === 'stagger') { if (b.timer <= 0) { b.state = 'wander'; b.timer = 1; } return; }
  if (b.state === 'recover') { if (b.timer <= 0) { b.state = 'wander'; b.timer = rand(2, 3.2); b.orb = (b.orb || 0) + rand(0, 6); b.dirO = Math.random() < .5 ? 1 : -1; } return; }
  if (b.state === 'windup') { turnFace(b, toP, 9, dt); if (b.timer <= 0) { b.state = 'charge'; b.timer = .55; b.cAng = b.face; b.hit = false; sfxAt('slam', b.x, b.y); } return; }
  if (b.state === 'charge') {
    moveEnt(b, Math.cos(b.cAng) * 240 * dt, Math.sin(b.cAng) * 240 * dt, b.r);
    if (!b.hit && !P.dead && d < b.r + P.r + 4 && P.inv <= 0) { b.hit = true; hurtPlayer(40, b.x, b.y, 220); applyBleedP(5, 3); }
    if (b.timer <= 0) { b.state = 'recover'; b.timer = .9; } return;
  }
  b.state = 'wander'; b.dirO = b.dirO || 1; b.orb = (b.orb || 0) + b.dirO * 1.3 * dt;
  const tx = P.x + Math.cos(b.orb) * 72, ty = P.y + Math.sin(b.orb) * 72, ex = tx - b.x, ey = ty - b.y, ed = Math.hypot(ex, ey) || 1;
  moveEnt(b, ex / ed * 78 * dt, ey / ed * 78 * dt, b.r); turnFace(b, Math.atan2(ey, ex), 5, dt);
  if (!P.dead && b.timer <= 0 && d < 120) { b.state = 'windup'; b.timer = .45; b.face = toP; sfxAt('alert', b.x, b.y); }
  else if (b.timer <= 0) b.timer = .5;
}
function krakenAlive() { return boars.some(b => b.type === 'kraken' && !b.dying); }
function updateKraken(b, dt) {
  if (!b.init) { b.init = true; b.state = 'idle'; b.timer = 2.2; b.ph = 1; b.step = 0; b.tentCd = 1.5; b.grabCd = 3; b.farT = 0; b.face = Math.PI / 2; }
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx);
  b.anim += dt * 3;
  if (b.ph === 1 && b.hp <= b.max * .5) { b.ph = 2; b.step = 0; b.state = 'recover'; b.timer = 1.4; whirls = []; spark(b.x, b.y - 10, 24, '#e0a0ff', 140, 0, TAU); shake = Math.max(shake, 6); sfxAt('bwave', b.x, b.y); toast('El Kraken se enfurece · Fase 2'); }
  b.tentCd -= dt; b.grabCd -= dt; turnFace(b, toP, 2, dt);
  const dmgT = b.ph === 2 ? 60 : 40;
  switch (b.state) {
    case 'idle': {
      b.timer -= dt;
      if (!P.dead && d < 72 && b.tentCd <= 0) { b.state = 'slam'; b.timer = .6; sfxAt('alert', b.x, b.y); break; }
      if (!P.dead && d > 125 && P.pullT <= 0) b.farT += dt; else b.farT = 0;
      if (!P.dead && b.farT > .9 && b.grabCd <= 0) { b.state = 'grab'; b.timer = .5; b.farT = 0; sfxAt('alert', b.x, b.y); break; }
      if (b.timer <= 0 && !P.dead) { const seq = b.ph === 1 ? ['ink', 'summon'] : ['whirl', 'summon'], a = seq[b.step % 2]; b.step++; b.state = a === 'ink' ? 'inkWind' : a === 'summon' ? 'sumWind' : 'whirl'; b.timer = a === 'whirl' ? .6 : .7; sfxAt('vcast', b.x, b.y); }
      break;
    }
    case 'slam':
      b.timer -= dt;
      if (b.timer <= 0) { if (!P.dead && P.inv <= 0 && d < 72 + P.r) hurtPlayer(dmgT, b.x, b.y, 240); sfxAt('slam', b.x, b.y); shake = Math.max(shake, 4); spark(b.x, b.y, 12, '#bfe8ff', 110, 0, TAU); b.tentCd = 2; b.state = 'recover'; b.timer = .9; }
      break;
    case 'grab':
      b.timer -= dt;
      if (b.timer <= 0) { P.pullT = 3; b.grabCd = 5; sfxAt('slam', b.x, b.y); b.state = 'hold'; b.timer = 3.1; }
      break;
    case 'hold': b.timer -= dt; if (P.pullT <= 0 || b.timer <= 0) { P.pullT = 0; b.state = 'recover'; b.timer = .7; } break;
    case 'inkWind':
      b.timer -= dt;
      if (b.timer <= 0) { directHit(15, '#c9a0ff'); inkT = 1; spark(P.x, P.y - 10, 16, '#3a2a55', 90, 0, TAU); sfxAt('book', b.x, b.y); b.state = 'recover'; b.timer = 1.2; }
      break;
    case 'sumWind':
      b.timer -= dt;
      if (b.timer <= 0) {
        const tp = b.ph === 1 ? 'puffer' : 'shark', n = b.ph === 1 ? 2 : 1;
        if (boars.filter(e => !e.dying && (e.type === 'puffer' || e.type === 'shark')).length < 3) for (let i = 0; i < n; i++) { const a = Math.random() * TAU, x = clamp(b.x + Math.cos(a) * 50, 40, 200), y = clamp(b.y + 30 + Math.abs(Math.sin(a)) * 30, 70, 200); boars.push(newBoar(x, y, tp)); spark(x, y - 6, 8, '#bfe8ff', 70, 0, TAU); }
        sfxAt('spectre', b.x, b.y); b.state = 'recover'; b.timer = 1.1;
      }
      break;
    case 'whirl':
      b.timer -= dt;
      if (b.timer <= 0) { whirls = []; for (let i = 0; i < 5; i++) for (let t = 0; t < 30; t++) { const x = rand(46, 194), y = rand(70, 206); if (Math.hypot(x - b.x, y - b.y) < 36 || whirls.some(w => Math.hypot(w.x - x, w.y - y) < 36)) continue; whirls.push({ x, y, t: 3 }); break; } sfxAt('bwave', b.x, b.y); b.state = 'recover'; b.timer = 1.3; }
      break;
    case 'recover': b.timer -= dt; if (b.timer <= 0) { b.state = 'idle'; b.timer = 1.6; } break;
    case 'stagger': b.timer -= dt; if (b.timer <= 0) { b.state = 'idle'; b.timer = 1; } break;
  }
}
function onKrakenDead(b) {
  krakenDead = true; if (upg.lung < 1) { upg.lung = 1; toast('Obtuviste el Pulmón de Kraken (pestaña Mejoras)'); sfx('levelup'); }
  for (const e of boars) if (e !== b && !e.dying) { e.noXp = true; e.suicide = true; e.hp = 0; e.dying = true; e.dyingT = .55; dust(e.x, e.y, 6, '#bfe8ff'); }
  projs = []; whirls = []; P.pullT = 0; shake = Math.max(shake, 8); dun.ev = 'wait'; dun.evT = 1.6; dun.wlT = 0; setTrack('cave');
}
function updateFisherEvent(dt) {
  if (!(curZone === 'dungeon' && dun.sub)) return;
  if (dun.ev === 'wait') { dun.evT -= dt; if (dun.evT <= 0 && dun.fisher) { dun.ev = 'talk'; dun.fisher.free = true; fisherFreed = true; spark(dun.fisher.x, dun.fisher.y - 14, 18, '#e6e6f0', 90, 0, TAU); sfx('unlock'); openDialog('Pescador', ['Muchas gracias, podrás encontrarme en el puerto.'], () => { dun.ev = 'walk'; }); } else if (dun.evT <= 0 && !dun.fisher) { dun.ev = 'done'; dun.stairsOn = true; } }
  else if (dun.ev === 'walk' && dun.fisher) {
    const s = dun.fisher, dx = 196 - s.x, dy = 204 - s.y, d = Math.hypot(dx, dy);
    if (d < 5) { dun.fisher = null; dun.ev = 'done'; dun.stairsOn = true; sfx('unlock'); toast('Aparece la escalera de subida'); } else { s.x += dx / d * 48 * dt; s.y += dy / d * 48 * dt; s.flip = dx < 0; }
  }
}
/* ---- dibujo de criaturas ---- */
function drawPuffer(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y - 4), inf = b.state === 'inflate', sw = Math.round(Math.sin(b.anim) * 1), m = Math.cos(b.face) >= 0 ? 1 : -1;
  const r = (a, bb, w, h, c) => rect(ox + (m < 0 ? -(a + w) : a), oy + bb, w, h, c);
  if (inf) {
    const g = 1 + Math.round(Math.sin(gt * 18)); circ(ctx, ox, oy, 11 + g, '#e8c94a'); circ(ctx, ox, oy, 9 + g, '#f6e27a'); rect(ox - 8, oy + 3, 16, 5, '#fff3b0');
    for (let i = 0; i < 8; i++) { const a = i * Math.PI / 4; rect(Math.round(ox + Math.cos(a) * 12) - 1, Math.round(oy + Math.sin(a) * 12) - 1, 3, 3, '#7a5a1a'); }
    rect(ox - 4, oy - 3, 2, 3, '#101018'); rect(ox + 2, oy - 3, 2, 3, '#101018'); rect(ox - 2, oy + 3, 4, 1, '#7a5a1a');
  } else {
    r(-5, -3, 10, 7, '#d8b84a'); r(-4, -4, 8, 1, '#e8cf6a'); r(-4, 3, 8, 2, '#fff3b0'); r(5, -1 + sw, 3, 4, '#b8962a'); r(-3, -6, 2, 2, '#b8962a'); r(2, -1, 2, 2, '#101018'); r(1, 2, 2, 1, '#7a5a1a');
    for (let i = 0; i < 3; i++) r(-3 + i * 3, -5, 1, 1, '#7a5a1a');
  }
}
function drawSquid(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y - 4), puls = b.pulse > 0 ? (b.pulse -= .02, 2) : 0, w = Math.floor(b.anim * 2) & 1;
  circ(ctx, ox, oy - 4, 6 + puls, '#c75a8a'); rect(ox - 5, oy - 4, 10, 5, '#c75a8a'); rect(ox - 4, oy - 9, 8, 3, '#e07aa6'); rect(ox - 3, oy - 3, 2, 3, '#fff'); rect(ox + 1, oy - 3, 2, 3, '#fff'); rect(ox - 2, oy - 2, 1, 2, '#101018'); rect(ox + 2, oy - 2, 1, 2, '#101018');
  for (let i = 0; i < 4; i++) rect(ox - 5 + i * 3, oy + 1, 2, 5 + ((i + w) & 1) * 2, '#a8406e');
  if (b.state === 'windup') { ctx.globalAlpha = .4; circ(ctx, ox, oy - 3, 10, '#3a2a55'); ctx.globalAlpha = 1; }
}
function drawShark(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y - 4), m = Math.cos(b.face) >= 0 ? 1 : -1, sw = Math.round(Math.sin(b.anim) * 2), ch = b.state === 'charge' || b.state === 'windup';
  const r = (a, bb, w, h, c) => rect(ox + (m < 0 ? -(a + w) : a), oy + bb, w, h, c);
  r(-12, -4, 22, 8, '#7a8fa6'); r(-10, -5, 18, 1, '#8fa5bb'); r(-9, 3, 16, 2, '#dfe9f5'); r(10, -2, 4, 5, '#7a8fa6'); r(-16 - sw, -6, 5, 3, '#6a7f96'); r(-18 - sw, -9, 4, 4, '#6a7f96'); r(-16 - sw, 1, 5, 3, '#6a7f96');
  r(-3, -9, 4, 5, '#5a6f86'); r(0, 4, 4, 3, '#6a7f96'); r(7, -2, 2, 2, '#101018'); r(10, 1, 3, 1, '#fff'); r(11, 2, 1, 1, '#fff');
  if (ch) { r(6, -1, 2, 2, '#ff2a2a'); ctx.globalAlpha = .25; circ(ctx, ox, oy, 14, '#ff4d2a'); ctx.globalAlpha = 1; }
}
function drawKraken(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y), bob = Math.round(Math.sin(b.anim) * 1.5), P2 = b.ph === 2, C = P2 ? '#a02a6a' : '#7a3a9a', Cd = P2 ? '#6a1a46' : '#4e2266', Cl = P2 ? '#d0508e' : '#a05ac0';
  for (let i = 0; i < 8; i++) { const a = i / 8 * TAU + .2, sx = ox + Math.cos(a) * 16, sy = oy + 4 + Math.abs(Math.sin(a)) * 8; for (let k = 0; k < 5; k++) { const w = Math.sin(b.anim + i + k * .8) * (2 + k); rect(Math.round(sx + Math.cos(a) * k * 4 + w) - 2, Math.round(sy + k * 3), 4, 4, k % 2 ? C : Cd); } }
  circ(ctx, ox, oy - 12 + bob, 19, Cd); circ(ctx, ox, oy - 13 + bob, 17, C); circ(ctx, ox - 6, oy - 20 + bob, 6, Cl);
  rect(ox - 11, oy - 14 + bob, 7, 8, '#fff3b0'); rect(ox + 4, oy - 14 + bob, 7, 8, '#fff3b0'); rect(ox - 9, oy - 13 + bob, 3, 7, P2 ? '#ff2a4a' : '#101018'); rect(ox + 6, oy - 13 + bob, 3, 7, P2 ? '#ff2a4a' : '#101018');
  rect(ox - 5, oy - 4 + bob, 10, 2, Cd);
  if (b.state === 'inkWind' || b.state === 'sumWind' || b.state === 'whirl') { ctx.globalAlpha = .3 + .2 * Math.sin(gt * 16); circ(ctx, ox, oy - 12, 24, b.state === 'inkWind' ? '#201030' : '#4fb0e8'); ctx.globalAlpha = 1; }
  if (b.state === 'grab') { for (let k = 1; k <= 8; k++) rect(Math.round(ox + Math.cos(Math.atan2(P.y - oy, P.x - ox)) * k * 14) - 2, Math.round(oy + Math.sin(Math.atan2(P.y - oy, P.x - ox)) * k * 14) - 2, 4, 4, '#a05ac0'); }
  if (b.state === 'hold') { const a = Math.atan2(P.y - oy, P.x - ox), dd = Math.hypot(P.x - ox, P.y - oy); for (let k = 0; k * 6 < dd; k++) rect(Math.round(ox + Math.cos(a) * k * 6) - 2, Math.round(oy + Math.sin(a) * k * 6) - 2 - 6, 4, 4, k % 2 ? '#a05ac0' : '#7a3a9a'); }
}
/* ---- Pesca ---- */
const FISH_STOCK = ['rod1', 'rod2', 'rod3', 'bait'];
const FISH_SET = { c: ['sardine', 'anchovy', 'trout'], r: ['salmon', 'tuna', 'fpuffer'], e: ['swordfish', 'moonfish'], l: ['rainbow', 'golden'] };
const ROD_P = { 1: [['c', .6], ['r', .3], ['e', .1]], 2: [['c', .45], ['r', .35], ['e', .2]], 3: [['r', .6], ['e', .3], ['l', .1]] };
const QTE = { c: { sp: .9, w: .3 }, r: { sp: 1.25, w: .23 }, e: { sp: 1.75, w: .17 }, l: { sp: 2.4, w: .12 } };
function startFishPick() {
  if (paused || fishing) return;
  if (P.mount) { toast('Bájate de la montura para pescar'); return; }
  if (quickId && ITEMS[quickId] && ITEMS[quickId].kind === 'rod' && countItem(quickId) > 0) { startFishing(quickId); return; } // caña asignada: pesca directo con A
  openInventory(); fishPick = true; invMsg = 'Elige una caña'; renderInv();
}
function startFishing(rodId) {
  if (countItem('bait') <= 0) { sfx('deny'); if ($('inv').classList.contains('on')) { invMsg = 'No tienes cebo'; renderInv(); } else toast('No tienes cebo'); return; }
  removeItem('bait'); const rod = ITEMS[rodId].rod; closeInv();
  fishing = { phase: 'wait', t: rand(3, 15), rod, rar: null, m: 0, zone: .5, dir: 1, bt: 0 }; P.ang = 0; sfx('whistle'); showFishUi('Esperando... (D para cancelar)');
}
function showFishUi(msg, bar) { $('fishUi').style.display = 'block'; $('fishMsg').textContent = msg; $('fishBar').style.display = bar ? 'block' : 'none'; }
function hideFishUi() { $('fishUi').style.display = 'none'; }
function cancelFishing() { fishing = null; hideFishUi(); if (Math.random() < .2) toast('Recoges la caña'); }
function pickRarity(rod) { let q = Math.random(), a = 0; for (const [k, p] of ROD_P[rod]) { a += p; if (q < a) return k; } return ROD_P[rod][0][0]; }
function updateFishing(dt) {
  const f = fishing; if (!f) return;
  if (P.dead || !(curZone === 'beach')) { fishing = null; hideFishUi(); return; }
  f.bt += dt;
  if (f.phase === 'wait') { f.t -= dt; if (f.t <= 0) { f.phase = 'qte'; f.rar = pickRarity(f.rod); f.m = 0; f.dir = 1; f.zone = rand(.2, .8 - QTE[f.rar].w); f.life = 4; sfx('alert'); showFishUi('¡Picó! Pulsa A cuando el marcador esté en la zona', true); } }
  else if (f.phase === 'qte') {
    const q = QTE[f.rar]; f.m += f.dir * q.sp * dt; if (f.m >= 1) { f.m = 1; f.dir = -1; } if (f.m <= 0) { f.m = 0; f.dir = 1; }
    f.life -= dt; $('fishMark').style.left = (f.m * 100) + '%'; $('fishZone').style.left = (f.zone * 100) + '%'; $('fishZone').style.width = (q.w * 100) + '%';
    if (f.life <= 0) fishResult(false);
  } else if (f.phase === 'end') { f.t -= dt; if (f.t <= 0) { fishing = null; hideFishUi(); } }
}
function fishingPress() { const f = fishing; if (!f) return; if (f.phase === 'qte') { const q = QTE[f.rar]; fishResult(f.m >= f.zone && f.m <= f.zone + q.w); } }
$('fishBar').addEventListener('pointerdown', e => { e.preventDefault(); fishingPress(); });
function fishResult(ok) {
  const f = fishing; if (!f) return;
  if (!ok) { toast('¡Se escapó!'); sfx('deny'); showFishUi('Se escapó...'); f.phase = 'end'; f.t = .8; return; }
  let id = FISH_SET[f.rar][(Math.random() * FISH_SET[f.rar].length) | 0]; if (id === 'moonfish' && isNight()) id = 'moonfishN';
  if (!canAdd(id)) { toast('Mochila llena: el pez se escapa'); showFishUi('Mochila llena'); f.phase = 'end'; f.t = .8; return; }
  addItem(id, 1); sfx('levelup'); spark(P.x + 40, P.y - 8, 14, '#bfe8ff', 80, 0, TAU); toast('¡Atrapaste: ' + ITEMS[id].name + '!'); showFishUi('¡Atrapaste: ' + ITEMS[id].name + '!'); f.phase = 'end'; f.t = 1.1;
}
function drawFishFx() {
  const f = fishing; if (!f) return;
  const hx = P.x + 8, hy = P.y - 18, bx = P.x + 46, by = P.y - 4 + Math.round(Math.sin(f.bt * 3) * 1.5) + (f.phase === 'qte' ? Math.round(Math.sin(f.bt * 22) * 2) : 0);
  for (let i = 0; i <= 14; i++) { const t = i / 14; rect(Math.round(hx + (bx - hx) * t), Math.round(hy + (by - hy) * t + Math.sin(t * Math.PI) * 8), 1, 1, '#e8e8f0'); }
  rect(bx - 1, by - 2, 3, 3, '#e8463b'); rect(bx - 1, by, 3, 1, '#fff'); rect(Math.round(P.x + 4), Math.round(P.y - 20), 14, 1, '#8b5a2b');
  ringPts(bx, by + 2, 5 + (f.bt * 6 % 6), '#bfe8ff', .4, 1);
  if (f.phase === 'qte') drawText('!', bx, by - 16, 2, '#ff3b30');
}
function drawBeachLane() { ctx.globalAlpha = .6; rect(1500, 596, 100, 90, '#d9c48a'); ctx.globalAlpha = 1; const r = mulberry32(77); for (let i = 0; i < 8; i++) rect(1504 + r() * 90, 600 + r() * 80, 2, 1, '#bfa86a'); }
function drawBossBars() {
  const defs = [['boss', '#e8463b', '#4a1414'], ['titan', '#ff7a1a', '#4a2210'], ['kraken', '#3a9bff', '#10284a'], ['yeti', '#bfe8ff', '#1a2e3a'], ['sphinx', '#e8c060', '#3a2e10']];
  for (const d of defs) { const b = boars.find(e => e.type === d[0] && !e.dying); if (!b) continue; ctx.fillStyle = '#0e0a08'; ctx.fillRect(48, 6, 144, 9); ctx.fillStyle = d[2]; ctx.fillRect(50, 8, 140, 5); ctx.fillStyle = d[1]; ctx.fillRect(50, 8, Math.round(140 * clamp(b.hp / b.max, 0, 1)), 5); if (d[0] === 'kraken') { ctx.fillStyle = '#0e0a08'; ctx.fillRect(120, 8, 1, 5); } break; }
}
function syncLibDoor() { for (const g of LIBGAP) g.r = wizDead ? .5 : 11; }
function drawMapV12(g, k) {
  const R = (x, y, w, h) => g.fillRect(Math.round(x * k), Math.round(y * k), Math.max(1, Math.round(w * k)), Math.max(1, Math.round(h * k)));
  if (curZone === 'beach') { for (let y = 0; y < 640; y += 4) { g.fillStyle = '#2a86c4'; R(seaX(y), y, 640 - seaX(y), 4); } g.fillStyle = '#8b5a2b'; R(330, 298, 210, 38); g.fillStyle = '#c23a2e'; R(272, 282, 40, 24);  }
  if (curZone === 'forest') { g.fillStyle = thornBurned ? '#e3cf94' : '#4a6a2a'; R(1514, 596, 12, 92); }
  if (curZone === 'forest') { g.fillStyle = '#ffffff'; R(RIT.forest.x - 52, RIT.forest.y - 34, 104, 68); g.fillStyle = ritualOn ? '#4fd8ff' : '#b07aff'; R(RIT.forest.x - 46, RIT.forest.y - 28, 92, 56); g.fillStyle = '#120c1a'; R(RIT.forest.x - 28, RIT.forest.y - 17, 56, 34); g.fillStyle = ritualOn ? '#4fd8ff' : '#b07aff'; R(RIT.forest.x - 6, RIT.forest.y - 14, 12, 28); R(RIT.forest.x - 18, RIT.forest.y - 5, 36, 10); }
  if (curZone === 'rasgadura') {
    g.fillStyle = '#dcae62'; R(RAS.A1, 0, RAS.W - RAS.A1, RAS.H);
    g.fillStyle = '#9fd8ee'; for (const l of RAS.lakes) R(l.x - l.rx, l.y - l.ry, l.rx * 2, l.ry * 2);
    g.fillStyle = '#2a86c4'; R(RAS.oasis.x - RAS.oasis.rx, RAS.oasis.y - RAS.oasis.ry, RAS.oasis.rx * 2, RAS.oasis.ry * 2);
    g.fillStyle = '#07050c'; R(RAS.A0, 0, RAS.A1 - RAS.A0, RAS.H);
    g.fillStyle = '#8a5a2b'; R(RAS.A0 - 4, RAS.BY0, RAS.A1 - RAS.A0 + 8, RAS.BY1 - RAS.BY0);
    g.fillStyle = '#4fd8ff'; R(RIT.ras.x - 10, RIT.ras.y - 7, 20, 14);
    g.fillStyle = '#ffffff'; R(RAS.igloo.x - 22, RAS.igloo.y - 22, 44, 30); g.fillStyle = '#1a2a3a'; R(RAS.igloo.x - 8, RAS.igloo.y - 8, 16, 16);
    g.fillStyle = '#9a7a44'; R(RAS.ruins.x - 26, RAS.ruins.y - 30, 52, 36); g.fillStyle = '#1b130a'; R(RAS.ruins.x - 12, RAS.ruins.y - 22, 24, 24);
  }
}

/* =====================================================================
   v1.2 · La Rasgadura, Ritual de Sacrificio, Ruinas del Oasis, El Iglú, Esfinge y Yeti
   ===================================================================== */
Object.assign(ET, {
  scorp: { hp: 60, r: 6, xp: [20, 30], gold: [10, 15], dmg: 15 },
  illus: { hp: 1, r: 6, xp: [0, 0], gold: [0, 0], dmg: 15 },
  swolf: { hp: 70, r: 6, xp: [20, 30], gold: [10, 15], dmg: 15 },
  mummy: { hp: 80, r: 7, xp: [30, 40], gold: [15, 20], dmg: 25 },
  selem: { hp: 60, r: 6, xp: [25, 35], gold: [10, 15], dmg: 18 },
  sgolem: { hp: 200, r: 11, xp: [80, 100], gold: [50, 60], dmg: 30 },
  sphinx: { hp: 1200, r: 18, xp: [800, 800], gold: [400, 400], dmg: 30 },
  izombie: { hp: 100, r: 7, xp: [30, 40], gold: [15, 20], dmg: 30 },
  ielem: { hp: 60, r: 6, xp: [25, 35], gold: [10, 15], dmg: 12 },
  igolem: { hp: 220, r: 11, xp: [80, 100], gold: [50, 60], dmg: 30 },
  yeti: { hp: 1200, r: 16, xp: [800, 800], gold: [400, 400], dmg: 20 }
});
ZN.rasgadura = 'La Rasgadura'; ZT.rasgadura = 'cave';
BEAST.push(
  { k: 'scorp', n: 'Escorpión de Arena', lore: 'Se entierra bajo las dunas y emerge de golpe. Su aguijón inyecta un veneno abrasador.' },
  { k: 'illus', n: 'Ilusión de Escorpión', lore: 'Un espejismo con forma de escorpión nacido del calor del desierto. Es frágil: cae de un solo golpe y no deja nada tras de sí.' },
  { k: 'swolf', n: 'Lobo de Nieve', lore: 'Caza en manadas por la tundra helada. Sus mordiscos pueden desgarrar la carne y provocar hemorragias.' },
  { k: 'mummy', n: 'Momia', lore: 'Guardiana vendada de las Ruinas del Oasis. Cuando cae se desmorona... pero no por mucho tiempo.' },
  { k: 'selem', n: 'Elemental de Arena', lore: 'Un torbellino con voluntad propia. Se mantiene a distancia y arrastra a sus presas hasta estrellarlas contra la pared.' },
  { k: 'sgolem', n: 'Gólem de Arena', lore: 'Élite de las ruinas, tallado en arenisca. Golpea con fuerza y hace temblar el suelo con una onda de choque.' },
  { k: 'sphinx', n: 'Esfinge', lore: 'Inmóvil guardiana de las Ruinas del Oasis. Sus ojos barren la sala con rayos de luz y la arena obedece sus órdenes.', loot: 'Sabiduría de Esfinge (mejora permanente)' },
  { k: 'izombie', n: 'Zombie de Hielo', lore: 'Un caminante congelado en vida. Al caer deja un charco de hielo en el que es fácil resbalar.' },
  { k: 'ielem', n: 'Elemental de Hielo', lore: 'Espíritu de escarcha que dispara proyectiles helados. Su toque deja a sus víctimas congeladas.' },
  { k: 'igolem', n: 'Gólem de Hielo', lore: 'Élite del Iglú. Su onda de choque congela a quien alcanza.' },
  { k: 'yeti', n: 'Yeti', lore: 'Señor de la nieve. Su rugido congela y su pelaje parece impenetrable al frío.', loot: 'Pelaje de Yeti (mejora permanente)' }
);
UPG_DEF.fur = { icon: 'sfur', name: 'Pelaje de Yeti', desc: '+2 DEF permanente e inmunidad al estado Congelado. No se puede vender.', hint: 'Lo guarda el jefe de una mazmorra helada.' };
UPG_DEF.wis = { icon: 'swis', name: 'Sabiduría de Esfinge', desc: '+10% de EXP dropeada por los enemigos. No se puede vender.', hint: 'Lo guarda el jefe de unas ruinas junto a un oasis.' };
ICON.sfur = '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#e8f2fa"><rect x="2" y="3" width="8" height="7"/><rect x="1" y="5" width="10" height="4"/><rect x="3" y="2" width="2" height="1"/><rect x="7" y="2" width="2" height="1"/><rect x="4" y="10" width="1" height="1"/><rect x="7" y="10" width="1" height="1"/></g><g fill="#a8c8e4"><rect x="2" y="8" width="8" height="2"/><rect x="1" y="7" width="1" height="2"/><rect x="10" y="7" width="1" height="2"/></g><g fill="#7fb0d6"><rect x="4" y="4" width="1" height="3"/><rect x="7" y="5" width="1" height="3"/></g></svg>';
ICON.swis = '<svg viewBox="0 0 12 12" shape-rendering="crispEdges"><g fill="#d9a63a"><rect x="1" y="5" width="10" height="2"/><rect x="2" y="4" width="8" height="1"/><rect x="2" y="7" width="8" height="1"/><rect x="3" y="3" width="6" height="1"/><rect x="3" y="8" width="6" height="1"/></g><rect x="4" y="4" width="4" height="4" fill="#fff3c0"/><rect x="5" y="5" width="2" height="2" fill="#2a6ab0"/><rect x="5" y="9" width="2" height="2" fill="#d9a63a"/></svg>';

/* ---- Icono de Congelamiento en el HUD ---- */
const frzEl = document.createElement('div'); frzEl.id = 'freeze'; frzEl.className = 'pbadge';
frzEl.innerHTML = '<svg viewBox="0 0 9 9" shape-rendering="crispEdges"><g fill="#bff3ff"><rect x="4" y="0" width="1" height="9"/><rect x="0" y="4" width="9" height="1"/><rect x="1" y="1" width="1" height="1"/><rect x="2" y="2" width="1" height="1"/><rect x="6" y="6" width="1" height="1"/><rect x="7" y="7" width="1" height="1"/><rect x="7" y="1" width="1" height="1"/><rect x="6" y="2" width="1" height="1"/><rect x="2" y="6" width="1" height="1"/><rect x="1" y="7" width="1" height="1"/></g><rect x="4" y="4" width="1" height="1" fill="#ffffff"/></svg><span></span>';
$('statusCol').appendChild(frzEl);
function updateFreezeHud() { const on = P.freezeT > 0; frzEl.classList.toggle('on', on); if (on) { const t = String(Math.ceil(P.freezeT)); if (frzEl.lastChild.textContent !== t) frzEl.lastChild.textContent = t; } }

/* ---- Estados del jugador ---- */
function applyFreeze(sec) {
  if (P.dead || upg.fur === 2) return;
  if (!(P.freezeT > 0)) { toast('¡Congelado!'); sfx('break'); }
  P.freezeT = Math.max(P.freezeT || 0, sec);
}
function startSlip() {
  if (P.dead || P.slipT > 0 || P.slipCd > 0 || P.dashT > 0 || P.mount) return;
  P.slipT = 1; const sp = Math.hypot(P.vx, P.vy);
  if (sp < 55) { P.vx = Math.cos(P.ang) * 60; P.vy = Math.sin(P.ang) * 60; }
  toast('¡Resbalas!'); sfx('dash');
}
function inSandPit(x, y) { for (const q of sandPits) if (q.grow > .5 && Math.hypot(x - q.x, y - q.y) < q.r) return true; return false; }
function resetV12() {
  ritualOn = false; ritualGlow = 0; ritualPick = false; sphinxDead = false; yetiDead = false;
  icePuds = []; sandWhirls = []; sandPits = []; iceBolts = []; fxRings = []; sphBeams = null;
  P.freezeT = 0; P.slipT = 0; P.slipCd = 0; P.dragT = 0; P.dragA = 0;
}
function resetZoneV12() { icePuds = []; sandWhirls = []; sandPits = []; iceBolts = []; fxRings = []; sphBeams = null; P.dragT = 0; P.slipT = 0; P.freezeT = 0; }

/* ---- Losetas ---- */
function makeSnowTile(seed) { const r = mulberry32(seed); return mk(32, 32, g => { px(g, 0, 0, 32, 32, '#e6eef7'); for (let i = 0; i < 28; i++) px(g, (r() * 32) | 0, (r() * 32) | 0, 1, 1, r() < .5 ? '#cfdcec' : '#ffffff'); for (let i = 0; i < 3; i++) px(g, (r() * 28) | 0, (r() * 30) | 0, 3, 1, '#bccee2'); }); }
function makeDesertTile(seed) { const r = mulberry32(seed); return mk(32, 32, g => { px(g, 0, 0, 32, 32, '#dcae62'); for (let i = 0; i < 26; i++) px(g, (r() * 32) | 0, (r() * 32) | 0, 1, 1, r() < .5 ? '#c99448' : '#ebc27a'); for (let i = 0; i < 3; i++) px(g, (r() * 27) | 0, (r() * 30) | 0, 4, 1, '#bd8a42'); }); }
const snowTiles = [makeSnowTile(51), makeSnowTile(52), makeSnowTile(53)], desertTiles = [makeDesertTile(61), makeDesertTile(62), makeDesertTile(63)];
function makeKindBG(c) {
  return mk(240, 240, g => {
    const r = mulberry32(c.seed);
    px(g, 0, 0, 240, 240, c.bg); px(g, 20, 40, 200, 180, c.floor);
    for (let y = 40, k = 0; y < 220; y += 20, k++) { px(g, 20, y, 200, 1, c.line); for (let x = 20 + (k % 2) * 20; x < 220; x += 40) px(g, x, y, 1, 20, c.line); }
    for (let i = 0; i < 46; i++) px(g, 22 + ((r() * 194) | 0), 42 + ((r() * 176) | 0), 2, 1, c.speck);
    px(g, 0, 0, 240, 40, c.wall); px(g, 0, 40, 20, 200, c.wall2); px(g, 220, 40, 20, 200, c.wall2); px(g, 0, 220, 240, 20, c.wall);
    for (let y = 6, k = 0; y < 40; y += 8, k++) { px(g, 0, y, 240, 1, c.wline); for (let x = (k % 2) * 12; x < 240; x += 24) px(g, x, y, 1, 8, c.wline); }
    for (let y = 226, k = 0; y < 240; y += 8, k++) { px(g, 0, y, 240, 1, c.wline); for (let x = (k % 2) * 12; x < 240; x += 24) px(g, x, y, 1, 8, c.wline); }
    for (let x = 4; x < 20; x += 8) { px(g, x, 40, 1, 180, c.wline); px(g, 220 + x, 40, 1, 180, c.wline); }
    px(g, 0, 40, 240, 3, c.line); px(g, 20, 218, 200, 2, c.line);
    px(g, 104, 10, 32, 32, c.hole); px(g, 106, 12, 28, 30, c.hole2); px(g, 104, 8, 32, 3, c.edge);
    px(g, 104, 220, 32, 20, c.hole); px(g, 106, 222, 28, 18, c.hole2); px(g, 104, 218, 32, 3, c.edge);
    g.globalAlpha = .18; px(g, 20, 43, 200, 8, '#000'); px(g, 20, 43, 8, 175, '#000'); px(g, 212, 43, 8, 175, '#000'); px(g, 20, 210, 200, 8, '#000'); g.globalAlpha = 1;
  });
}
const KBG = {
  desert: makeKindBG({ seed: 701, bg: '#2a1f12', floor: '#c79a58', line: '#a9803f', speck: '#d8ae6c', wall: '#8a6a3a', wall2: '#7a5c32', wline: '#5e4426', hole: '#1b130a', hole2: '#2a1f12', edge: '#b88e4c' }),
  snow: makeKindBG({ seed: 702, bg: '#16222c', floor: '#c5d8e8', line: '#9db8d0', speck: '#e6f2fb', wall: '#6f8fae', wall2: '#5f7f9e', wline: '#46627c', hole: '#0f1a24', hole2: '#16222c', edge: '#9fc4e0' })
};

/* ---- Dibujo de decorado ---- */
function drawPine(t) {
  const x = Math.round(t.x), y = Math.round(t.y), W = [22, 18, 14, 10, 6];
  rect(x - 2, y - 7, 4, 8, '#4a3624');
  for (let i = 0; i < 5; i++) { const w = W[i], yy = y - 9 - i * 8; rect(x - w / 2, yy, w, 8, i % 2 ? '#2f5f55' : '#28524a'); rect(x - w / 2, yy, w, 2, '#eef5fb'); rect(x - w / 2 + 1, yy + 2, Math.max(2, (w / 3) | 0), 2, '#cfe3f0'); }
  rect(x - 1, y - 50, 2, 3, '#eef5fb');
}
function drawCactus(t) {
  const x = Math.round(t.x), y = Math.round(t.y), G = '#3f8a3a', GD = '#2d6a2c', GL = '#63b055';
  rect(x - 3, y - 20, 6, 21, G); rect(x - 3, y - 20, 2, 21, GL); rect(x + 1, y - 20, 2, 21, GD); rect(x - 2, y - 22, 4, 2, G);
  rect(x - 9, y - 14, 3, 7, G); rect(x - 9, y - 7, 7, 3, G); rect(x + 6, y - 17, 3, 8, G); rect(x + 2, y - 10, 7, 3, G);
  rect(x - 1, y - 18, 1, 1, '#f4e9c0'); rect(x + 1, y - 10, 1, 1, '#f4e9c0'); rect(x - 8, y - 12, 1, 1, '#f4e9c0'); rect(x - 4, y, 8, 2, '#b98a46');
}
function drawIgloo(t) {
  const x = Math.round(t.x), y = Math.round(t.y);
  ctx.fillStyle = '#f2f8fd'; ctx.beginPath(); ctx.ellipse(x, y - 4, 30, 26, 0, Math.PI, TAU); ctx.fill();
  rect(x - 30, y - 6, 60, 10, '#f2f8fd'); rect(x - 30, y + 2, 60, 3, '#b8cfe2');
  for (let k = 0; k < 4; k++) { const yy = y - 8 - k * 6, w = Math.round(30 * Math.sqrt(Math.max(0, 1 - ((yy + 4 - (y - 4)) / 26) * ((yy + 4 - (y - 4)) / 26)))); rect(x - w, yy, w * 2, 1, '#b8cfe2'); for (let j = -w + 6 + (k % 2) * 6; j < w - 3; j += 12) rect(x + j, yy - 5, 1, 5, '#b8cfe2'); }
  rect(x - 12, y - 24, 8, 3, '#ffffff'); rect(x - 9, y - 12, 18, 14, '#1a2a3a'); rect(x - 7, y - 16, 14, 5, '#1a2a3a'); rect(x - 9, y - 12, 18, 2, '#b8cfe2');
  rect(x - 5, y - 4, 10, 6, '#0e1824');
}
function drawOasisRuins(t) {
  const x = Math.round(t.x), y = Math.round(t.y), S = '#c9a468', SL = '#e0c188', SD = '#9a7a44';
  rect(x - 28, y - 3, 56, 6, SD); rect(x - 24, y - 30, 10, 28, S); rect(x - 24, y - 30, 3, 28, SL); rect(x + 14, y - 26, 10, 24, S); rect(x + 21, y - 26, 3, 24, SD);
  rect(x - 24, y - 35, 48, 6, S); rect(x - 24, y - 35, 48, 2, SL); rect(x - 14, y - 29, 28, 27, '#1b130a'); rect(x - 14, y - 29, 28, 3, '#3a2a14');
  rect(x - 5, y - 40, 10, 5, S); rect(x - 4, y - 40, 8, 1, SL); rect(x - 22, y - 22, 2, 2, SD); rect(x - 22, y - 16, 2, 2, SD); rect(x + 18, y - 20, 2, 2, SD); rect(x - 29, y - 1, 8, 3, '#ebd49a'); rect(x + 22, y - 1, 9, 3, '#ebd49a');
}
function drawSandPillar(t) { const x = Math.round(t.x), y = Math.round(t.y); rect(x - 7, y - 3, 14, 5, '#a9803f'); rect(x - 5, y - 22, 10, 20, '#d8ae6c'); rect(x - 5, y - 22, 3, 20, '#ecc784'); rect(x + 2, y - 22, 3, 20, '#b88e4c'); rect(x - 7, y - 27, 14, 5, '#c79a58'); rect(x - 7, y - 27, 14, 2, '#ecc784'); }
function drawIceBlock(t) { const x = Math.round(t.x), y = Math.round(t.y); rect(x - 8, y - 2, 16, 4, '#6f8fae'); rect(x - 7, y - 20, 14, 19, '#a8d0ec'); rect(x - 7, y - 20, 4, 19, '#d4ecfa'); rect(x + 3, y - 20, 4, 19, '#7fb0d6'); rect(x - 5, y - 25, 10, 5, '#bfe0f4'); rect(x - 1, y - 16, 1, 8, '#eaf7ff'); }
function drawKindCorpse(x, y) {
  x = Math.round(x); y = Math.round(y);
  const desert = dun.kind === 'desert';
  ctx.globalAlpha = .3; rect(x - 22, y - 2, 44, 4, '#000'); ctx.globalAlpha = 1;
  if (desert) { rect(x - 24, y - 12, 48, 12, '#a07a3c'); rect(x - 20, y - 18, 22, 8, '#c79a58'); rect(x + 6, y - 15, 14, 6, '#d8ae6c'); rect(x - 10, y - 8, 4, 4, '#e8c040'); rect(x + 12, y - 8, 4, 4, '#2a5ab0'); }
  else { rect(x - 22, y - 10, 44, 10, '#d4e2ee'); rect(x - 18, y - 16, 36, 8, '#eef4fa'); rect(x - 8, y - 20, 16, 6, '#b4c8dc'); rect(x - 14, y - 8, 28, 2, '#9ab4cc'); }
}
function drawKindDeco() {
  ctx.drawImage(KBG[dun.kind], 0, 0);
  const warm = dun.kind === 'desert';
  for (const tx of [34, 206]) {
    const f = Math.floor(gt * 8) & 1;
    ctx.globalAlpha = .1 + .05 * Math.sin(gt * 9); circ(ctx, tx, 54, 26, warm ? '#ff9a3d' : '#7fd0ff'); ctx.globalAlpha = 1;
    rect(tx - 1, 58, 3, 8, '#5a3a22'); rect(tx - 3, 54, 7, 4, '#3a2415');
    rect(tx - 2, 46 - f, 5, 8 + f, warm ? '#ff7a1a' : '#4fb0ff'); rect(tx - 1, 48 - f, 3, 5 + f, warm ? '#ffd23f' : '#d8f4ff');
  }
  if (dun.doorOn) {
    ctx.globalAlpha = .18 + .08 * Math.sin(gt * 5); circ(ctx, 120, 30, 22, '#7dff7a'); ctx.globalAlpha = 1;
    rect(106, 14, 28, 28, '#0b0d12'); rect(108, 16, 24, 8, '#1a2a1c');
    for (let i = 0; i < 4; i++) rect(108 + i * 2, 24 + i * 4, 24 - i * 4, 3, ['#565c68', '#6a7180', '#7f8798', '#9aa3b5'][3 - i]);
    rect(104, 12, 32, 2, '#7dff7a');
  }
  if (dun.stairsOn) drawStairs(196, 200);
  if (dun.corpse) drawKindCorpse(dun.corpse.x, dun.corpse.y);
}

/* ---- Ritual ---- */
function drawRitualAt(x, y, k) {
  k = k || 1;
  const on = ritualOn || ritualGlow > 0, p = .5 + .5 * Math.sin(gt * 3), cx = Math.round(x), cy = Math.round(y), W = 19 * k, H = 12 * k;
  if (cx < cam.x - 40 * k || cx > cam.x + V + 40 * k || cy < cam.y - 40 * k || cy > cam.y + V + 40 * k) return;
  const col = on ? '#4fd8ff' : '#4a3a5e', col2 = on ? '#bff3ff' : '#2a1e38';
  if (on) { ctx.globalAlpha = .14 + .1 * p; ctx.fillStyle = '#4fd8ff'; ctx.beginPath(); ctx.ellipse(cx, cy, W * 1.37, H * 1.33, 0, 0, TAU); ctx.fill(); ctx.globalAlpha = 1; }
  else if (k > 1) { ctx.globalAlpha = .1 + .06 * p; ctx.fillStyle = '#8a5ac0'; ctx.beginPath(); ctx.ellipse(cx, cy, W * 1.3, H * 1.3, 0, 0, TAU); ctx.fill(); ctx.globalAlpha = 1; }
  ctx.fillStyle = '#120c1a'; ctx.beginPath(); ctx.ellipse(cx, cy, W, H, 0, 0, TAU); ctx.fill();
  const n = Math.round(72 * k);
  for (let i = 0; i < n; i++) { const a = i / n * TAU; rect(cx + Math.cos(a) * W, cy + Math.sin(a) * H, 1, 1, col); rect(cx + Math.cos(a) * W * .63, cy + Math.sin(a) * H * .63, 1, 1, col); if (k > 1) rect(cx + Math.cos(a) * W * 1.04, cy + Math.sin(a) * H * 1.04, 1, 1, col); }
  for (let i = 0; i < 6; i++) { const a = i / 6 * TAU + (on ? gt * .8 : 0); rect(cx + Math.cos(a) * W * .82 - 1, cy + Math.sin(a) * H * .81 - 1, 2, 2, col2); }
  rect(cx - 1, cy - 5 * k, 2, 10 * k, col); rect(cx - 5 * k, cy - 1, 10 * k, 2, col); if (on) rect(cx - 1, cy - 1, 2, 2, '#ffffff');
  if (on && Math.random() < .2) parts.push({ x: cx + rand(-14, 14) * k, y: cy + rand(-6, 6) * k, vx: 0, vy: -18, life: .7, max: .7, c: '#bff3ff', s: 1, g: 0 });
}
function ritualFail(msg) { ritualGlow = 0; toast(msg); sfx('deny'); }
function stepRitual(which) {
  if (P.dead || fx.phase || paused) return;
  if (ritualOn) {
    sfx('teleport'); spark(P.x, P.y - 8, 14, '#4fd8ff', 100, 0, TAU);
    fadeTo(() => { if (which === 'forest') enterZone('rasgadura', RIT.ras.x, RIT.ras.y, { spawn: true }); else enterZone('forest', RIT.forest.x, RIT.forest.y); });
    return;
  }
  if (which !== 'forest') return;
  ritualGlow = 1; sfx('rune');
  openDialog('Ritual', ['Debes sacrificar algo valioso para acceder a La Rasgadura'], () => { ritualPick = true; openInventory(); invMsg = 'Elige qué sacrificar'; renderInv(); });
}
function ritualSacrifice(i) {
  const s = inv[i]; if (!s) return;
  const ok = (ITEMS[s.id].buy || 0) >= 500 || sellPrice(s.id) >= 250;
  ritualPick = false; closeInv();
  if (!ok) { ritualFail('Este objeto no es lo suficientemente valioso'); return; }
  s.n--; if (s.n <= 0) inv[i] = null; refreshQuick();
  ritualOn = true; ritualGlow = 0; sfx('teleport');
  fadeTo(() => enterZone('rasgadura', RIT.ras.x, RIT.ras.y, { spawn: true }));
}

/* ---- Mapa de La Rasgadura ---- */
function inLake(x, y) { for (const l of RAS.lakes) { const dx = (x - l.x) / l.rx, dy = (y - l.y) / l.ry; if (dx * dx + dy * dy < 1) return true; } return false; }
function inOasis(x, y, pad) { const o = RAS.oasis, dx = (x - o.x) / (o.rx + pad), dy = (y - o.y) / (o.ry + pad); return dx * dx + dy * dy < 1; }
function wallLine(x0, y0, x1, y1, r) { const n = Math.max(1, Math.ceil(Math.hypot(x1 - x0, y1 - y0) / 7)); for (let i = 0; i <= n; i++) addObs(x0 + (x1 - x0) * i / n, y0 + (y1 - y0) * i / n, { r: r || 5, struct: true, noDraw: true }); }
function getRas() { if (!MAPS.ras) buildRasgadura(); return MAPS.ras; }
function buildRasgadura() {
  const m = newMap(RAS.W, RAS.H, [18, RAS.W - 18, 46, RAS.H - 12], snowTiles); m.tileFn = tx => (tx * 32 + 16 < 600 ? snowTiles : desertTiles); MAPS.ras = m; useMap(m);
  const r = mulberry32(120609), A0 = RAS.A0, A1 = RAS.A1, B0 = RAS.BY0, B1 = RAS.BY1;
  const T0 = RAS.TY0, T1 = RAS.TY1;
  wallLine(A0 + 6, 46, A0 + 6, T0 - 3); wallLine(A0 + 6, T1 + 7, A0 + 6, B0 - 3); wallLine(A0 + 6, B1 + 7, A0 + 6, RAS.H - 12);
  wallLine(A1 - 6, 46, A1 - 6, T0 - 3); wallLine(A1 - 6, T1 + 7, A1 - 6, B0 - 3); wallLine(A1 - 6, B1 + 7, A1 - 6, RAS.H - 12);
  wallLine(A0 + 6, B0 - 3, A1 - 6, B0 - 3); wallLine(A0 + 6, B1 + 7, A1 - 6, B1 + 7);
  wallLine(A0 + 6, T0 - 3, A1 - 6, T0 - 3); wallLine(A0 + 6, T1 + 7, A1 - 6, T1 + 7);
  for (const fx of [572, 586, 600, 614, 628]) for (const fy of [80, 90, 98]) addObs(fx, fy, { r: 9, struct: true, noDraw: true });
  addObs(600, 104, { draw: drawFortress, r: 1, struct: true, sw: 90 });
  m.inter.push({ id: 'fortress', x: 600, y: 88, r: 62, fn: () => { toast('Próximamente...'); sfx('rune'); } });
  const ig = RAS.igloo, ru = RAS.ruins, o = RAS.oasis;
  const keepClear = (x, y) => (Math.abs(x - 600) < 210 && ((y > B0 - 45 && y < B1 + 45) || y < T1 + 45)) || Math.hypot(x - ig.x, y - ig.y) < 52 || Math.hypot(x - ru.x, y - ru.y) < 62 || inOasis(x, y, 22);
  for (let n = 0, t = 0; n < 70 && t < 3000; t++) { const x = 40 + r() * (A0 - 70), y = 70 + r() * (RAS.H - 100); if (keepClear(x, y) || inLake(x, y) || treeNear(x, y, 36)) continue; addObs(x, y, { draw: drawPine, r: 4, struct: true, sw: 18 }); n++; }
  for (let n = 0, t = 0; n < 16 && t < 3000; t++) { const x = A1 + 40 + r() * (RAS.W - A1 - 80), y = 70 + r() * (RAS.H - 100); if (keepClear(x, y) || treeNear(x, y, 44)) continue; addObs(x, y, { draw: drawPalm, r: 5, struct: true, sw: 14 }); n++; }
  for (let n = 0, t = 0; n < 30 && t < 3000; t++) { const x = A1 + 40 + r() * (RAS.W - A1 - 80), y = 70 + r() * (RAS.H - 100); if (keepClear(x, y) || treeNear(x, y, 36)) continue; addObs(x, y, { draw: drawCactus, r: 4, struct: true, sw: 12 }); n++; }
  for (let yy = o.y - o.ry; yy <= o.y + o.ry; yy += 12) for (let xx = o.x - o.rx; xx <= o.x + o.rx; xx += 12) { const dx = (xx - o.x) / o.rx, dy = (yy - o.y) / o.ry; if (dx * dx + dy * dy < 1.05) addObs(xx, yy, { r: 7, struct: true, noDraw: true }); }
  for (const p of [[-72, -20], [72, -30], [-44, 44], [58, 46], [4, -52]]) addObs(o.x + p[0], o.y + p[1], { draw: drawPalm, r: 5, struct: true, sw: 14 });
  addObs(ig.x, ig.y, { draw: drawIgloo, r: 16, struct: true, sw: 56 }); addObs(ig.x - 22, ig.y, { r: 9, struct: true, noDraw: true }); addObs(ig.x + 22, ig.y, { r: 9, struct: true, noDraw: true });
  m.inter.push({ id: 'igloo', x: ig.x, y: ig.y + 20, r: 26, fn: () => askKind('snow') });
  addObs(ru.x, ru.y, { draw: drawOasisRuins, r: 14, struct: true, sw: 52 }); addObs(ru.x - 22, ru.y, { r: 9, struct: true, noDraw: true }); addObs(ru.x + 22, ru.y, { r: 9, struct: true, noDraw: true });
  m.inter.push({ id: 'oasisRuins', x: ru.x, y: ru.y + 18, r: 26, fn: () => askKind('desert') });
  m.touch.push({ id: 'ritualR', x: RIT.ras.x, y: RIT.ras.y, r: 14, armed: true, noDash: true, fn: () => stepRitual('ras') });
  m.deco = [];
  for (let i = 0; i < 90; i++) { const x = 30 + r() * (A0 - 60), y = 60 + r() * (RAS.H - 90); if (!inLake(x, y)) m.deco.push({ x, y, k: 0 }); }
  for (let i = 0; i < 110; i++) { const x = A1 + 30 + r() * (RAS.W - A1 - 60), y = 60 + r() * (RAS.H - 90); if (!inOasis(x, y, 4)) m.deco.push({ x, y, k: 1 }); }
  m.floor.push({ pre: true, x: 0, y: 0, draw: drawRasFloor });
  return m;
}
function drawFortress(t) {
  const x = Math.round(t.x), y = Math.round(t.y), K = '#0d0a14', K2 = '#1a1424', K3 = '#2a2038', R = '#ff2e3a', RD = '#a0121e', B = '#4fb0ff', f = Math.floor(gt * 4) & 1, p = .5 + .5 * Math.sin(gt * 3);
  ctx.globalAlpha = .12 + .08 * p; circ(ctx, x, y - 34, 52, '#7a2cff'); ctx.globalAlpha = 1;
  rect(x - 44, y - 4, 88, 6, '#05040a');
  rect(x - 40, y - 34, 80, 32, K); rect(x - 40, y - 34, 80, 3, K3); rect(x - 40, y - 4, 80, 2, K2);
  for (let i = 0; i < 9; i++) { rect(x - 40 + i * 10, y - 38, 6, 5, K); rect(x - 40 + i * 10, y - 38, 6, 1, K3); }
  for (const dx of [-46, 34]) { rect(x + dx, y - 62, 12, 60, K); rect(x + dx, y - 62, 3, 60, K3); rect(x + dx - 2, y - 66, 16, 6, K2); rect(x + dx + 4, y - 80, 4, 16, K); rect(x + dx + 5, y - 90, 2, 12, K2); rect(x + dx + 3, y - 66, 6, 2, R); rect(x + dx + 4, y - 54, 4, 6, B); rect(x + dx + 4, y - 36, 4, 6, R); }
  rect(x - 14, y - 68, 28, 36, K); rect(x - 14, y - 68, 28, 3, K3); rect(x - 18, y - 72, 36, 6, K2); rect(x - 4, y - 96, 8, 26, K); rect(x - 2, y - 108, 4, 14, K2); rect(x - 1, y - 112, 2, 6, R);
  rect(x - 8, y - 62, 4, 8, f ? R : RD); rect(x + 4, y - 62, 4, 8, f ? RD : R); rect(x - 2, y - 50, 4, 6, B);
  rect(x - 12, y - 28, 24, 26, '#000000'); rect(x - 10, y - 30, 20, 4, '#000000'); rect(x - 9, y - 26, 18, 24, f ? '#3a0a12' : '#2a0810'); rect(x - 1, y - 26, 2, 24, R);
  rect(x - 12, y - 30, 24, 2, RD); rect(x - 13, y - 28, 1, 26, B); rect(x + 12, y - 28, 1, 26, B);
  for (const dx of [-32, -22, 22, 32]) { rect(x + dx - 1, y - 24, 3, 8, f ? B : '#2a6ab0'); rect(x + dx - 1, y - 14, 3, 3, R); }
  for (let i = 0; i < 6; i++) rect(x - 36 + i * 14, y - 12, 6, 1, i % 2 ? RD : '#2a6ab0');
}
function drawRasFloor() {
  const cx = Math.round(cam.x), cy = Math.round(cam.y), A0 = RAS.A0, A1 = RAS.A1, B0 = RAS.BY0, B1 = RAS.BY1, ell = (x, y, rx, ry, c) => { ctx.fillStyle = c; ctx.beginPath(); ctx.ellipse(x, y, rx, ry, 0, 0, TAU); ctx.fill(); };
  for (const d of curMap.deco) { if (d.x < cx - 8 || d.x > cx + V + 8 || d.y < cy - 8 || d.y > cy + V + 8) continue; if (d.k === 0) { rect(d.x, d.y, 5, 1, '#cfdcec'); rect(d.x + 1, d.y - 1, 3, 1, '#ffffff'); } else { rect(d.x, d.y, 7, 1, '#c99448'); rect(d.x + 1, d.y - 1, 4, 1, '#ebc27a'); } }
  for (const l of RAS.lakes) {
    if (l.x + l.rx < cx - 4 || l.x - l.rx > cx + V + 4 || l.y + l.ry < cy - 4 || l.y - l.ry > cy + V + 4) continue;
    ell(l.x, l.y, l.rx + 2, l.ry + 2, '#7fb6d6'); ell(l.x, l.y, l.rx, l.ry, '#a9dcf0'); ell(l.x - l.rx * .2, l.y - l.ry * .25, l.rx * .55, l.ry * .4, '#d4f0fa');
    const rr = mulberry32((l.x * 7 + l.y) | 0); for (let i = 0; i < 6; i++) rect(l.x + (rr() - .5) * l.rx * 1.4, l.y + (rr() - .5) * l.ry * 1.4, 5 + ((rr() * 6) | 0), 1, '#f5fcff');
  }
  { const o = RAS.oasis; if (!(o.x + o.rx < cx || o.x - o.rx > cx + V || o.y + o.ry < cy || o.y - o.ry > cy + V)) {
    ell(o.x, o.y, o.rx + 5, o.ry + 4, '#9fcf6a'); ell(o.x, o.y, o.rx + 2, o.ry + 1, '#e6cf8c'); ell(o.x, o.y, o.rx, o.ry, '#2a86c4'); ell(o.x - 8, o.y - 6, o.rx * .6, o.ry * .45, '#4fa8e0');
    for (let i = 0; i < 6; i++) rect(o.x - 36 + i * 13 + Math.round(Math.sin(gt * 1.5 + i) * 3), o.y - 14 + (i % 3) * 11, 8, 1, '#bfe8ff'); } }
  if (cx + V > A0 - 8 && cx < A1 + 8) {
    for (let y = Math.max(0, cy - 4); y < Math.min(RAS.H, cy + V + 4); y += 4) {
      const j0 = Math.round(Math.sin(y * .31) * 2 + Math.sin(y * .09) * 4), j1 = Math.round(Math.sin(y * .27 + 2) * 2 + Math.sin(y * .13 + 1) * 4);
      rect(A0 + 2 + j0, y, A1 - A0 - 4 + j1 - j0, 4, '#07050c'); rect(A0 + j0 - 2, y, 4, 4, '#4a3a58'); rect(A0 + j0 + 2, y, 2, 4, '#2a2036'); rect(A1 + j1 - 2, y, 4, 4, '#4a3a58'); rect(A1 + j1 - 4, y, 2, 4, '#2a2036');
    }
    for (let i = 0; i < 16; i++) { const yy = (i * 173 + 40) % RAS.H, xx = A0 + 22 + ((i * 37) % 110); if (yy < cy - 4 || yy > cy + V + 4) continue; ctx.globalAlpha = .4 + .3 * Math.sin(gt * 2 + i); rect(xx, yy, 6, 1, '#6a2a8a'); rect(xx + 2, yy + 1, 1, 4, '#4a1a6a'); ctx.globalAlpha = 1; }
  }
  for (const br of [[B0, B1], [RAS.TY0, RAS.TY1]]) {
    const y0 = br[0], y1 = br[1];
    if (!(cx + V > A0 - 10 && cx < A1 + 10 && cy + V > y0 - 16 && cy < y1 + 16)) continue;
    for (let x = A0 - 8; x < A1 + 8; x += 10) { rect(x, y0, 9, y1 - y0, ((x / 10) | 0) % 2 ? '#8a5a2b' : '#7a4f26'); rect(x + 9, y0, 1, y1 - y0, '#4a2f1c'); rect(x + 2, y0 + 4 + ((x * 7) % (y1 - y0 - 6)), 1, 6, '#5a3a1e'); }
    rect(A0 - 8, y0 - 6, A1 - A0 + 16, 6, '#5a3a1e'); rect(A0 - 8, y0 - 6, A1 - A0 + 16, 2, '#7a4f26'); rect(A0 - 8, y1, A1 - A0 + 16, 6, '#5a3a1e'); rect(A0 - 8, y1 + 4, A1 - A0 + 16, 2, '#3a2415');
    for (let x = A0; x <= A1; x += 24) { rect(x, y0 - 14, 3, 14, '#4a2f1c'); rect(x, y1 + 2, 3, 12, '#4a2f1c'); }
    rect(A0 - 8, y0 - 14, A1 - A0 + 16, 1, '#c9b27a'); rect(A0 - 8, y1 + 13, A1 - A0 + 16, 1, '#c9b27a');
  }
  drawRitualAt(RIT.ras.x, RIT.ras.y);
}
function onIce(x, y) { return curZone === 'rasgadura' && inLake(x, y); }
function rasSpot(side, minD, maxD) {
  for (let i = 0; i < 40; i++) {
    const a = Math.random() * TAU, d = rand(minD, maxD), x = P.x + Math.cos(a) * d, y = P.y + Math.sin(a) * d;
    const lo = side === 'snow' ? 40 : RAS.A1 + 24, hi = side === 'snow' ? RAS.A0 - 24 : RAS.W - 40;
    if (x < lo || x > hi || y < 70 || y > RAS.H - 30 || treeNear(x, y, 14) || (side === 'desert' && inOasis(x, y, 14))) continue;
    return { x, y };
  }
  return null;
}
function rasRandom(side) { for (let i = 0; i < 40; i++) { const x = side === 'snow' ? rand(50, RAS.A0 - 40) : rand(RAS.A1 + 40, RAS.W - 50), y = rand(80, RAS.H - 40); if (!treeNear(x, y, 16) && !(side === 'desert' && inOasis(x, y, 14)) && Math.hypot(x - P.x, y - P.y) > 90) return { x, y }; } return null; }
function spawnScorp(q) { const b = newBoar(q.x, q.y, Math.random() < .5 ? 'illus' : 'scorp'); b.state = 'burrow'; b.side = 'desert'; if (b.type === 'illus') b.noXp = true; boars.push(b); }
function spawnSWolfPack(q) { const n = 2 + ((Math.random() * 2) | 0); for (let k = 0; k < n; k++) for (let tr = 0; tr < 12; tr++) { const sx = q.x + rand(-22, 22), sy = q.y + rand(-22, 22); if (!treeNear(sx, sy, 8) && sx > 40 && sx < RAS.A0 - 20 && sy > MINY && sy < MAXY) { const w = newBoar(sx, sy, 'swolf'); w.orb = Math.random() < .5 ? 1 : -1; w.side = 'snow'; boars.push(w); break; } } }
function spawnRas() { for (let i = 0; i < 7; i++) { const q = rasRandom('desert'); if (q) spawnScorp(q); } for (let i = 0; i < 3; i++) { const q = rasRandom('snow'); if (q) spawnSWolfPack(q); } }
function updateRasgadura(dt) {
  if (P.dead) return;
  const side = P.x < RAS.A0 ? 'snow' : P.x > RAS.A1 ? 'desert' : null;
  rasT -= dt;
  if (rasT <= 0) {
    rasT = rand(5, 8);
    if (side === 'desert') { let n = 0; for (const b of boars) if (!b.dying && (b.type === 'scorp' || b.type === 'illus')) n++; if (n < 12) { const q = rasSpot('desert', 190, 330); if (q) spawnScorp(q); } }
    else if (side === 'snow') { let n = 0; for (const b of boars) if (!b.dying && b.type === 'swolf') n++; if (n <= 4) { const q = rasSpot('snow', 190, 330); if (q) spawnSWolfPack(q); } }
  }
  for (const b of boars) { if (b.dying) continue; if (b.side === 'snow' && b.x > RAS.A0 - 14) { b.x = RAS.A0 - 14; if (b.kx > 0) b.kx = 0; } else if (b.side === 'desert' && b.x < RAS.A1 + 14) { b.x = RAS.A1 + 14; if (b.kx < 0) b.kx = 0; } }
  if (P.dashT <= 0 && onIce(P.x, P.y) && P.speed > 8) startSlip();
}
/* ---- Mazmorras del Desierto y la Nieve ---- */
function buildKindFloor(floor, seed, kind) {
  const r = mulberry32(seed), m = newMap(240, 240, [26, 214, 56, 214]); MAPS.dungeon = m; useMap(m);
  const avoid = [{ x: 120, y: 192, r: 48 }, { x: 120, y: 64, r: 46 }, { x: 196, y: 198, r: 32 }];
  const nR = floor === 5 ? 0 : 4 + ((r() * 3) | 0), dr = kind === 'desert' ? drawSandPillar : drawIceBlock;
  for (let n = 0, tries = 0; n < nR && tries < 500; tries++) { const x = 42 + r() * 156, y = 72 + r() * 128; if (avoid.some(a => Math.hypot(x - a.x, y - a.y) < a.r) || treeNear(x, y, 40)) continue; addObs(x, y, { draw: dr, r: 7, struct: true, sw: 16 }); n++; }
  m.floor.push({ x: 0, y: 0, draw: drawKindDeco });
  m.inter.push({ id: 'dDown', x: 120, y: 66, r: 28, cond: () => dun.doorOn, fn: () => goDown() });
  m.inter.push({ id: 'dUp', x: 196, y: 198, r: 28, cond: () => dun.stairsOn, fn: () => askExitDungeon() });
  return m;
}
function spawnKindFloor() {
  const f = dun.floor, K = dun.kind, T = K === 'desert' ? ['mummy', 'selem', 'sgolem'] : ['izombie', 'ielem', 'igolem'];
  const place = type => { for (let i = 0; i < 90; i++) { const x = 44 + Math.random() * 152, y = 72 + Math.random() * 84; if (Math.hypot(x - 120, y - 192) < 80 || treeNear(x, y, 16) || boars.some(b => Math.hypot(b.x - x, b.y - y) < 24)) continue; boars.push(newBoar(x, y, type)); dust(x, y, 5, K === 'desert' ? '#e0c188' : '#e8f4ff'); return; } boars.push(newBoar(120 + rand(-30, 30), 110, type)); };
  if (f === 5) {
    if (K === 'desert' ? sphinxDead : yetiDead) { dun.corpse = { x: 120, y: 98 }; dun.stairsOn = true; dun.cleared = true; }
    else { const b = newBoar(120, K === 'desert' ? 92 : 100, K === 'desert' ? 'sphinx' : 'yeti'); b.state = K === 'desert' ? 'idle' : 'chase'; b.atkCd = 1.5; boars.push(b); }
  } else { const c = [[2, 1, 0], [3, 2, 0], [4, 3, 1], [4, 4, 2]][f - 1]; for (let i = 0; i < c[0]; i++) place(T[0]); for (let i = 0; i < c[1]; i++) place(T[1]); for (let i = 0; i < c[2]; i++) place(T[2]); }
  dun.spawned = true;
}
function askKind(kind) {
  if (paused) return;
  dunNext = () => startKind(kind); dunTitle = kind === 'desert' ? '¿Entrar a las Ruinas del Oasis?' : '¿Entrar al Iglú?'; dunMsg = 'Solo podrás guardar en el piso 5 con el jefe derrotado. ¿Guardar antes?';
  ovOrigin = 'beach'; openOverlay(dunTitle, dunMsg, 'x'); showView('dun');
}
function startKind(kind) { sfx('cave'); fadeTo(() => enterZone('dungeon', 120, 192, { floor: 1, seed: (Math.random() * 1e9) | 0, fresh: true, kind })); }
function onKindBossDead(b) {
  if (b.type === 'sphinx') { sphinxDead = true; if (upg.wis < 1) { upg.wis = 1; toast('Obtuviste la Sabiduría de Esfinge (pestaña Mejoras)'); sfx('levelup'); } }
  else { yetiDead = true; if (upg.fur < 1) { upg.fur = 1; toast('Obtuviste el Pelaje de Yeti (pestaña Mejoras)'); sfx('levelup'); } }
  dun.corpse = { x: b.x, y: b.y }; sphBeams = null; sandPits = []; iceBolts = [];
  for (const e of boars) if (e !== b && !e.dying) { e.hp = 0; e.dying = true; e.dyingT = .55; dust(e.x, e.y, 6, '#cfcfe0'); }
  shake = Math.max(shake, 8); setTrack('dungeon');
}
function iceDrop(b) { icePuds.push({ x: b.x, y: b.y, t: 3 }); spark(b.x, b.y - 4, 8, '#bff3ff', 70, 0, TAU); }
function illusPuff(b) { spark(b.x, b.y - 8, 12, '#d9a0ff', 80, 0, TAU); addText(b.x, b.y - 26, '¡Ilusión!', '#d9a0ff', 1, { life: .9 }); }
function mummyCrumble(b) { if (b.state === 'crumble') return; b.state = 'crumble'; b.timer = 1; b.hp = 0; b.ghost = 0; b.immune = true; b.kx = b.ky = 0; dust(b.x, b.y, 10, '#e8d8a0'); sfxAt('break', b.x, b.y); }

/* ---- IA de enemigos ---- */
function wanderStep(b, dt, spd) { b.timer -= dt; if (b.timer <= 0) { b.walking = !b.walking; b.timer = rand(1, 2.4); b.wAng = Math.random() * TAU; } if (b.walking) { b.face = b.wAng; if (moveEnt(b, Math.cos(b.wAng) * spd * dt, Math.sin(b.wAng) * spd * dt, b.r)) b.wAng += Math.PI * rand(.5, 1.2); } }
function updateScorp(b, dt) {
  b.atkCd -= dt;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil;
  switch (b.state) {
    case 'burrow': case 'wander': b.state = 'burrow'; if (!calm && (d < 62 || b.hp < b.max)) { b.state = 'emerge'; b.timer = .2; b.face = toP; sfxAt('hiss', b.x, b.y); dust(b.x, b.y, 8, '#e0c188'); } break;
    case 'emerge': b.timer -= dt; b.face = toP; if (b.timer <= 0) b.state = 'chase'; break;
    case 'chase':
      turnFace(b, toP, 7, dt);
      if (calm || d > 300) { b.state = 'burrow'; break; }
      if (d > 12) moveEnt(b, Math.cos(toP) * 62 * dt, Math.sin(toP) * 62 * dt, b.r);
      if (d < 20 && b.atkCd <= 0) { if (!P.dead && P.inv <= 0) { hurtPlayer(15, b.x, b.y, 200); applyPoison(5, 3); sfxAt('bite', b.x, b.y); } b.state = 'recover'; b.timer = .7; b.atkCd = 1.2; }
      break;
    case 'recover': case 'stagger': b.timer -= dt; if (b.timer <= 0) b.state = (d < 300 && !calm) ? 'chase' : 'burrow'; break;
  }
}
function meleeAI(b, dt, o) {
  b.atkCd -= dt;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil, sp = b.revived ? 1.5 : 1;
  switch (b.state) {
    case 'wander': wanderStep(b, dt, 20); if (!calm && (d < o.sight || b.alertT > 0)) b.state = 'chase'; break;
    case 'chase':
      turnFace(b, toP, 4 * sp, dt);
      if (calm) { b.state = 'wander'; break; }
      if (d > b.r + P.r + 4) moveEnt(b, Math.cos(toP) * o.sp * sp * dt, Math.sin(toP) * o.sp * sp * dt, b.r);
      if (d < o.range && b.atkCd <= 0) { b.state = 'windup'; b.timer = o.wind / sp; sfxAt('hiss', b.x, b.y); }
      break;
    case 'windup':
      b.timer -= dt; turnFace(b, toP, 3, dt);
      if (b.timer <= 0) { if (!P.dead && P.inv <= 0 && d < o.range + 8) { hurtPlayer(o.dmg, b.x, b.y, 280); sfxAt('bite', b.x, b.y); } b.state = 'recover'; b.timer = o.rec / sp; b.atkCd = 1.1 / sp; }
      break;
    case 'recover': case 'stagger': b.timer -= dt; if (b.timer <= 0) b.state = calm ? 'wander' : 'chase'; break;
    case 'crumble':
      b.timer -= dt; b.immune = true;
      if (b.timer <= 0) { b.immune = false; b.revived = true; b.hp = 40; b.ghost = .5; b.state = 'recover'; b.timer = .4; spark(b.x, b.y - 8, 12, '#e8d8a0', 100, 0, TAU); sfxAt('hiss', b.x, b.y); }
      break;
  }
}
function updateMummy(b, dt) { meleeAI(b, dt, { sp: 38, dmg: 25, wind: .45, range: 24, rec: .9, sight: 140 }); }
function updateIZombie(b, dt) { meleeAI(b, dt, { sp: 32, dmg: 30, wind: .6, range: 24, rec: 1, sight: 140 }); }
function updateSElem(b, dt) {
  b.atkCd -= dt; if (!b.orb) b.orb = Math.random() < .5 ? 1 : -1;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil;
  switch (b.state) {
    case 'wander': wanderStep(b, dt, 16); if (!calm && (d < 200 || b.alertT > 0)) b.state = 'keep'; break;
    case 'keep':
      turnFace(b, toP, 5, dt);
      if (calm || d > 380) { b.state = 'wander'; break; }
      if (d < 90) moveEnt(b, -Math.cos(toP) * 52 * dt, -Math.sin(toP) * 52 * dt, b.r); else if (d > 150) moveEnt(b, Math.cos(toP) * 44 * dt, Math.sin(toP) * 44 * dt, b.r); else moveEnt(b, Math.cos(toP + b.orb * Math.PI / 2) * 30 * dt, Math.sin(toP + b.orb * Math.PI / 2) * 30 * dt, b.r);
      if (b.atkCd <= 0 && d < 230) { b.state = 'cast'; b.timer = .6; }
      break;
    case 'cast':
      b.timer -= dt; turnFace(b, toP, 4, dt); b.cAng = toP;
      if (b.timer <= 0) { sandWhirls.push({ x: b.x, y: b.y - 4, a: b.cAng, t: 0, life: 2.6 }); sfxAt('slam', b.x, b.y); b.state = 'recover'; b.timer = .7; b.atkCd = rand(3.2, 4.4); }
      break;
    case 'recover': case 'stagger': b.timer -= dt; if (b.timer <= 0) b.state = 'keep'; break;
  }
}
function fireIceBolt(x, y, a, dmg, frz, spd) { iceBolts.push({ x, y, vx: Math.cos(a) * spd, vy: Math.sin(a) * spd, t: 0, dmg, frz }); sfxAt('hiss', x, y); }
function updateIElem(b, dt) {
  b.atkCd -= dt; if (!b.orb) b.orb = Math.random() < .5 ? 1 : -1;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil;
  switch (b.state) {
    case 'wander': wanderStep(b, dt, 16); if (!calm && (d < 200 || b.alertT > 0)) b.state = 'keep'; break;
    case 'keep':
      turnFace(b, toP, 5, dt);
      if (calm || d > 380) { b.state = 'wander'; break; }
      if (d < 85) moveEnt(b, -Math.cos(toP) * 52 * dt, -Math.sin(toP) * 52 * dt, b.r); else if (d > 150) moveEnt(b, Math.cos(toP) * 44 * dt, Math.sin(toP) * 44 * dt, b.r); else moveEnt(b, Math.cos(toP + b.orb * Math.PI / 2) * 30 * dt, Math.sin(toP + b.orb * Math.PI / 2) * 30 * dt, b.r);
      if (b.atkCd <= 0 && d < 230) { b.state = 'cast'; b.timer = .5; }
      break;
    case 'cast':
      b.timer -= dt; turnFace(b, toP, 6, dt);
      if (b.timer <= 0) { fireIceBolt(b.x, b.y - 10, Math.atan2(P.y - 6 - (b.y - 10), P.x - b.x), 12, 2, 115); b.state = 'recover'; b.timer = .6; b.atkCd = rand(2.2, 3.2); }
      break;
    case 'recover': case 'stagger': b.timer -= dt; if (b.timer <= 0) b.state = 'keep'; break;
  }
}
function updateBigGolem(b, dt) {
  b.atkCd -= dt; if (b.swCd === undefined) b.swCd = rand(2, 4); b.swCd -= dt;
  const ice = b.type === 'igolem', dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil;
  switch (b.state) {
    case 'wander': wanderStep(b, dt, 14); if (!calm && (d < 170 || b.alertT > 0)) b.state = 'chase'; break;
    case 'chase':
      turnFace(b, toP, 2.5, dt);
      if (calm) { b.state = 'wander'; break; }
      if (d > b.r + P.r + 4) moveEnt(b, Math.cos(toP) * 30 * dt, Math.sin(toP) * 30 * dt, b.r);
      if (d < 30 && b.atkCd <= 0) { b.state = 'windup'; b.atk = 'melee'; b.timer = .6; sfxAt('golemRise', b.x, b.y); }
      else if (d < 110 && b.swCd <= 0) { b.state = 'windup'; b.atk = 'wave'; b.timer = 1; sfxAt('golemRise', b.x, b.y); }
      break;
    case 'windup':
      b.timer -= dt;
      if (b.timer <= 0) {
        if (b.atk === 'melee') { if (!P.dead && P.inv <= 0 && d < 40) hurtPlayer(30, b.x, b.y, 300); b.atkCd = 1.4; sfxAt('slam', b.x, b.y); }
        else { fxRings.push({ x: b.x, y: b.y, R: 64, t: 0, life: .45, col: ice ? '#bff3ff' : '#e0c188' }); shake = Math.max(shake, 3); sfxAt('slam', b.x, b.y); if (!P.dead && P.inv <= 0 && d < 64) { hurtPlayer(25, b.x, b.y, 320); if (ice) applyFreeze(2); } b.swCd = rand(4.5, 6.5); }
        b.state = 'recover'; b.timer = 1;
      }
      break;
    case 'recover': case 'stagger': b.timer -= dt; if (b.timer <= 0) b.state = 'chase'; break;
  }
}
function updateYeti(b, dt) {
  const p2 = b.hp <= b.max * .5; if (p2 && !b.p2) { b.p2 = true; toast('¡El Yeti se enfurece!'); shake = Math.max(shake, 5); sfxAt('slam', b.x, b.y); }
  b.atkCd -= dt;
  const dx = P.x - b.x, dy = P.y - b.y, d = Math.hypot(dx, dy), toP = Math.atan2(dy, dx), calm = P.dead || gt < graceUntil;
  switch (b.state) {
    case 'wander': b.state = 'chase'; break;
    case 'chase':
      turnFace(b, toP, 3.2, dt);
      if (calm) break;
      if (d > b.r + P.r + 6) moveEnt(b, Math.cos(toP) * (p2 ? 46 : 38) * dt, Math.sin(toP) * (p2 ? 46 : 38) * dt, b.r);
      if (b.atkCd <= 0) {
        b.atkCd = rand(1.4, 2.4);
        if (d < 34) { b.state = 'windup'; b.atk = 'melee'; b.timer = .4; sfxAt('hiss', b.x, b.y); }
        else if (d < 95 && Math.random() < .55) { b.state = 'windup'; b.atk = 'area'; b.timer = p2 ? .2 : .5; sfxAt('golemRise', b.x, b.y); }
        else { const a = toP; for (const o of [-.24, 0, .24]) fireIceBolt(b.x, b.y - 14, a + o, 20, 2, 130); b.state = 'recover'; b.timer = .6; }
      }
      break;
    case 'windup':
      b.timer -= dt; if (b.atk === 'melee') turnFace(b, toP, 3, dt);
      if (b.timer <= 0) {
        if (b.atk === 'melee') { if (!P.dead && P.inv <= 0 && d < 40) hurtPlayer(20, b.x, b.y, 300); sfxAt('slam', b.x, b.y); }
        else { fxRings.push({ x: b.x, y: b.y, R: 72, t: 0, life: .5, col: '#bff3ff' }); shake = Math.max(shake, 5); sfxAt('slam', b.x, b.y); if (!P.dead && P.inv <= 0 && d < 72) { hurtPlayer(25, b.x, b.y, 340); applyFreeze(3); } }
        b.state = 'recover'; b.timer = .8;
      }
      break;
    case 'recover': case 'stagger': b.timer -= dt; if (b.timer <= 0) b.state = 'chase'; break;
  }
}
function beamHit(ox, oy, a, len) { const px = P.x - ox, py = (P.y - 6) - oy, c = Math.cos(a), s = Math.sin(a), along = px * c + py * s, perp = Math.abs(-px * s + py * c); return along > 0 && along < len && perp < 5; }
function sphinxSand(b) {
  sandPits = sandPits.slice(-3);
  for (let i = 0; i < 5; i++) { let x, y, tries = 0; do { if (i < 3) { const a = Math.random() * TAU, dd = rand(0, 60); x = P.x + Math.cos(a) * dd; y = P.y + Math.sin(a) * dd; } else { x = rand(46, 194); y = rand(86, 200); } tries++; } while ((x < 40 || x > 200 || y < 76 || y > 206 || Math.hypot(x - b.x, y - b.y) < 36) && tries < 20); sandPits.push({ x, y, r: 22, t: 0, grow: 0, life: 9 }); }
}
function sphinxSummon(b, n) {
  let cnt = 0; for (const e of boars) if (!e.dying && (e.type === 'scorp' || e.type === 'mummy')) cnt++; if (cnt >= 6) return;
  const type = Math.random() < .5 ? 'scorp' : 'mummy';
  for (let i = 0; i < n; i++) { summon(type, b.x + (i % 2 ? 1 : -1) * rand(34, 60), b.y + rand(14, 50)); const e = boars[boars.length - 1]; e.state = type === 'scorp' ? 'emerge' : 'chase'; e.timer = .2; }
}
function updateSphinx(b, dt) {
  b.face = Math.PI / 2; b.kx = b.ky = 0;
  const p2 = b.hp <= b.max * .5; if (p2 && !b.p2) { b.p2 = true; toast('¡Los ojos de la Esfinge arden con doble fuerza!'); shake = Math.max(shake, 5); }
  b.atkCd -= dt;
  const d = Math.hypot(P.x - b.x, P.y - b.y), calm = P.dead || gt < graceUntil;
  switch (b.state) {
    case 'wander': b.state = 'idle'; b.atkCd = 1.5; break;
    case 'idle':
      if (calm || b.atkCd > 0) break;
      { let atk; if (d < 56 && Math.random() < .75) atk = 'paw'; else { const o = ['laser', 'sand', 'summon'].filter(a => a !== b.last); atk = o[(Math.random() * o.length) | 0]; b.last = atk; }
        if (atk === 'paw') { b.state = 'pawWind'; b.timer = .5; sfxAt('hiss', b.x, b.y); }
        else if (atk === 'laser') { b.state = 'laserWind'; b.timer = 1; sphBeams = { a: Math.atan2(P.y - 6 - (b.y - 34), P.x - b.x), dir: Math.random() < .5 ? 1 : -1, dur: 3.4, n: p2 ? 2 : 1, warm: true, t: 0, eyes: [] }; sfxAt('rune', b.x, b.y); }
        else if (atk === 'sand') { b.state = 'sandWind'; b.timer = .7; sfxAt('hiss', b.x, b.y); }
        else { b.state = 'summonWind'; b.timer = .9; sfxAt('hiss', b.x, b.y); } }
      break;
    case 'pawWind': b.timer -= dt; if (b.timer <= 0) { if (!P.dead && P.inv <= 0 && d < 58) hurtPlayer(30, b.x, b.y, 320); sfxAt('slam', b.x, b.y); shake = Math.max(shake, 2); b.state = 'recover'; b.timer = .8; b.atkCd = p2 ? 1.2 : 1.8; } break;
    case 'laserWind': b.timer -= dt; if (b.timer <= 0 && sphBeams) { sphBeams.warm = false; b.state = 'laser'; sfxAt('slam', b.x, b.y); } break;
    case 'laser':
      if (!sphBeams) { b.state = 'recover'; b.timer = .8; break; }
      sphBeams.t += dt; sphBeams.a += sphBeams.dir * TAU / sphBeams.dur * dt;
      for (let k = 0; k < sphBeams.n; k++) { const ex = b.x + (sphBeams.n === 1 ? 0 : k === 0 ? 4 : -4), ey = b.y - 34, a = sphBeams.a + k * Math.PI; if (!P.dead && P.inv <= 0 && beamHit(ex, ey, a, 300)) hurtPlayer(40, ex, ey, 240); }
      if (sphBeams.t >= sphBeams.dur) { sphBeams = null; b.state = 'recover'; b.timer = 1; b.atkCd = p2 ? 1.4 : 2.2; }
      break;
    case 'sandWind': b.timer -= dt; if (b.timer <= 0) { sphinxSand(b); sfxAt('slam', b.x, b.y); b.state = 'recover'; b.timer = .8; b.atkCd = p2 ? 1.4 : 2.2; } break;
    case 'summonWind': b.timer -= dt; if (b.timer <= 0) { sphinxSummon(b, p2 ? 3 : 2); b.state = 'recover'; b.timer = .8; b.atkCd = p2 ? 1.6 : 2.4; } break;
    case 'recover': case 'stagger': sphBeams = null; b.timer -= dt; if (b.timer <= 0) { b.state = 'idle'; if (b.atkCd < .6) b.atkCd = .6; } break;
  }
  if (sphBeams) { sphBeams.eyes = []; for (let k = 0; k < sphBeams.n; k++) sphBeams.eyes.push({ x: b.x + (sphBeams.n === 1 ? 0 : k === 0 ? 4 : -4), y: b.y - 34, a: sphBeams.a + k * Math.PI }); }
}
const V12UP = { scorp: updateScorp, illus: updateScorp, swolf: updateWolf, mummy: updateMummy, izombie: updateIZombie, selem: updateSElem, ielem: updateIElem, sgolem: updateBigGolem, igolem: updateBigGolem, yeti: updateYeti, sphinx: updateSphinx };

/* ---- Efectos y estados (por frame) ---- */
function updateV12(dt) {
  P.freezeT = Math.max(0, (P.freezeT || 0) - dt); P.slipT = Math.max(0, (P.slipT || 0) - dt); P.slipCd = Math.max(0, (P.slipCd || 0) - dt);
  if (P.slipT <= 0 && P.slipWas) { P.slipCd = .5; } P.slipWas = P.slipT > 0;
  if (P.freezeT > 0 && Math.random() < dt * 12) parts.push({ x: P.x + rand(-6, 6), y: P.y - rand(2, 18), vx: rand(-6, 6), vy: -rand(4, 14), life: .5, max: .5, c: '#bff3ff', s: 1, g: 0 });
  if (P.dragT > 0 && !P.dead) { P.dragT -= dt; if (moveEnt(P, Math.cos(P.dragA) * 150 * dt, Math.sin(P.dragA) * 150 * dt, P.r)) { P.dragT = 0; shake = Math.max(shake, 2); } } else P.dragT = 0;
  if (ritualGlow > 0 && curZone !== 'forest') ritualGlow = 0;
  for (const q of icePuds) { q.t -= dt; if (!P.dead && P.slipT <= 0 && P.slipCd <= 0 && P.dashT <= 0 && P.speed > 8 && Math.hypot(P.x - q.x, P.y - q.y) < 16) startSlip(); }
  icePuds = icePuds.filter(q => q.t > 0);
  for (const f of fxRings) f.t += dt; fxRings = fxRings.filter(f => f.t < f.life);
  for (const w of sandWhirls) {
    w.t += dt; w.x += Math.cos(w.a) * 85 * dt; w.y += Math.sin(w.a) * 85 * dt;
    if (w.x < MINX || w.x > MAXX || w.y < MINY || w.y > MAXY || treeNear(w.x, w.y, 5)) { w.t = w.life; continue; }
    if (!P.dead && P.inv <= 0 && Math.hypot(P.x - w.x, P.y - 4 - w.y) < 10) { w.t = w.life; hurtPlayer(18, w.x, w.y, 40); P.dragT = 2.5; P.dragA = w.a; spark(w.x, w.y, 10, '#e0c188', 90, 0, TAU); }
  }
  sandWhirls = sandWhirls.filter(w => w.t < w.life);
  for (const q of sandPits) { q.t += dt; q.grow = Math.min(1, q.t / .6); }
  sandPits = sandPits.filter(q => q.t < q.life);
  for (const q of iceBolts) {
    q.t += dt; q.x += q.vx * dt; q.y += q.vy * dt;
    if (q.t > 3 || q.x < MINX - 4 || q.x > MAXX + 4 || q.y < MINY - 8 || q.y > MAXY + 4 || treeNear(q.x, q.y + 2, 4)) { q.t = 99; continue; }
    if (!P.dead && P.inv <= 0 && Math.hypot(P.x - q.x, P.y - 6 - q.y) < 8) { q.t = 99; hurtPlayer(q.dmg, q.x - q.vx * .05, q.y - q.vy * .05, 160); applyFreeze(q.frz); spark(q.x, q.y, 8, '#bff3ff', 90, 0, TAU); }
  }
  iceBolts = iceBolts.filter(q => q.t < 50);
  if (curZone === 'rasgadura') updateRasgadura(dt);
}

/* ---- Dibujo de enemigos ---- */
function drawScorp(b) {
  const m = Math.cos(b.face) >= 0 ? 1 : -1, ox = Math.round(b.x), oy = Math.round(b.y), r = (a, bb, w, h, c) => { const X = m < 0 ? -(a + w) : a; rect(ox + X, oy + bb, w, h, c); };
  if (b.state === 'burrow') { rect(ox - 6, oy - 2, 12, 3, '#c99448'); rect(ox - 4, oy - 4, 8, 3, '#dcae62'); rect(ox - 2, oy - 5, 4, 2, '#ebc27a'); return; }
  const fr = Math.floor(b.t * 10) & 1, C = '#b5602a', CL = '#d98a46', CD = '#7a3a18';
  if (b.state === 'emerge') { ringPts(ox, oy, 6 + (1 - b.timer / .2) * 10, '#e0c188', .7, 1); drawText('!', ox, oy - 22, 2, '#ff3b30'); }
  r(-9, -9, 3, 3, CD); r(-10, -12, 3, 4, C); r(-8, -15, 4, 3, C); r(-5, -16, 4, 2, CL); r(-2, -15, 2, 3, '#ff4d4d');
  r(-6, -6, 12, 5, C); r(-5, -7, 10, 2, CL); r(-6, -2, 12, 1, CD);
  r(5, -6, 4, 4, C); r(8, -9, 4, 3, CL); r(8, -4, 4, 3, CL); r(11, -9, 2, 2, CD); r(11, -3, 2, 2, CD); r(7, -6, 1, 1, '#111111');
  r(-4, -1, 1, 2 + fr, CD); r(-1, -1, 1, 2 + (1 - fr), CD); r(2, -1, 1, 2 + fr, CD); r(5, -1, 1, 2 + (1 - fr), CD);
}
function drawSWolf(b) {
  const m = Math.cos(b.face) >= 0 ? 1 : -1, ox = Math.round(b.x), oy = Math.round(b.y) - Math.round(b.z || 0);
  const r = (a, bb, w, h, c) => { const X = m < 0 ? -(a + w) : a; rect(ox + X, oy + bb, w, h, c); };
  const fr = Math.floor(b.t * 8) & 1, cr = b.state === 'crouch', lp = b.state === 'leap', sq = cr ? 2 : 0, G = '#dfe8f2', GL = '#ffffff', GD = '#9fb4c8';
  r(-12, -8 + sq - (lp ? 2 : 0), 5, 2, GD); r(-10, -7 + sq, 4, 2, G);
  r(-8, -9 + sq, 15, 6, G); r(-7, -10 + sq, 12, 2, GL); r(-8, -4 + sq, 15, 1, GD);
  r(5, -11 + sq, 7, 6, G); r(6, -13 + sq, 2, 2, GD); r(9, -13 + sq, 2, 2, GD); r(11, -9 + sq, 3, 3, GL); r(13, -9 + sq, 1, 1, '#111111');
  r(8, -10 + sq, 1, 1, '#4fb0ff'); r(10, -10 + sq, 1, 1, '#4fb0ff');
  if (lp) { r(-8, -3, 4, 1, GD); r(5, -3, 4, 1, GD); } else { r(-7, -3 + sq, 2, 3 - sq, GD); r(-3, -3 + sq, 2, 3 - sq + fr, GD); r(2, -3 + sq, 2, 3 - sq + (1 - fr), GD); r(6, -3 + sq, 2, 3 - sq, GD); }
}
function drawHum(b, c) {
  const m = Math.cos(b.face) >= 0 ? 1 : -1, ox = Math.round(b.x), oy = Math.round(b.y), r = (a, bb, w, h, col) => { const X = m < 0 ? -(a + w) : a; rect(ox + X, oy + bb, w, h, col); };
  const fr = Math.floor(b.t * 6) & 1, wd = b.state === 'windup';
  if (b.state === 'crumble') { r(-8, -3, 16, 3, c.d); r(-6, -5, 12, 3, c.b); r(-3, -7, 5, 2, c.l); r(-9, -1, 4, 2, '#e8e0d0'); r(4, -2, 5, 2, '#e8e0d0'); return; }
  r(-4, -6, 3, 6 + fr, c.d); r(1, -6, 3, 6 + (1 - fr), c.d);
  r(-5, -16, 10, 11, c.b); r(-5, -13, 10, 1, c.d); r(-5, -10, 10, 1, c.d); r(-4, -16, 3, 11, c.l);
  r(5, wd ? -22 : -15, 3, wd ? 9 : 8, c.b); r(-8, -15, 3, 8, c.d);
  r(-3, -23, 8, 8, c.b); r(-3, -20, 8, 1, c.d); r(-3, -23, 8, 2, c.l); r(2, -20, 2, 2, b.revived ? '#ff4040' : c.e); r(-1, -20, 1, 1, b.revived ? '#ff4040' : c.e);
  if (c.x) c.x(r, fr);
}
const PAL_MUMMY = { b: '#d8caa4', d: '#a89a74', l: '#ece0bc', e: '#7a1a1a', x: (r, fr) => r(-6, -9, 2, 4 + fr, '#ece0bc') };
const PAL_ZOMBIE = { b: '#9fc4d4', d: '#5f86a6', l: '#c4e2f4', e: '#4fd8ff', x: (r) => { r(-6, -18, 3, 3, '#e8f4ff'); r(4, -19, 2, 4, '#e8f4ff'); r(-5, -8, 10, 2, '#4a5f78'); } };
function drawMummy(b) { drawHum(b, PAL_MUMMY); }
function drawIZombie(b) { drawHum(b, PAL_ZOMBIE); }
function drawSElem(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y);
  for (let i = 0; i < 12; i++) { const rr = 3 + (i / 11) * 7, an = b.t * 6 + i * .9; rect(ox + Math.round(Math.cos(an) * rr) - 1, oy - 2 - i * 2, 3, 2, i % 3 === 0 ? '#ebc27a' : i % 3 === 1 ? '#c99448' : '#dcae62'); }
  rect(ox - 2, oy - 18, 1, 1, '#2a1f12'); rect(ox + 1, oy - 18, 1, 1, '#2a1f12');
  if (b.state === 'cast') ringPts(ox, oy - 8, 10 + (Math.floor(b.t * 12) & 1) * 2, '#ffd23f', .6, 1);
}
function drawIElem(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y), bob = Math.round(Math.sin(b.t * 3) * 1.5);
  for (let i = 0; i < 9; i++) { const w = i <= 4 ? 2 + i * 2 : 2 + (8 - i) * 2; rect(ox - w / 2, oy - 24 + i * 2 + bob, w, 2, i < 4 ? '#d4f0ff' : '#7fc4ee'); }
  rect(ox - 2, oy - 17 + bob, 1, 2, '#0a2a4a'); rect(ox + 1, oy - 17 + bob, 1, 2, '#0a2a4a');
  for (let k = 0; k < 3; k++) { const a = b.t * 3 + k * 2.09; rect(ox + Math.cos(a) * 11 - 1, oy - 14 + Math.sin(a) * 4 + bob, 2, 2, '#bff3ff'); }
  if (b.state === 'cast') ringPts(ox, oy - 14, 12, '#4fd8ff', .6, 1);
}
function drawBigGolem(b) {
  const ice = b.type === 'igolem', m = Math.cos(b.face) >= 0 ? 1 : -1, ox = Math.round(b.x), oy = Math.round(b.y), r = (a, bb, w, h, c) => { const X = m < 0 ? -(a + w) : a; rect(ox + X, oy + bb, w, h, c); };
  const B = ice ? '#8fb8d8' : '#c99a58', BL = ice ? '#c4e2f4' : '#e2bd7e', BD = ice ? '#5f86a6' : '#9a7238', E = ice ? '#4fd8ff' : '#ffd23f', wd = b.state === 'windup';
  r(-9, -8, 7, 8, BD); r(2, -8, 7, 8, BD);
  r(-12, -26, 24, 19, B); r(-12, -26, 24, 3, BL); r(-12, -10, 24, 3, BD); r(-10, -24, 5, 14, BL); r(-2, -22, 1, 6, BD);
  r(-17, wd ? -36 : -24, 6, 15, B); r(11, wd ? -36 : -24, 6, 15, B); r(-18, wd ? -38 : -11, 8, 6, BD); r(10, wd ? -38 : -11, 8, 6, BD);
  r(-6, -35, 12, 10, B); r(-6, -35, 12, 2, BL); r(-4, -31, 3, 2, E); r(1, -31, 3, 2, E);
}
function drawYeti(b) {
  const m = Math.cos(b.face) >= 0 ? 1 : -1, ox = Math.round(b.x), oy = Math.round(b.y), r = (a, bb, w, h, c) => { const X = m < 0 ? -(a + w) : a; rect(ox + X, oy + bb, w, h, c); };
  const W = '#eef4fa', WD = '#b4c8dc', WL = '#ffffff', S = '#7fa0c0', F = '#f0c8b0', fr = Math.floor(b.t * 4) & 1, ar = b.state === 'windup' && b.atk === 'area';
  r(-10, -10, 8, 10 + fr, WD); r(2, -10, 8, 10 + (1 - fr), WD); r(-12, -2, 10, 3, S); r(2, -2, 10, 3, S);
  r(-15, -34, 30, 26, W); r(-15, -34, 30, 4, WL); r(-12, -20, 24, 2, WD); r(-10, -30, 6, 18, WL);
  r(-22, ar ? -48 : -32, 8, 22, W); r(14, ar ? -48 : -32, 8, 22, W); r(-23, ar ? -52 : -12, 10, 8, WD); r(13, ar ? -52 : -12, 10, 8, WD);
  r(-8, -46, 16, 14, W); r(-8, -46, 16, 3, WL); r(-5, -41, 10, 7, F); r(-4, -39, 2, 2, '#1a2a3a'); r(2, -39, 2, 2, '#1a2a3a'); r(-3, -34, 6, 2, '#6a2a2a'); r(-4, -33, 1, 3, WL); r(3, -33, 1, 3, WL);
}
function drawSphinx(b) {
  const ox = Math.round(b.x), oy = Math.round(b.y), S = '#d2a862', SL = '#ecc986', SD = '#a07a3c', G = '#e8c040', BL = '#2a5ab0', glow = b.state === 'laserWind' || b.state === 'laser', paw = b.state === 'pawWind';
  rect(ox - 30, oy + 4, 60, 6, SD); rect(ox - 28, oy - 14, 56, 20, S); rect(ox - 28, oy - 14, 56, 3, SL); rect(ox - 28, oy + 2, 56, 3, SD);
  rect(ox - 24, oy + 8, 14, 8, S); rect(ox - 24, oy + 8, 14, 2, SL); rect(ox + 10, paw ? oy - 4 : oy + 8, 14, 8, S); rect(ox + 10, paw ? oy - 4 : oy + 8, 14, 2, SL);
  for (let i = 0; i < 3; i++) { rect(ox - 22 + i * 4, oy + 14, 1, 2, SD); rect(ox + 12 + i * 4, (paw ? oy - 4 : oy + 8) + 6, 1, 2, SD); }
  rect(ox - 8, oy - 30, 16, 18, S); rect(ox - 12, oy - 46, 24, 18, S);
  rect(ox - 14, oy - 48, 28, 6, G); rect(ox - 15, oy - 42, 6, 24, BL); rect(ox + 9, oy - 42, 6, 24, BL); rect(ox - 15, oy - 36, 6, 3, G); rect(ox + 9, oy - 36, 6, 3, G); rect(ox - 15, oy - 28, 6, 3, G); rect(ox + 9, oy - 28, 6, 3, G);
  rect(ox - 8, oy - 42, 16, 14, SL); rect(ox - 1, oy - 33, 2, 3, SD); rect(ox - 3, oy - 29, 6, 2, SD); rect(ox - 2, oy - 26, 4, 6, BL);
  const ec = glow ? '#ffe840' : '#1a1a1a';
  if (glow) { ctx.globalAlpha = .35 + .2 * Math.sin(gt * 20); circ(ctx, ox - 4, oy - 35, 6, '#ffe840'); circ(ctx, ox + 4, oy - 35, 6, '#ffe840'); ctx.globalAlpha = 1; }
  rect(ox - 6, oy - 36, 4, 2, ec); rect(ox + 2, oy - 36, 4, 2, ec);
}
const V12DR = { scorp: drawScorp, illus: drawScorp, swolf: drawSWolf, mummy: drawMummy, izombie: drawIZombie, selem: drawSElem, ielem: drawIElem, sgolem: drawBigGolem, igolem: drawBigGolem, yeti: drawYeti, sphinx: drawSphinx };

/* ---- Efectos visuales ---- */
function drawV12Fx() {
  for (const q of sandPits) {
    const a = Math.min(1, q.grow) * (q.life - q.t < 1 ? q.life - q.t : 1), R = q.r * (.5 + .5 * q.grow);
    ctx.globalAlpha = .9 * a; ctx.fillStyle = '#8a6a3a'; ctx.beginPath(); ctx.ellipse(q.x, q.y, R, R * .62, 0, 0, TAU); ctx.fill();
    ctx.globalAlpha = .8 * a; ctx.fillStyle = '#b88e4c'; ctx.beginPath(); ctx.ellipse(q.x, q.y, R * .7, R * .42, 0, 0, TAU); ctx.fill();
    ctx.fillStyle = '#6a4e28'; ctx.beginPath(); ctx.ellipse(q.x, q.y, R * .3, R * .18, 0, 0, TAU); ctx.fill(); ctx.globalAlpha = 1;
    if (q.grow < 1) ringPts(q.x, q.y, q.r, '#ffd23f', .5, 1);
  }
  for (const p of icePuds) { const a = Math.min(1, p.t / .6); ctx.globalAlpha = .85 * a; ctx.fillStyle = '#9fd8ee'; ctx.beginPath(); ctx.ellipse(p.x, p.y, 15, 9, 0, 0, TAU); ctx.fill(); ctx.fillStyle = '#e6f8ff'; ctx.beginPath(); ctx.ellipse(p.x - 3, p.y - 2, 7, 4, 0, 0, TAU); ctx.fill(); ctx.globalAlpha = 1; }  for (const w of sandWhirls) { const a = gt * 6, fade = Math.min(1, w.life - w.t); ctx.globalAlpha = .85 * fade; for (let k = 0; k < 22; k++) { const rr = 3 + k * 1.1, an = a - k * .5; rect(Math.round(w.x + Math.cos(an) * rr) - 1, Math.round(w.y - k * .7 + Math.sin(an) * rr * .4) - 1, 2, 2, k % 2 ? '#f0d9a0' : '#c99448'); } ctx.globalAlpha = 1; }
  for (const q of iceBolts) { rect(q.x - 2, q.y - 2, 5, 5, '#4fb0ff'); rect(q.x - 1, q.y - 1, 3, 3, '#e8f8ff'); rect(q.x - q.vx * .02 - 1, q.y - q.vy * .02 - 1, 3, 3, 'rgba(120,200,255,.6)'); }
  for (const f of fxRings) { const k = f.t / f.life; ringPts(f.x, f.y, f.R * Math.min(1, k * 2.2), f.col, (1 - k) * .8, 2); }
  for (const b of boars) {
    if (b.dying) continue;
    if ((b.type === 'sgolem' || b.type === 'igolem') && b.state === 'windup' && b.atk === 'wave') ringPts(b.x, b.y, 64, '#ff4d2a', .25 + .5 * (1 - b.timer / 1), 2);
    if (b.type === 'yeti' && b.state === 'windup' && b.atk === 'area') { const t0 = b.p2 ? .2 : .5; ringPts(b.x, b.y, 72, '#ff4d2a', .3 + .5 * (1 - b.timer / t0), 2); ringPts(b.x, b.y, Math.max(4, 72 * (1 - b.timer / t0)), '#bff3ff', .5, 1); }
    if (b.type === 'selem' && b.state === 'cast') { const x2 = b.x + Math.cos(b.cAng || 0) * 70, y2 = b.y - 4 + Math.sin(b.cAng || 0) * 70; ctx.globalAlpha = .35; ctx.strokeStyle = '#ffd23f'; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(b.x, b.y - 4); ctx.lineTo(x2, y2); ctx.stroke(); ctx.globalAlpha = 1; }
    if (b.type === 'ielem' && b.state === 'cast') ringPts(b.x, b.y - 10, 8 + 10 * (1 - b.timer / .5), '#4fd8ff', .6, 1);
    if (b.type === 'sphinx' && (b.state === 'sandWind' || b.state === 'summonWind')) ringPts(b.x, b.y, 24 + (Math.floor(gt * 14) & 1) * 4, '#ffd23f', .5, 1);
    if (b.type === 'sphinx' && b.state === 'pawWind') ringPts(b.x, b.y, 58, '#ff4d2a', .3 + .5 * (1 - b.timer / .5), 2);
  }
  if (sphBeams && sphBeams.eyes) for (const e of sphBeams.eyes) {
    const x2 = e.x + Math.cos(e.a) * 300, y2 = e.y + Math.sin(e.a) * 300 - 2; ctx.lineCap = 'butt';
    if (sphBeams.warm) { ctx.globalAlpha = .35; ctx.strokeStyle = '#ffe840'; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(e.x, e.y); ctx.lineTo(x2, y2); ctx.stroke(); }
    else { ctx.globalAlpha = .35; ctx.strokeStyle = '#ffb000'; ctx.lineWidth = 7; ctx.beginPath(); ctx.moveTo(e.x, e.y); ctx.lineTo(x2, y2); ctx.stroke(); ctx.globalAlpha = 1; ctx.strokeStyle = '#ffe840'; ctx.lineWidth = 3; ctx.beginPath(); ctx.moveTo(e.x, e.y); ctx.lineTo(x2, y2); ctx.stroke(); ctx.strokeStyle = '#ffffff'; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(e.x, e.y); ctx.lineTo(x2, y2); ctx.stroke(); }
    ctx.globalAlpha = 1;
  }
  if (P.freezeT > 0 && !P.dead) { ctx.globalAlpha = .6; rect(P.x - 8, P.y - 24, 16, 26, '#bfe8ff'); rect(P.x - 8, P.y - 24, 4, 26, '#e8f8ff'); rect(P.x + 4, P.y - 24, 4, 26, '#7fb0d6'); rect(P.x - 8, P.y - 24, 16, 2, '#ffffff'); ctx.globalAlpha = 1; }
}
function drawV12Screen() {
  if (P.freezeT > 0) { ctx.fillStyle = 'rgba(150,210,255,' + (.14 + .05 * Math.sin(gt * 8)).toFixed(3) + ')'; ctx.fillRect(0, 0, V, V); }
  if (curZone === 'rasgadura' && P.x < RAS.A0 + 40) { for (let i = 0; i < 26; i++) { const x = (i * 37 + gt * (10 + (i % 3) * 4)) % (V + 20) - 10, y = (i * 53 + gt * 24) % V; rect(x, y, 1, 1, '#ffffff'); } }
}

function frame(now) {
  const dtR = Math.min(.05, (now - last) / 1000); last = now;
  if (!paused) {
    shake = Math.max(0, shake - dtR * 20);
    if (hitstop > 0) hitstop -= dtR; else if (!fx.phase) update(Math.min(dtR, 1 / 30));
  }
  if (wasPaused && !paused) { mountLock = .45; unpausedAt = performance.now(); atkBuf = 0; dashBuf = 0; heldA = false; } wasPaused = paused;
  stepFx(dtR); render(); updateHUD(dtR);
  if (groveLan.connected && now - groveLan.lastSent > 100) { groveLan.lastSent = now; groveLan.sendPlayer(); }
  if (groveLan.connected && groveLan.started && groveLan.role === 'host' && now - groveLan.lastWorldSent > 1800) { groveLan.lastWorldSent = now; groveLan.sendWorld(); }
  requestAnimationFrame(frame);
}
resetGame(); showMenu();
requestAnimationFrame(t => { last = t; frame(t); });

/* Grovebound v1.2.1: nombre de personaje y créditos */
let groveCharacterName = 'Aventurero';
try { groveCharacterName = localStorage.getItem('grovebound_player_name') || 'Aventurero'; } catch (_) {}
const nameField = $('characterName');
if (nameField) {
  nameField.value = groveCharacterName;
  nameField.addEventListener('input', () => {
    groveCharacterName = nameField.value.trim().slice(0,18) || 'Aventurero';
    try { localStorage.setItem('grovebound_player_name', groveCharacterName); } catch (_) {}
  });
  nameField.addEventListener('change', () => { nameField.value = groveCharacterName; });
}
$('mCredits').addEventListener('click', () => $('creditsPanel').classList.add('on'));
$('creditsBack').addEventListener('click', () => $('creditsPanel').classList.remove('on'));
document.addEventListener('keydown', (e) => {
  if (e.key !== 'Escape' && e.key !== 'Backspace') return;
  if ($('creditsPanel').classList.contains('on')) { $('creditsPanel').classList.remove('on'); e.preventDefault(); return; }
  if ($('lanPanel').classList.contains('on')) { $('lanClose').click(); e.preventDefault(); return; }
  if ($('charUI').classList.contains('on')) { closeCharUI(); e.preventDefault(); return; }
  if ($('inv').classList.contains('on')) { closeInv(); e.preventDefault(); return; }
  if ($('shop').classList.contains('on')) { closeShop(); e.preventDefault(); return; }
  if ($('mapView').classList.contains('on')) { $('mapClose').click(); e.preventDefault(); return; }
  if ($('chest').classList.contains('on')) { $('chClose').click(); e.preventDefault(); return; }
});

/* Grovebound 1.2.7: navegación por botón atrás Android y Escape */
window.GroveboundHandleBack = function(){
  document.dispatchEvent(new KeyboardEvent('keydown',{key:'Escape',bubbles:true,cancelable:true}));
};

/* Grovebound LAN 1.4.3 — salas locales públicas/privadas y varios clientes. */
const groveLan={connected:false,role:null,remote:null,players:{},address:'',applyingWorld:false,rooms:[],started:false,worldInitialized:false,lastSent:0,lastWorldSent:0};
function groveLanStatus(message){const el=$('lanStatus');if(el)el.textContent=message;}
function groveLanSend(message){try{return !!(window.GroveboundLan&&window.GroveboundLan.send(JSON.stringify(message)));}catch(_){return false;}}
function groveLanShow(view){['lanHome','lanCreateView','lanJoinView','lanLobbyView'].forEach(id=>$(id).classList.toggle('hidden',id!==view));}
function groveLanRenderRooms(rooms){
 const box=$('lanRooms');box.replaceChildren();
 if(!rooms.length){const p=document.createElement('p');p.className='credits-note';p.textContent='No se encontraron salas. Comprueba que ambos dispositivos estén en la misma red Wi-Fi.';box.appendChild(p);return;}
 rooms.forEach(room=>{
  const card=document.createElement('div');card.className='lan-room-card';
  const title=document.createElement('b');title.textContent=String(room.name||'Mundo Grovebound');
  const info=document.createElement('p');info.className='credits-note';info.textContent=room.players+'/'+room.maxPlayers+' jugadores · '+(room.private?'Privada':'Pública');
  card.append(title,info);
  let pass=null;
  if(room.private){pass=document.createElement('input');pass.className='player-name-input';pass.inputMode='numeric';pass.maxLength=4;pass.placeholder='Contraseña de 2 a 4 dígitos';pass.setAttribute('aria-label','Contraseña de la sala');card.appendChild(pass);}
  const b=document.createElement('button');b.className='mb';b.textContent='Unirse';
  b.addEventListener('click',()=>{
   const password=pass?pass.value.trim():'';
   if(room.private&&!/^\d{2,4}$/.test(password)){groveLanStatus('La contraseña debe tener 2 a 4 dígitos.');return;}
   const result=window.GroveboundLan.joinRoom(room.ip,password,groveCharacterName||'Aventurero');
   if(String(result).startsWith('ERROR')){groveLanStatus(String(result));return;}
   groveLan.role='guest';groveLan.worldInitialized=false;groveLan.address=room.ip;groveLanShow('lanLobbyView');$('lanLobbyTitle').textContent=room.name||'Sala LAN';$('lanHostControls').classList.add('hidden');groveLanStatus('Solicitando acceso a la sala…');
  });card.appendChild(b);box.appendChild(card);
 });
}
groveLan.sendPlayer=function(){groveLanSend({type:'player',player:{id:groveCharacterName||'Aventurero',name:groveCharacterName||'Aventurero',x:P.x,y:P.y,ang:P.ang,anim:Math.floor(P.anim)&1,moving:!P.mount&&P.speed>8&&P.dashT<=0,zone:curZone,appearance:{skin:APPEAR.skin,hair:APPEAR.hair,cloth:APPEAR.cloth,style:APPEAR.style}}});};
groveLan.sendWorld=function(){if(!groveLan.connected||groveLan.role!=='host'||typeof snapshot!=='function')return false;return groveLanSend({type:'world',state:snapshot()});};
groveLan.sendSharedChest=function(){return groveLan.connected&&groveLan.role==='guest'&&groveLanSend({type:'sharedChest',chest:chestInv.map(s=>s?{id:s.id,n:s.n,dur:s.dur}:null)});};
groveLan.applyWorld=function(state){
 if(groveLan.role!=='guest'||groveLan.worldInitialized||!state||typeof state.lvl!=='number'||groveLan.applyingWorld)return;
 groveLan.applyingWorld=true;
 try{const own=snapshot();const profile=['name','lvl','P','inv','gold','equip','quickId','sk','slotH','cds','upg','stats','pet','wolf','mount'];const merged=Object.assign({},state);for(const key of profile)if(own[key]!==undefined)merged[key]=own[key];merged.P=Object.assign({},state.P||{},own.P||{});merged.P.x=clamp(num(state.P&&state.P.x,800)+28,24,WW-24);merged.P.y=clamp(num(state.P&&state.P.y,800)+28,24,WH-24);merged.zone=state.zone||'forest';localStorage.setItem(SAVE_KEY('lan-world'),JSON.stringify(merged));loadGame('lan-world');groveLan.worldInitialized=true;}
 catch(e){groveLanStatus('No se pudo sincronizar el mundo: '+String(e.message||e));}finally{groveLan.applyingWorld=false;}
};
window.GroveLan={receive(raw){
 let msg;try{msg=typeof raw==='string'?JSON.parse(raw):raw;}catch(_){return;}
 if(msg.type==='connected'){groveLan.connected=true;groveLanStatus('Conectado.');if(groveLan.role==='host')groveLan.sendWorld();return;}
 if(msg.type==='joined'){groveLan.connected=true;groveLanStatus('Dentro de la sala. Esperando al anfitrión…');groveLan.sendPlayer();groveLanSend({type:'hello',name:groveCharacterName||'Aventurero'});return;}
 if(msg.type==='rejected'){groveLanStatus(msg.reason||'No se pudo entrar.');if(window.GroveboundLan)window.GroveboundLan.disconnect();return;}
 if(msg.type==='lobby'){groveLanShow('lanLobbyView');$('lanLobbyTitle').textContent=msg.name||'Sala LAN';$('lanPlayers').textContent='Jugadores: '+msg.players+'/'+msg.maxPlayers+(msg.private?' · Privada':' · Pública');const roster=$('lanRoster');if(roster)roster.textContent='En la sala: '+(Array.isArray(msg.playerNames)?msg.playerNames.join(' · '):'actualizando…');if(groveLan.role==='host')$('lanHostControls').classList.remove('hidden');return;}
 if(msg.type==='gameStart'){groveLan.started=true;if(groveLan.role==='guest'&&!groveLan.applyingWorld){groveLanStatus('¡El anfitrión ha iniciado la partida!');}else groveLanStatus('Partida iniciada.');return;}
 if(msg.type==='disconnected'){groveLan.connected=false;groveLan.remote=null;groveLan.players={};groveLanStatus('Conexión cerrada.');return;}
 if(msg.type==='hello'&&groveLan.role==='host'){groveLan.sendWorld();return;}
 if(msg.type==='world'&&groveLan.role==='guest'){groveLan.applyWorld(msg.state);return;}
 if(msg.type==='sharedChest'&&Array.isArray(msg.chest)){chestInv.fill(null);msg.chest.slice(0,10).forEach((item,i)=>{if(item&&ITEMS[item.id]&&Number.isFinite(Number(item.n))&&Number(item.n)>0){const slot={id:item.id,n:Math.floor(Number(item.n))};if(ITEMS[item.id].dur)slot.dur=clamp(Math.floor(num(item.dur,ITEMS[item.id].dur)),1,ITEMS[item.id].dur);chestInv[i]=slot;}});if(groveLan.role==='host'){if($('chest').classList.contains('on'))renderChest();groveLanSend({type:'sharedChest',chest:chestInv.map(s=>s?{id:s.id,n:s.n,dur:s.dur}:null)});}return;}
 if(msg.type==='player'&&msg.player){const id=String(msg.player.id||msg.player.name||'jugador').slice(0,32);groveLan.players[id]=msg.player;groveLan.remote=msg.player;groveLanStatus('Jugadores conectados: '+Object.keys(groveLan.players).length);}
}};
$('mLan').addEventListener('click',()=>{$('lanPanel').classList.add('on');groveLanShow('lanHome');});
$('lanShowCreate').addEventListener('click',()=>groveLanShow('lanCreateView'));
$('lanShowJoin').addEventListener('click',()=>{groveLanShow('lanJoinView');groveLanScan();});
$('lanCreateBack').addEventListener('click',()=>groveLanShow('lanHome'));
$('lanJoinBack').addEventListener('click',()=>groveLanShow('lanHome'));
async function groveLanScan(){
 const box=$('lanRooms');box.textContent='Buscando salas en la red local…';
 if(!window.GroveboundLan){box.textContent='La búsqueda automática requiere la APK Android.';return;}
 try{const rooms=JSON.parse(window.GroveboundLan.discoverRooms()||'[]');groveLan.rooms=rooms;groveLanRenderRooms(rooms);}catch(e){box.textContent='No se pudo buscar: '+String(e.message||e);}
}
$('lanScan').addEventListener('click',groveLanScan);
$('lanCreate').addEventListener('click',()=>{
 if(!window.GroveboundLan){groveLanStatus('El modo LAN requiere la APK Android.');return;}
 const privacy=$('lanPrivacy').value,password=$('lanPassword').value.trim();
 if(privacy==='private'&&!/^\d{2,4}$/.test(password)){groveLanStatus('La contraseña privada debe tener 2 a 4 dígitos.');return;}
 const address=window.GroveboundLan.createRoom(Number($('lanMax').value),privacy==='private'?password:'',groveCharacterName||'Anfitrión');
 if(String(address).startsWith('ERROR')){groveLanStatus(address);return;}
 groveLan.role='host';groveLan.worldInitialized=true;groveLan.connected=true;groveLan.address=address;groveLanShow('lanLobbyView');$('lanHostControls').classList.remove('hidden');$('lanAddress').textContent='Sala abierta · '+address;groveLanStatus('Esperando jugadores en la red local…');
});
$('lanStart').addEventListener('click',()=>{
 if(groveLan.role!=='host'||!window.GroveboundLan)return;
 if(window.GroveboundLan.startGame()){groveLan.started=true;groveLan.sendWorld();groveLanStatus('Partida iniciada.');}
 else groveLanStatus('Espera a que se una al menos otro jugador antes de iniciar.');
});
$('lanLeave').addEventListener('click',()=>{if(window.GroveboundLan)window.GroveboundLan.disconnect();groveLan.connected=false;groveLan.role=null;groveLanShow('lanHome');});
$('lanClose').addEventListener('click',()=>{$('lanPanel').classList.remove('on');if(window.GroveboundLan)window.GroveboundLan.disconnect();groveLan.connected=false;groveLan.remote=null;groveLan.players={};groveLan.role=null;});

/* Centro de noticias: actualización remota y caché persistente para uso sin conexión. */
const GROVE_NEWS_URL = 'https://raw.githubusercontent.com/SergioOficial/Grovebound/main/noticias.json';
const GROVE_NEWS_CACHE = 'grovebound-news-cache-v1';
function groveNewsSetStatus(message){ const el=$('newsStatus'); if(el) el.textContent=message; }
function groveNewsRender(items){
  const list=$('newsList'); if(!list) return;
  list.replaceChildren();
  if(!Array.isArray(items) || !items.length){ const empty=document.createElement('p'); empty.className='credits-note'; empty.textContent='No hay noticias guardadas todavía.'; list.appendChild(empty); return; }
  items.slice(0,60).forEach(item=>{
    if(!item || typeof item!=='object') return;
    const article=document.createElement('article'); article.className='news-item';
    const title=document.createElement('h3'); title.textContent=String(item.title||'Novedad').slice(0,100);
    const meta=document.createElement('small'); meta.textContent=[item.date,item.category].filter(Boolean).map(v=>String(v).slice(0,40)).join(' · ');
    const body=document.createElement('p'); body.textContent=String(item.body||item.content||'').slice(0,3000);
    article.append(title,meta,body); list.appendChild(article);
  });
}
function groveNewsReadCache(){ try{ const parsed=JSON.parse(localStorage.getItem(GROVE_NEWS_CACHE)||'null'); return Array.isArray(parsed)?parsed:[]; }catch(_){ return []; } }
async function groveNewsLoad(force){
  const cached=groveNewsReadCache();
  if(cached.length){ groveNewsRender(cached); groveNewsSetStatus('Noticias guardadas en este dispositivo. Comprobando actualizaciones…'); }
  else groveNewsSetStatus('Conéctate a Wi-Fi o activa los datos móviles para descargar las noticias.');
  if(!navigator.onLine){ groveNewsSetStatus(cached.length?'Sin conexión. Mostrando las últimas noticias guardadas.':'Sin conexión y no hay noticias guardadas. Conéctate a Wi-Fi o activa los datos móviles.'); return; }
  try{
    const response=await fetch(GROVE_NEWS_URL+(force?'?t='+Date.now():''),{cache:'no-store'});
    if(!response.ok) throw new Error('HTTP '+response.status);
    const data=await response.json();
    const items=Array.isArray(data)?data:(Array.isArray(data.items)?data.items:[]);
    if(!items.length && !Array.isArray(data) && !Array.isArray(data.items)) throw new Error('Formato de noticias no válido');
    localStorage.setItem(GROVE_NEWS_CACHE,JSON.stringify(items));
    groveNewsRender(items);
    groveNewsSetStatus(items.length?'Noticias actualizadas. Se conservarán para consultarlas sin conexión.':'No hay noticias publicadas.');
  }catch(error){ groveNewsSetStatus(cached.length?'No se pudo actualizar. Se muestran las noticias guardadas.':'No se pudieron descargar noticias. Comprueba tu conexión a Internet.'); }
}
$('mNews').addEventListener('click',()=>{ $('newsPanel').classList.add('on'); groveNewsLoad(false); });
$('newsClose').addEventListener('click',()=>{$('newsPanel').classList.remove('on');});
$('newsRefresh').addEventListener('click',()=>groveNewsLoad(true));

})();
