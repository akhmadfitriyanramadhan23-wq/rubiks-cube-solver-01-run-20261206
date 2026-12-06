// Rubik's Cube solver — Kociemba two-phase, written from scratch.
//
// Reads /input/<id>/cube.txt (54-letter Kociemba facelet strings, faces U R F D L B)
// and writes /output/<id>/solution.txt with a short move string (half-turn metric).
// Node 22, stdlib only, no network, no clock: the search is budgeted by node
// counts, never by wall time, so two runs on the same input are byte-identical.
//
// Method: cubie-level cube (corner/edge permutation + orientation). Phase 1
// reaches the subgroup G1 (all orientations 0, UD-slice edges in the slice)
// with an IDA* search over the twist (3^7), flip (2^11) and slice (C(12,4))
// coordinates, guided by BFS pruning tables built at startup. Phase 2 solves
// inside G1 with an IDA* search over corner permutation (8!), the permutation
// of the 8 non-slice edges (8!) and the slice permutation (4!), again guided
// by BFS pruning tables. Several phase-1 depths are tried and the shortest
// total solution found within the node budget is kept.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
// Faces U R F D L B, move m = face * 3 + power (0 quarter, 1 half, 2 counter).
const FACES = 'URFDLB';

// The six face quarter-turns as cubie permutations and orientation changes.
// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7], // U
  [4, 1, 2, 0, 7, 5, 6, 3], // R
  [1, 5, 2, 3, 0, 4, 6, 7], // F
  [0, 1, 2, 3, 5, 6, 7, 4], // D
  [0, 2, 6, 3, 4, 1, 5, 7], // L
  [0, 1, 3, 7, 4, 5, 2, 6], // B
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], // U
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], // R
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], // F
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], // D
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], // L
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], // B
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// Compose two moves: the move that applies `a` first and then `b`.
function composeMove(a, b) {
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    cp[i] = a.cp[b.cp[i]];
    co[i] = (a.co[b.cp[i]] + b.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    ep[i] = a.ep[b.ep[i]];
    eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2;
  }
  return { cp, co, ep, eo };
}

// The 18 moves: face * 3 + power, power 0/1/2 = quarter / half / counter.
const MOVES = [];
for (let f = 0; f < 6; f++) {
  const base = { cp: BASIC_CP[f].slice(), co: BASIC_CO[f].slice(), ep: BASIC_EP[f].slice(), eo: BASIC_EO[f].slice() };
  let cur = base;
  for (let p = 0; p < 3; p++) {
    MOVES.push(cur);
    cur = composeMove(cur, base);
  }
}

// Apply move m to a cubie state, returning a fresh state.
function movedCube(cp, co, ep, eo, m) {
  const mv = MOVES[m];
  const ncp = new Array(8);
  const nco = new Array(8);
  const nep = new Array(12);
  const neo = new Array(12);
  for (let i = 0; i < 8; i++) {
    ncp[i] = cp[mv.cp[i]];
    nco[i] = (co[mv.cp[i]] + mv.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    nep[i] = ep[mv.ep[i]];
    neo[i] = (eo[mv.ep[i]] + mv.eo[i]) % 2;
  }
  return [ncp, nco, nep, neo];
}

// Facelet positions of each cubie (Kociemba net, faces U R F D L B, 0-based).
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Parse a 54-letter facelet string into a cubie state, or null if invalid.
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex(
      (cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2,
    );
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j;
    co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j;
    eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// ---------------------------------------------------------------- coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const POW3 = [1, 3, 9, 27, 81, 243, 729];
// Binomial coefficients C[n][k] for n <= 12.
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push(new Array(6).fill(0));
  for (let k = 0; k <= 5; k++) {
    if (k === 0 || k === n) CNK[n][k] = 1;
    else if (k < n) CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
  }
}
const cnk = (n, k) => (n < 0 || k < 0 || k > n ? 0 : CNK[n][k]);

// Twist: sum co[i] * 3^i for i < 7 (co[7] follows from the orientation sum).
function twistOf(co) {
  let t = 0;
  for (let i = 0; i < 7; i++) t += co[i] * POW3[i];
  return t;
}
function twistToCo(t) {
  const co = new Array(8);
  let sum = 0;
  for (let i = 0; i < 7; i++) {
    co[i] = Math.floor(t / POW3[i]) % 3;
    sum += co[i];
  }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
// Flip: sum eo[i] * 2^i for i < 11 (eo[11] follows from the parity).
function flipOf(eo) {
  let f = 0;
  for (let i = 0; i < 11; i++) f += eo[i] << i;
  return f;
}
function flipToEo(f) {
  const eo = new Array(12);
  let sum = 0;
  for (let i = 0; i < 11; i++) {
    eo[i] = (f >> i) & 1;
    sum += eo[i];
  }
  eo[11] = sum % 2;
  return eo;
}
// Slice: combination index of the 4 UD-slice edges (values 8..11) among 12
// slots, flipped so the solved cube (slice edges at positions 8..11) is 0:
// the raw combination index of {8,9,10,11} is C(8,1)+C(9,2)+C(10,3)+C(11,4)
// = 494, so slice = 494 - raw index.
function sliceOf(ep) {
  let idx = 0;
  let k = 0;
  for (let i = 0; i < 12; i++) {
    if (ep[i] >= 8) {
      idx += cnk(i, k + 1);
      k++;
    }
  }
  return 494 - idx;
}
function sliceToEp(s) {
  const ep = new Array(12);
  const pos = [];
  let rest = 494 - s;
  for (let k = 3; k >= 0; k--) {
    let p = k;
    while (cnk(p + 1, k + 1) <= rest) p++;
    pos.push(p);
    rest -= cnk(p, k + 1);
  }
  pos.reverse();
  let sliceEdge = 8;
  let otherEdge = 0;
  for (let i = 0; i < 12; i++) {
    if (pos.includes(i)) ep[i] = sliceEdge++;
    else ep[i] = otherEdge++;
  }
  return ep;
}
// Corner permutation: factorial number system over cp.
function cornPermOf(cp) {
  let idx = 0;
  for (let i = 0; i < 8; i++) {
    let c = 0;
    for (let j = i + 1; j < 8; j++) if (cp[j] < cp[i]) c++;
    idx += c * FACT[7 - i];
  }
  return idx;
}
function cornPermToCp(p) {
  const cp = new Array(8);
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  let rest = p;
  for (let i = 0; i < 8; i++) {
    const f = FACT[7 - i];
    const c = Math.floor(rest / f);
    rest -= c * f;
    cp[i] = avail.splice(c, 1)[0];
  }
  return cp;
}
// Edge permutation of the 8 non-slice edges in positions 0..7 (phase 2 only).
function edgePermOf(ep) {
  let idx = 0;
  for (let i = 0; i < 8; i++) {
    let c = 0;
    for (let j = i + 1; j < 8; j++) if (ep[j] < ep[i]) c++;
    idx += c * FACT[7 - i];
  }
  return idx;
}
function edgePermToEp(p) {
  const ep = new Array(12);
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  let rest = p;
  for (let i = 0; i < 8; i++) {
    const f = FACT[7 - i];
    const c = Math.floor(rest / f);
    rest -= c * f;
    ep[i] = avail.splice(c, 1)[0];
  }
  for (let i = 8; i < 12; i++) ep[i] = i;
  return ep;
}
// Slice permutation: order of the 4 slice edges in positions 8..11.
function slicePermOf(ep) {
  let idx = 0;
  for (let i = 0; i < 4; i++) {
    let c = 0;
    for (let j = i + 1; j < 4; j++) if (ep[8 + j] < ep[8 + i]) c++;
    idx += c * FACT[3 - i];
  }
  return idx;
}
function slicePermToEp(p) {
  const ep = new Array(12);
  for (let i = 0; i < 8; i++) ep[i] = i;
  const avail = [8, 9, 10, 11];
  let rest = p;
  for (let i = 0; i < 4; i++) {
    const f = FACT[3 - i];
    const c = Math.floor(rest / f);
    rest -= c * f;
    ep[8 + i] = avail.splice(c, 1)[0];
  }
  return ep;
}

// ---------------------------------------------------------------- move tables
const ID_CP = [0, 1, 2, 3, 4, 5, 6, 7];
const ID_EP = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
const ZERO_CO = [0, 0, 0, 0, 0, 0, 0, 0];
const ZERO_EO = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];

function buildMoveTables() {
  const twistMove = new Uint16Array(2187 * 18);
  for (let t = 0; t < 2187; t++) {
    const co = twistToCo(t);
    for (let m = 0; m < 18; m++) {
      const [, nco] = movedCube(ID_CP, co, ID_EP, ZERO_EO, m);
      twistMove[t * 18 + m] = twistOf(nco);
    }
  }
  const flipMove = new Uint16Array(2048 * 18);
  for (let f = 0; f < 2048; f++) {
    const eo = flipToEo(f);
    for (let m = 0; m < 18; m++) {
      const [, , , neo] = movedCube(ID_CP, ZERO_CO, ID_EP, eo, m);
      flipMove[f * 18 + m] = flipOf(neo);
    }
  }
  const sliceMove = new Uint16Array(495 * 18);
  for (let s = 0; s < 495; s++) {
    const ep = sliceToEp(s);
    for (let m = 0; m < 18; m++) {
      const [, , nep] = movedCube(ID_CP, ZERO_CO, ep, ZERO_EO, m);
      sliceMove[s * 18 + m] = sliceOf(nep);
    }
  }
  const cornPermMove = new Uint16Array(40320 * 18);
  for (let p = 0; p < 40320; p++) {
    const cp = cornPermToCp(p);
    for (let m = 0; m < 18; m++) {
      const [ncp] = movedCube(cp, ZERO_CO, ID_EP, ZERO_EO, m);
      cornPermMove[p * 18 + m] = cornPermOf(ncp);
    }
  }
  // Phase-2 moves only: U U2 U' D D2 D' R2 L2 F2 B2.
  const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
  const cornPermMove2 = new Uint16Array(40320 * 10);
  for (let p = 0; p < 40320; p++) {
    const cp = cornPermToCp(p);
    for (let j = 0; j < 10; j++) {
      const [ncp] = movedCube(cp, ZERO_CO, ID_EP, ZERO_EO, P2[j]);
      cornPermMove2[p * 10 + j] = cornPermOf(ncp);
    }
  }
  const edgePermMove2 = new Uint16Array(40320 * 10);
  for (let p = 0; p < 40320; p++) {
    const ep = edgePermToEp(p);
    for (let j = 0; j < 10; j++) {
      const [, , nep] = movedCube(ID_CP, ZERO_CO, ep, ZERO_EO, P2[j]);
      edgePermMove2[p * 10 + j] = edgePermOf(nep);
    }
  }
  const slicePermMove2 = new Uint8Array(24 * 10);
  for (let p = 0; p < 24; p++) {
    const ep = slicePermToEp(p);
    for (let j = 0; j < 10; j++) {
      const [, , nep] = movedCube(ID_CP, ZERO_CO, ep, ZERO_EO, P2[j]);
      slicePermMove2[p * 10 + j] = slicePermOf(nep);
    }
  }
  return { twistMove, flipMove, sliceMove, cornPermMove, cornPermMove2, edgePermMove2, slicePermMove2, P2 };
}

// ---------------------------------------------------------------- pruning tables
// BFS distances from the solved coordinate over one coordinate's move table.
function bfsSingle(move, nStates, nMoves) {
  const dist = new Int8Array(nStates).fill(-1);
  const queue = new Int32Array(nStates);
  dist[0] = 0;
  queue[0] = 0;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const s = queue[head++];
    const d = dist[s] + 1;
    const base = s * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ns = move[base + m];
      if (dist[ns] === -1) {
        dist[ns] = d;
        queue[tail++] = ns;
      }
    }
  }
  return dist;
}

// BFS distances over a pair of coordinates (state = a * sizeB + b).
function bfsPair(moveA, sizeA, moveB, sizeB, nMoves) {
  const n = sizeA * sizeB;
  const dist = new Int8Array(n).fill(-1);
  const queue = new Int32Array(n);
  dist[0] = 0;
  queue[0] = 0;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const s = queue[head++];
    const a = (s / sizeB) | 0;
    const b = s % sizeB;
    const d = dist[s] + 1;
    const baseA = a * nMoves;
    const baseB = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ns = moveA[baseA + m] * sizeB + moveB[baseB + m];
      if (dist[ns] === -1) {
        dist[ns] = d;
        queue[tail++] = ns;
      }
    }
  }
  return dist;
}

// ---------------------------------------------------------------- search
// Tunable budgets (node counts, never wall time).
const TOTAL_NODE_BUDGET = 120000000;
const MAX_P1_SOLUTIONS = 20000; // phase-1 solutions tried per depth
const P2_CAP_MAIN = 12; // deepest phase-2 search in the main pass
const P2_NODE_CAP = 2000000; // nodes allowed for one phase-2 attempt
const EARLY_STOP_LEN = 18; // stop optimising a cube once this short

const MT = buildMoveTables();
const twistPrun = bfsSingle(MT.twistMove, 2187, 18);
const flipPrun = bfsSingle(MT.flipMove, 2048, 18);
const slicePrun = bfsSingle(MT.sliceMove, 495, 18);
const twistFlipPrun = bfsPair(MT.twistMove, 2187, MT.flipMove, 2048, 18);
const sliceTwistPrun = bfsPair(MT.sliceMove, 495, MT.twistMove, 2187, 18);
const sliceFlipPrun = bfsPair(MT.sliceMove, 495, MT.flipMove, 2048, 18);
const sliceCornPrun = bfsPair(MT.slicePermMove2, 24, MT.cornPermMove2, 40320, 10);
const sliceEdgePrun = bfsPair(MT.slicePermMove2, 24, MT.edgePermMove2, 40320, 10);

const P2MOVES = MT.P2;
const P2FACE = P2MOVES.map((m) => (m / 3) | 0);

function h1(twist, flip, slice) {
  const a = twistFlipPrun[twist * 2048 + flip];
  const b = sliceTwistPrun[slice * 2187 + twist];
  const c = sliceFlipPrun[slice * 2048 + flip];
  return a > b ? (a > c ? a : c) : b > c ? b : c;
}
function h2(cp, ep, sp) {
  const a = sliceCornPrun[sp * 40320 + cp];
  const b = sliceEdgePrun[sp * 40320 + ep];
  return a > b ? a : b;
}

// Per-cube search state (reset for every cube).
const S = {
  nodes: 0,
  nodeLimit: 0,
  aborted: false,
  p2Limit: 0,
  p2Abort: false,
  bestLen: Infinity,
  bestMoves: null,
  p1Count: 0,
  stopEnum: false,
  p1path: new Array(13).fill(0),
  p2path: new Array(19).fill(0),
  cube: null,
  // Diagnostics (counters only; they never affect the search or the output).
  statP1: 0,
  statP2: 0,
  statP2Abort: 0,
  statP2Skip: 0,
};

function dfs2(cp, ep, sp, depth, maxDepth, lastFace) {
  S.nodes++;
  if (S.nodes > S.nodeLimit) {
    S.aborted = true;
    return true;
  }
  if (S.nodes > S.p2Limit) {
    S.p2Abort = true;
    return true;
  }
  const h = h2(cp, ep, sp);
  if (depth + h > maxDepth) return false;
  if (depth === maxDepth) return h === 0;
  for (let j = 0; j < 10; j++) {
    const face = P2FACE[j];
    if (face === lastFace) continue;
    if (lastFace === face + 3) continue; // opposite faces: one fixed order
    S.p2path[depth] = P2MOVES[j];
    if (
      dfs2(
        MT.cornPermMove2[cp * 10 + j],
        MT.edgePermMove2[ep * 10 + j],
        MT.slicePermMove2[sp * 10 + j],
        depth + 1,
        maxDepth,
        face,
      )
    ) {
      return true;
    }
    if (S.aborted || S.p2Abort) return true;
  }
  return false;
}

// Handle one phase-1 solution of length d1 (path in S.p1path): try phase 2.
// p2cap is the deepest phase-2 search allowed for this pass.
function tryPhase2(d1, p2cap) {
  S.p1Count++;
  S.statP1++;
  const c = S.cube;
  let cp = c.cp.slice();
  let co = c.co.slice();
  let ep = c.ep.slice();
  let eo = c.eo.slice();
  for (let i = 0; i < d1; i++) {
    [cp, co, ep, eo] = movedCube(cp, co, ep, eo, S.p1path[i]);
  }
  const p2cp = cornPermOf(cp);
  const p2ep = edgePermOf(ep);
  const p2sp = slicePermOf(ep);
  const start = h2(p2cp, p2ep, p2sp);
  // Even the best possible phase 2 cannot beat the incumbent: skip.
  if (d1 + start >= S.bestLen) {
    S.statP2Skip++;
    return;
  }
  S.statP2++;
  const maxD2 = Math.min(p2cap, S.bestLen - d1 - 1);
  S.p2Limit = S.nodes + P2_NODE_CAP;
  for (let d2 = start; d2 <= maxD2; d2++) {
    S.p2Abort = false;
    if (dfs2(p2cp, p2ep, p2sp, 0, d2, -1)) {
      if (S.aborted) return;
      if (S.p2Abort) {
        S.statP2Abort++;
        return;
      }
      S.bestLen = d1 + d2;
      S.bestMoves = S.p1path.slice(0, d1).concat(S.p2path.slice(0, d2));
      return;
    }
    if (S.aborted) return;
    if (S.p2Abort) {
      S.statP2Abort++;
      return;
    }
  }
}

function dfs1(twist, flip, slice, depth, maxDepth, lastFace, p2cap) {
  S.nodes++;
  if (S.nodes > S.nodeLimit) {
    S.aborted = true;
    return;
  }
  const h = h1(twist, flip, slice);
  if (depth + h > maxDepth) return;
  if (h === 0) {
    // Reached G1 (at depth <= maxDepth; shorter ones were handled already,
    // but the per-depth cap may have cut some, so handle it again).
    tryPhase2(depth, p2cap);
    if (S.p1Count >= MAX_P1_SOLUTIONS) S.stopEnum = true;
    return;
  }
  if (depth === maxDepth) return;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (lastFace === face + 3) continue; // opposite faces: one fixed order
    S.p1path[depth] = m;
    dfs1(
      MT.twistMove[twist * 18 + m],
      MT.flipMove[flip * 18 + m],
      MT.sliceMove[slice * 18 + m],
      depth + 1,
      maxDepth,
      face,
      p2cap,
    );
    if (S.aborted || S.stopEnum) return;
  }
}

// Solve one cube. Returns { moves: number[], nodes: number }.
function solve(facelets, nodeBudget) {
  const cube = fromFacelets(facelets);
  if (!cube) return { moves: [], nodes: 0 };
  S.cube = cube;
  S.nodes = 0;
  S.nodeLimit = nodeBudget;
  S.aborted = false;
  S.bestLen = Infinity;
  S.bestMoves = null;
  S.statP1 = 0;
  S.statP2 = 0;
  S.statP2Abort = 0;
  S.statP2Skip = 0;
  const twist = twistOf(cube.co);
  const flip = flipOf(cube.eo);
  const slice = sliceOf(cube.ep);
  const start = h1(twist, flip, slice);
  // Main pass: phase-1 depths from the lower bound up to 12.
  for (let d1 = start; d1 <= 12; d1++) {
    if (d1 >= S.bestLen) break;
    S.p1Count = 0;
    S.stopEnum = false;
    dfs1(twist, flip, slice, 0, d1, -1, P2_CAP_MAIN);
    if (S.aborted) break;
    if (S.bestLen <= EARLY_STOP_LEN) break;
  }
  // Fallback pass: if nothing was found at all, search harder (phase 2 to 18).
  if (!S.bestMoves && !S.aborted) {
    S.nodeLimit = S.nodes + 20000000;
    for (let d1 = start; d1 <= 12; d1++) {
      if (d1 >= S.bestLen) break;
      S.p1Count = 0;
      S.stopEnum = false;
      dfs1(twist, flip, slice, 0, d1, -1, 18);
      if (S.aborted || S.bestMoves) break;
    }
  }
  return { moves: S.bestMoves ?? [], nodes: S.nodes };
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------- main
const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(IN).sort();
let remainingBudget = TOTAL_NODE_BUDGET;
for (let i = 0; i < ids.length; i++) {
  const id = ids[i];
  const facelets = readFileSync(join(IN, id, 'cube.txt'), 'utf8').trim();
  const perCube = Math.max(100000, Math.floor(remainingBudget / (ids.length - i)));
  const { moves, nodes } = solve(facelets, perCube);
  remainingBudget -= nodes;
  if (remainingBudget < 0) remainingBudget = 0;
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
