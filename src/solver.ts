// Two-phase Rubik's Cube solver, AssemblyScript port.
// Kociemba-style: phase 1 reaches G1 = <U,D,R2,L2,F2,B2>, phase 2 solves
// inside G1. Tables are built at startup by BFS; the search is IDA* with a
// fixed node budget (never the wall clock), so two runs are byte-identical.
// Six orientations: the search runs on all three axes (UD, RL, FB) and on
// both the cube and its inverse, keeping the shortest solution. Every
// mapped-back solution is replayed on the original cube and only accepted
// if it solves it.
// Ported from our own in-window pure-TypeScript solver (rubik-dec6/main.ts).


// ---------------- constants ----------------
const N_TWIST: i32 = 2187;
const N_FLIP: i32 = 2048;
const N_SLICE: i32 = 495;
const N_CP: i32 = 40320;
const N_EP: i32 = 40320;
const N_SP: i32 = 24;
const SLICE_SOLVED: i32 = 494;
const PHASE1_MAX: i32 = 12;
const EXIT_LEN: i32 = 18;
const STOP_LEN: i32 = 0;
let totalBudget: i32 = 80000000;

// ---------------- small helpers ----------------
function max2(a: i32, b: i32): i32 { return a > b ? a : b; }
function max3(a: i32, b: i32, c: i32): i32 { return max2(max2(a, b), c); }
function min2(a: i32, b: i32): i32 { return a < b ? a : b; }

const FACT: StaticArray<i32> = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK: Int32Array = new Int32Array(13 * 13);
const INV_POWER: StaticArray<i32> = [2, 1, 0];
const G1_MOVES: StaticArray<i32> = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const IN_G1: StaticArray<i32> = [1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0];

// Rotation tables (precomputed from the TS solver's buildRotation).
const ROT_X_CP: StaticArray<i32> = [3, 2, 6, 7, 0, 1, 5, 4];
const ROT_X_CO: StaticArray<i32> = [1, 2, 0, 2, 0, 1, 1, 2, 0, 2, 0, 1, 2, 0, 1, 1, 2, 0, 2, 0, 1, 1, 2, 0];
const ROT_X_EP: StaticArray<i32> = [11, 3, 10, 7, 8, 1, 9, 5, 0, 2, 6, 4];
const ROT_X_EO: StaticArray<i32> = [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1];
const ROT_X_MOVE_MAP: StaticArray<i32> = [2, 1, 3, 5, 4, 0];
const ROT_Z_CP: StaticArray<i32> = [1, 5, 6, 2, 0, 4, 7, 3];
const ROT_Z_CO: StaticArray<i32> = [2, 0, 1, 1, 2, 0, 2, 0, 1, 1, 2, 0, 1, 2, 0, 2, 0, 1, 1, 2, 0, 2, 0, 1];
const ROT_Z_EP: StaticArray<i32> = [2, 9, 6, 10, 0, 8, 4, 11, 1, 5, 7, 3];
const ROT_Z_EO: StaticArray<i32> = [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0];
const ROT_Z_MOVE_MAP: StaticArray<i32> = [1, 3, 2, 4, 0, 5];

// Basic quarter-turn transforms, flat [face][position].
const BASIC_CP: StaticArray<i32> = [
  3, 0, 1, 2, 4, 5, 6, 7,
  4, 1, 2, 0, 7, 5, 6, 3,
  1, 5, 2, 3, 0, 4, 6, 7,
  0, 1, 2, 3, 5, 6, 7, 4,
  0, 2, 6, 3, 4, 1, 5, 7,
  0, 1, 3, 7, 4, 5, 2, 6,
];
const BASIC_CO: StaticArray<i32> = [
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 0, 0, 1, 1, 0, 0, 2,
  1, 2, 0, 0, 2, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 2, 0, 0, 2, 1, 0,
  0, 0, 1, 2, 0, 0, 2, 1,
];
const BASIC_EP: StaticArray<i32> = [
  3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11,
  8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0,
  0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11,
  0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11,
  0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11,
  0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7,
];
const BASIC_EO: StaticArray<i32> = [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1,
];

// ---------------- scratch buffers ----------------
const scratchCo: Int32Array = new Int32Array(8);
const scratchNc: Int32Array = new Int32Array(8);
const scratchEo: Int32Array = new Int32Array(12);
const scratchNe: Int32Array = new Int32Array(12);
const scratchPos: Int32Array = new Int32Array(4);
const scratchNp: Int32Array = new Int32Array(4);
const scratchInSlice: Uint8Array = new Uint8Array(12);
const scratchInvEp: Int32Array = new Int32Array(12);
const scratchPerm: Int32Array = new Int32Array(8);
const scratchPerm2: Int32Array = new Int32Array(8);
const scratchUsed: Uint8Array = new Uint8Array(8);
const curCp: Int32Array = new Int32Array(8);
const curCo: Int32Array = new Int32Array(8);
const curEp: Int32Array = new Int32Array(12);
const curEo: Int32Array = new Int32Array(12);
const tmpCp: Int32Array = new Int32Array(8);
const tmpCo: Int32Array = new Int32Array(8);
const tmpEp: Int32Array = new Int32Array(12);
const tmpEo: Int32Array = new Int32Array(12);
const tmp2Cp: Int32Array = new Int32Array(8);
const tmp2Co: Int32Array = new Int32Array(8);
const tmp2Ep: Int32Array = new Int32Array(12);
const tmp2Eo: Int32Array = new Int32Array(12);
const workCp: Int32Array = new Int32Array(8);
const workCo: Int32Array = new Int32Array(8);
const workEp: Int32Array = new Int32Array(12);
const workEo: Int32Array = new Int32Array(12);
const varCp: Int32Array = new Int32Array(8);
const varCo: Int32Array = new Int32Array(8);
const varEp: Int32Array = new Int32Array(12);
const varEo: Int32Array = new Int32Array(12);
const origCp: Int32Array = new Int32Array(8);
const origCo: Int32Array = new Int32Array(8);
const origEp: Int32Array = new Int32Array(12);
const origEo: Int32Array = new Int32Array(12);
const curSeq: Int32Array = new Int32Array(32);
const p2Buf: Int32Array = new Int32Array(32);
const rawSeq: Int32Array = new Int32Array(32);
const candSeq: Int32Array = new Int32Array(32);
const bestSeq: Int32Array = new Int32Array(32);
const inBuf: Uint8Array = new Uint8Array(40); // cp(8) + co(8) + ep(12) + eo(12)
const outBuf: Uint8Array = new Uint8Array(64);

// ---------------- move tables (built at startup) ----------------
let MOVE_CP: Int32Array = new Int32Array(0);
let MOVE_CO: Int32Array = new Int32Array(0);
let MOVE_EP: Int32Array = new Int32Array(0);
let MOVE_EO: Int32Array = new Int32Array(0);
let twistMove: Uint16Array = new Uint16Array(0);
let flipMove: Uint16Array = new Uint16Array(0);
let sliceMove: Uint16Array = new Uint16Array(0);
let cornerMove: Uint16Array = new Uint16Array(0);
let edgeMove: Uint16Array = new Uint16Array(0);
let slicePermMove: Uint16Array = new Uint16Array(0);
let twistPrune: Int8Array = new Int8Array(0);
let flipPrune: Int8Array = new Int8Array(0);
let slicePrune: Int8Array = new Int8Array(0);
let flipSlicePrune: Int8Array = new Int8Array(0);
let sliceTwistPrune: Int8Array = new Int8Array(0);
let twistFlipPrune: Int8Array = new Int8Array(0); // twist(2187) x flip(2048) = 4,478,976
let cornerPrune: Int8Array = new Int8Array(0);
let edgePrune: Int8Array = new Int8Array(0);
let slicePermPrune: Int8Array = new Int8Array(0);

// ---------------- coordinates ----------------
function twistOf(co: Int32Array): i32 {
  let t: i32 = 0;
  for (let i: i32 = 0; i < 7; i++) t = t * 3 + co[i];
  return t;
}
function twistToCo(t: i32, co: Int32Array): void {
  let sum: i32 = 0;
  for (let i: i32 = 6; i >= 0; i--) { co[i] = t % 3; sum += co[i]; t = t / 3; }
  co[7] = (3 - (sum % 3)) % 3;
}
function flipOf(eo: Int32Array): i32 {
  let f: i32 = 0;
  for (let i: i32 = 0; i < 11; i++) f = f * 2 + eo[i];
  return f;
}
function flipToEo(f: i32, eo: Int32Array): void {
  let sum: i32 = 0;
  for (let i: i32 = 10; i >= 0; i--) { eo[i] = f % 2; sum += eo[i]; f = f / 2; }
  eo[11] = sum % 2;
}
function sliceOf(ep: Int32Array): i32 {
  let k: i32 = 0;
  for (let i: i32 = 0; i < 12; i++) if (ep[i] >= 8) { scratchPos[k] = i; k++; }
  return CNK[scratchPos[0] * 13 + 1] + CNK[scratchPos[1] * 13 + 2] + CNK[scratchPos[2] * 13 + 3] + CNK[scratchPos[3] * 13 + 4];
}
function sliceToPos(s: i32, pos: Int32Array): void {
  let rem: i32 = s;
  for (let k: i32 = 4; k >= 1; k--) {
    let p: i32 = k - 1;
    while (CNK[(p + 1) * 13 + k] <= rem) p++;
    pos[k - 1] = p;
    rem -= CNK[p * 13 + k];
  }
}
function permIndex(p: Int32Array, n: i32): i32 {
  let idx: i32 = 0;
  for (let i: i32 = 0; i < n; i++) {
    let c: i32 = 0;
    for (let j: i32 = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function permFromIndex(idx: i32, n: i32, p: Int32Array): void {
  for (let i: i32 = 0; i < n; i++) scratchUsed[i] = 0;
  for (let i: i32 = 0; i < n; i++) {
    const f: i32 = FACT[n - 1 - i];
    const d: i32 = idx / f;
    idx -= d * f;
    let c: i32 = -1;
    for (let k: i32 = 0; k < n; k++) {
      if (scratchUsed[k] == 0) { c++; if (c == d) { p[i] = k; scratchUsed[k] = 1; break; } }
    }
  }
}
function cornerPermOf(cp: Int32Array): i32 { return permIndex(cp, 8); }
function edgePermOf(ep: Int32Array): i32 {
  for (let i: i32 = 0; i < 8; i++) scratchPerm[i] = ep[i];
  return permIndex(scratchPerm, 8);
}
function slicePermOf(ep: Int32Array): i32 {
  for (let i: i32 = 0; i < 4; i++) scratchPerm[i] = ep[8 + i] - 8;
  return permIndex(scratchPerm, 4);
}
function sort4(a: Int32Array): void {
  for (let i: i32 = 0; i < 3; i++) {
    for (let j: i32 = i + 1; j < 4; j++) {
      if (a[j] < a[i]) { const t: i32 = a[i]; a[i] = a[j]; a[j] = t; }
    }
  }
}

// ---------------- cube operations ----------------
function copyCubie(aCp: Int32Array, aCo: Int32Array, aEp: Int32Array, aEo: Int32Array,
                   bCp: Int32Array, bCo: Int32Array, bEp: Int32Array, bEo: Int32Array): void {
  for (let i: i32 = 0; i < 8; i++) { bCp[i] = aCp[i]; bCo[i] = aCo[i]; }
  for (let i: i32 = 0; i < 12; i++) { bEp[i] = aEp[i]; bEo[i] = aEo[i]; }
}
function applyMoveInPlace(cp: Int32Array, co: Int32Array, ep: Int32Array, eo: Int32Array, m: i32): void {
  for (let i: i32 = 0; i < 8; i++) { tmpCp[i] = cp[MOVE_CP[m * 8 + i]]; tmpCo[i] = (co[MOVE_CP[m * 8 + i]] + MOVE_CO[m * 8 + i]) % 3; }
  for (let i: i32 = 0; i < 8; i++) { cp[i] = tmpCp[i]; co[i] = tmpCo[i]; }
  for (let i: i32 = 0; i < 12; i++) { tmpEp[i] = ep[MOVE_EP[m * 12 + i]]; tmpEo[i] = (eo[MOVE_EP[m * 12 + i]] + MOVE_EO[m * 12 + i]) % 2; }
  for (let i: i32 = 0; i < 12; i++) { ep[i] = tmpEp[i]; eo[i] = tmpEo[i]; }
}
function rotateCubeInto(srcCp: Int32Array, srcCo: Int32Array, srcEp: Int32Array, srcEo: Int32Array,
                       rotCp: StaticArray<i32>, rotCo: StaticArray<i32>, rotEp: StaticArray<i32>, rotEo: StaticArray<i32>,
                       dstCp: Int32Array, dstCo: Int32Array, dstEp: Int32Array, dstEo: Int32Array): void {
  for (let i: i32 = 0; i < 8; i++) { dstCp[rotCp[i]] = srcCp[i]; dstCo[rotCp[i]] = rotCo[i * 3 + srcCo[i]]; }
  for (let i: i32 = 0; i < 12; i++) { dstEp[rotEp[i]] = srcEp[i]; dstEo[rotEp[i]] = rotEo[i * 2 + srcEo[i]]; }
}
function invertCubeInto(srcCp: Int32Array, srcCo: Int32Array, srcEp: Int32Array, srcEo: Int32Array,
                       dstCp: Int32Array, dstCo: Int32Array, dstEp: Int32Array, dstEo: Int32Array): void {
  for (let i: i32 = 0; i < 8; i++) { dstCp[srcCp[i]] = i; dstCo[srcCp[i]] = (3 - srcCo[i]) % 3; }
  for (let i: i32 = 0; i < 12; i++) { dstEp[srcEp[i]] = i; dstEo[srcEp[i]] = srcEo[i]; }
}
function verifySolvesOrig(seq: Int32Array, len: i32): bool {
  copyCubie(origCp, origCo, origEp, origEo, workCp, workCo, workEp, workEo);
  for (let i: i32 = 0; i < len; i++) applyMoveInPlace(workCp, workCo, workEp, workEo, seq[i]);
  for (let i: i32 = 0; i < 8; i++) if (workCp[i] != i || workCo[i] != 0) return false;
  for (let i: i32 = 0; i < 12; i++) if (workEp[i] != i || workEo[i] != 0) return false;
  return true;
}

// ---------------- table building ----------------
function initCnk(): void {
  for (let n: i32 = 0; n <= 12; n++) {
    for (let k: i32 = 0; k <= 12; k++) {
      let v: i32;
      if (k == 0 || k == n) v = 1;
      else if (k < n) v = CNK[(n - 1) * 13 + (k - 1)] + CNK[(n - 1) * 13 + k];
      else v = 0;
      CNK[n * 13 + k] = v;
    }
  }
}
function buildMoveTables(): void {
  MOVE_CP = new Int32Array(18 * 8);
  MOVE_CO = new Int32Array(18 * 8);
  MOVE_EP = new Int32Array(18 * 12);
  MOVE_EO = new Int32Array(18 * 12);
  for (let f: i32 = 0; f < 6; f++) {
    for (let i: i32 = 0; i < 8; i++) { curCp[i] = BASIC_CP[f * 8 + i]; curCo[i] = BASIC_CO[f * 8 + i]; }
    for (let i: i32 = 0; i < 12; i++) { curEp[i] = BASIC_EP[f * 12 + i]; curEo[i] = BASIC_EO[f * 12 + i]; }
    for (let p: i32 = 0; p < 3; p++) {
      const m: i32 = f * 3 + p;
      for (let i: i32 = 0; i < 8; i++) { MOVE_CP[m * 8 + i] = curCp[i]; MOVE_CO[m * 8 + i] = curCo[i]; }
      for (let i: i32 = 0; i < 12; i++) { MOVE_EP[m * 12 + i] = curEp[i]; MOVE_EO[m * 12 + i] = curEo[i]; }
      for (let i: i32 = 0; i < 8; i++) { tmpCp[i] = curCp[BASIC_CP[f * 8 + i]]; tmpCo[i] = (curCo[BASIC_CP[f * 8 + i]] + BASIC_CO[f * 8 + i]) % 3; }
      for (let i: i32 = 0; i < 8; i++) { curCp[i] = tmpCp[i]; curCo[i] = tmpCo[i]; }
      for (let i: i32 = 0; i < 12; i++) { tmpEp[i] = curEp[BASIC_EP[f * 12 + i]]; tmpEo[i] = (curEo[BASIC_EP[f * 12 + i]] + BASIC_EO[f * 12 + i]) % 2; }
      for (let i: i32 = 0; i < 12; i++) { curEp[i] = tmpEp[i]; curEo[i] = tmpEo[i]; }
    }
  }
}
function buildTwistMove(): void {
  twistMove = new Uint16Array(N_TWIST * 18);
  for (let t: i32 = 0; t < N_TWIST; t++) {
    twistToCo(t, scratchCo);
    for (let m: i32 = 0; m < 18; m++) {
      for (let i: i32 = 0; i < 8; i++) scratchNc[i] = (scratchCo[MOVE_CP[m * 8 + i]] + MOVE_CO[m * 8 + i]) % 3;
      twistMove[t * 18 + m] = twistOf(scratchNc);
    }
  }
}
function buildFlipMove(): void {
  flipMove = new Uint16Array(N_FLIP * 18);
  for (let f: i32 = 0; f < N_FLIP; f++) {
    flipToEo(f, scratchEo);
    for (let m: i32 = 0; m < 18; m++) {
      for (let i: i32 = 0; i < 12; i++) scratchNe[i] = (scratchEo[MOVE_EP[m * 12 + i]] + MOVE_EO[m * 12 + i]) % 2;
      flipMove[f * 18 + m] = flipOf(scratchNe);
    }
  }
}
function buildSliceMove(): void {
  sliceMove = new Uint16Array(N_SLICE * 18);
  for (let s: i32 = 0; s < N_SLICE; s++) {
    sliceToPos(s, scratchPos);
    for (let i: i32 = 0; i < 12; i++) scratchInSlice[i] = 0;
    for (let k: i32 = 0; k < 4; k++) scratchInSlice[scratchPos[k]] = 1;
    for (let m: i32 = 0; m < 18; m++) {
      for (let i: i32 = 0; i < 12; i++) scratchInvEp[MOVE_EP[m * 12 + i]] = i;
      let k: i32 = 0;
      for (let i: i32 = 0; i < 12; i++) if (scratchInSlice[i] == 1) { scratchNp[k] = scratchInvEp[i]; k++; }
      sort4(scratchNp);
      sliceMove[s * 18 + m] = CNK[scratchNp[0] * 13 + 1] + CNK[scratchNp[1] * 13 + 2] + CNK[scratchNp[2] * 13 + 3] + CNK[scratchNp[3] * 13 + 4];
    }
  }
}
function buildCornerMove(): void {
  cornerMove = new Uint16Array(N_CP * 10);
  for (let c: i32 = 0; c < N_CP; c++) {
    permFromIndex(c, 8, scratchPerm);
    for (let mi: i32 = 0; mi < 10; mi++) {
      const m: i32 = G1_MOVES[mi];
      for (let i: i32 = 0; i < 8; i++) scratchPerm2[i] = scratchPerm[MOVE_CP[m * 8 + i]];
      cornerMove[c * 10 + mi] = permIndex(scratchPerm2, 8);
    }
  }
}
function buildEdgeMove(): void {
  edgeMove = new Uint16Array(N_EP * 10);
  for (let e: i32 = 0; e < N_EP; e++) {
    permFromIndex(e, 8, scratchPerm);
    for (let mi: i32 = 0; mi < 10; mi++) {
      const m: i32 = G1_MOVES[mi];
      for (let i: i32 = 0; i < 8; i++) scratchPerm2[i] = scratchPerm[MOVE_EP[m * 12 + i]];
      edgeMove[e * 10 + mi] = permIndex(scratchPerm2, 8);
    }
  }
}
function buildSlicePermMove(): void {
  slicePermMove = new Uint16Array(N_SP * 10);
  for (let s: i32 = 0; s < N_SP; s++) {
    permFromIndex(s, 4, scratchPerm);
    for (let mi: i32 = 0; mi < 10; mi++) {
      const m: i32 = G1_MOVES[mi];
      for (let i: i32 = 0; i < 4; i++) scratchPerm2[i] = scratchPerm[MOVE_EP[m * 12 + 8 + i] - 8];
      slicePermMove[s * 10 + mi] = permIndex(scratchPerm2, 4);
    }
  }
}
function bfsPrune(n: i32, numMoves: i32, moveTable: Uint16Array, solved: i32): Int8Array {
  const pr = new Int8Array(n);
  pr.fill(-1);
  pr[solved] = 0;
  const q = new Int32Array(n);
  let head: i32 = 0, tail: i32 = 0;
  q[tail++] = solved;
  let d: i32 = 0;
  while (head < tail) {
    d++;
    const levelEnd: i32 = tail;
    while (head < levelEnd) {
      const s: i32 = q[head++];
      const base: i32 = s * numMoves;
      for (let mi: i32 = 0; mi < numMoves; mi++) {
        const ns: i32 = moveTable[base + mi];
        if (pr[ns] < 0) { pr[ns] = d; q[tail++] = ns; }
      }
    }
  }
  return pr;
}
function buildFlipSlicePrune(): void {
  const N: i32 = N_FLIP * N_SLICE;
  flipSlicePrune = new Int8Array(N);
  flipSlicePrune.fill(-1);
  flipSlicePrune[SLICE_SOLVED] = 0;
  const q = new Int32Array(N);
  let head: i32 = 0, tail: i32 = 0;
  q[tail++] = SLICE_SOLVED;
  let d: i32 = 0;
  while (head < tail) {
    d++;
    const levelEnd: i32 = tail;
    while (head < levelEnd) {
      const s: i32 = q[head++];
      const fl: i32 = s / N_SLICE;
      const sl: i32 = s % N_SLICE;
      const fb: i32 = fl * 18, sb: i32 = sl * 18;
      for (let m: i32 = 0; m < 18; m++) {
        const ns: i32 = flipMove[fb + m] * N_SLICE + sliceMove[sb + m];
        if (flipSlicePrune[ns] < 0) { flipSlicePrune[ns] = d; q[tail++] = ns; }
      }
    }
  }
}
function buildSliceTwistPrune(): void {
  const N: i32 = N_TWIST * N_SLICE;
  sliceTwistPrune = new Int8Array(N);
  sliceTwistPrune.fill(-1);
  sliceTwistPrune[SLICE_SOLVED] = 0;
  const q = new Int32Array(N);
  let head: i32 = 0, tail: i32 = 0;
  q[tail++] = SLICE_SOLVED;
  let d: i32 = 0;
  while (head < tail) {
    d++;
    const levelEnd: i32 = tail;
    while (head < levelEnd) {
      const s: i32 = q[head++];
      const tw: i32 = s / N_SLICE;
      const sl: i32 = s % N_SLICE;
      const tb: i32 = tw * 18, sb: i32 = sl * 18;
      for (let m: i32 = 0; m < 18; m++) {
        const ns: i32 = twistMove[tb + m] * N_SLICE + sliceMove[sb + m];
        if (sliceTwistPrune[ns] < 0) { sliceTwistPrune[ns] = d; q[tail++] = ns; }
      }
    }
  }
}
function buildTwistFlipPrune(): void {
  const N: i32 = N_TWIST * N_FLIP;
  twistFlipPrune = new Int8Array(N);
  twistFlipPrune.fill(-1);
  twistFlipPrune[0] = 0;
  const q = new Int32Array(N);
  let head: i32 = 0, tail: i32 = 0;
  q[tail++] = 0;
  let d: i32 = 0;
  while (head < tail) {
    d++;
    const levelEnd: i32 = tail;
    while (head < levelEnd) {
      const s: i32 = q[head++];
      const tw: i32 = s / N_FLIP;
      const fl: i32 = s % N_FLIP;
      const tb: i32 = tw * 18, fb: i32 = fl * 18;
      for (let m: i32 = 0; m < 18; m++) {
        const ns: i32 = twistMove[tb + m] * N_FLIP + flipMove[fb + m];
        if (twistFlipPrune[ns] < 0) { twistFlipPrune[ns] = d; q[tail++] = ns; }
      }
    }
  }
}
export function buildTables(): void {
  initCnk();
  buildMoveTables();
  buildTwistMove();
  buildFlipMove();
  buildSliceMove();
  buildCornerMove();
  buildEdgeMove();
  buildSlicePermMove();
  twistPrune = bfsPrune(N_TWIST, 18, twistMove, 0);
  flipPrune = bfsPrune(N_FLIP, 18, flipMove, 0);
  slicePrune = bfsPrune(N_SLICE, 18, sliceMove, SLICE_SOLVED);
  buildFlipSlicePrune();
  buildSliceTwistPrune();
  cornerPrune = bfsPrune(N_CP, 10, cornerMove, 0);
  edgePrune = bfsPrune(N_EP, 10, edgeMove, 0);
  slicePermPrune = bfsPrune(N_SP, 10, slicePermMove, 0);
}

// ---------------- search ----------------
let nodes: i32 = 0;
let nodeBudget: i32 = 0;
let levelNodeLimit: i32 = 0;
let bestLen: i32 = 99;
let bestSeqLen: i32 = 0;
let mapBackMode: i32 = 0;
let verifyFailures: i32 = 0;
let p2Len: i32 = 0;
let outLen: i32 = 0;

function phase2DFS(cp: i32, ep: i32, sp: i32, depth: i32, maxDepth: i32, lastFace: i32): bool {
  if (nodes > nodeBudget || nodes > levelNodeLimit) return false;
  nodes++;
  const h: i32 = max3(unchecked(cornerPrune[cp]), unchecked(edgePrune[ep]), unchecked(slicePermPrune[sp]));
  if (depth + h > maxDepth) return false;
  if (cp == 0 && ep == 0 && sp == 0) { p2Len = depth; return true; }
  if (depth == maxDepth) return false;
  for (let mi: i32 = 0; mi < 10; mi++) {
    const m: i32 = G1_MOVES[mi];
    const f: i32 = m / 3;
    if (f == lastFace || f == lastFace - 3) continue;
    const ncp: i32 = unchecked(cornerMove[cp * 10 + mi]);
    const nep: i32 = unchecked(edgeMove[ep * 10 + mi]);
    const nsp: i32 = unchecked(slicePermMove[sp * 10 + mi]);
    p2Buf[depth] = m;
    if (phase2DFS(ncp, nep, nsp, depth + 1, maxDepth, f)) return true;
  }
  return false;
}
function phase2Solve(cp: i32, ep: i32, sp: i32, maxDepth: i32): i32 {
  const lb: i32 = max3(unchecked(cornerPrune[cp]), unchecked(edgePrune[ep]), unchecked(slicePermPrune[sp]));
  for (let d: i32 = lb; d <= maxDepth; d++) {
    p2Len = 0;
    if (phase2DFS(cp, ep, sp, 0, d, -1)) return p2Len;
    if (nodes > nodeBudget || nodes > levelNodeLimit) return -1;
  }
  return -1;
}
function buildMapped(total: i32): void {
  if (mapBackMode == 0) {
    for (let i: i32 = 0; i < total; i++) candSeq[i] = rawSeq[i];
  } else if (mapBackMode == 1) {
    for (let i: i32 = 0; i < total; i++) {
      const m: i32 = rawSeq[total - 1 - i];
      candSeq[i] = (m / 3) * 3 + INV_POWER[m % 3];
    }
  } else if (mapBackMode == 2) {
    for (let i: i32 = 0; i < total; i++) {
      const m: i32 = rawSeq[i];
      candSeq[i] = ROT_Z_MOVE_MAP[m / 3] * 3 + (m % 3);
    }
  } else if (mapBackMode == 3) {
    for (let i: i32 = 0; i < total; i++) {
      const m: i32 = rawSeq[total - 1 - i];
      const inv: i32 = (m / 3) * 3 + INV_POWER[m % 3];
      candSeq[i] = ROT_Z_MOVE_MAP[inv / 3] * 3 + (inv % 3);
    }
  } else if (mapBackMode == 4) {
    for (let i: i32 = 0; i < total; i++) {
      const m: i32 = rawSeq[i];
      candSeq[i] = ROT_X_MOVE_MAP[m / 3] * 3 + (m % 3);
    }
  } else {
    for (let i: i32 = 0; i < total; i++) {
      const m: i32 = rawSeq[total - 1 - i];
      const inv: i32 = (m / 3) * 3 + INV_POWER[m % 3];
      candSeq[i] = ROT_X_MOVE_MAP[inv / 3] * 3 + (inv % 3);
    }
  }
}
function phase1DFS(tw: i32, fl: i32, sl: i32, depth: i32, target: i32, lastFace: i32): void {
  if (nodes > nodeBudget || nodes > levelNodeLimit) return;
  nodes++;
  const h: i32 = max2(unchecked(flipSlicePrune[fl * N_SLICE + sl]), unchecked(sliceTwistPrune[tw * N_SLICE + sl]));
  if (depth + h > target) return;
  if (depth == target) {
    if (tw == 0 && fl == 0 && sl == SLICE_SOLVED) {
      const lastMove: i32 = depth > 0 ? curSeq[depth - 1] : -1;
      if (lastMove < 0 || IN_G1[lastMove] == 0) {
        copyCubie(varCp, varCo, varEp, varEo, workCp, workCo, workEp, workEo);
        for (let i: i32 = 0; i < target; i++) applyMoveInPlace(workCp, workCo, workEp, workEo, curSeq[i]);
        const cp: i32 = cornerPermOf(workCp);
        const ep: i32 = edgePermOf(workEp);
        const sp: i32 = slicePermOf(workEp);
        const limit: i32 = min2(18, bestLen - 1 - target);
        if (limit >= 0) {
          const s2len: i32 = phase2Solve(cp, ep, sp, limit);
          if (s2len >= 0) {
            const total: i32 = target + s2len;
            if (total < bestLen) {
              for (let i: i32 = 0; i < target; i++) rawSeq[i] = curSeq[i];
              for (let i: i32 = 0; i < s2len; i++) rawSeq[target + i] = p2Buf[i];
              buildMapped(total);
              if (verifySolvesOrig(candSeq, total)) {
                bestLen = total;
                bestSeqLen = total;
                for (let i: i32 = 0; i < total; i++) bestSeq[i] = candSeq[i];
              } else {
                verifyFailures++;
              }
            }
          }
        }
      }
    }
    return;
  }
  for (let m: i32 = 0; m < 18; m++) {
    const f: i32 = m / 3;
    if (f == lastFace || f == lastFace - 3) continue;
    const ntw: i32 = unchecked(twistMove[tw * 18 + m]);
    const nfl: i32 = unchecked(flipMove[fl * 18 + m]);
    const nsl: i32 = unchecked(sliceMove[sl * 18 + m]);
    curSeq[depth] = m;
    phase1DFS(ntw, nfl, nsl, depth + 1, target, f);
    if (nodes > nodeBudget || nodes > levelNodeLimit) return;
    if (bestLen <= target + 1) return;
  }
}
function solveVariant(): void {
  if (nodes > nodeBudget) return;
  if (STOP_LEN > 0 && bestLen <= STOP_LEN) return;
  const tw0: i32 = twistOf(varCo);
  const fl0: i32 = flipOf(varEo);
  const sl0: i32 = sliceOf(varEp);
  const lb1: i32 = max2(unchecked(flipSlicePrune[fl0 * N_SLICE + sl0]), unchecked(sliceTwistPrune[tw0 * N_SLICE + sl0]));
  for (let d1: i32 = lb1; d1 <= PHASE1_MAX; d1++) {
    levelNodeLimit = nodes + max2(500000, (nodeBudget - nodes) / 5);
    phase1DFS(tw0, fl0, sl0, 0, d1, -1);
    if (nodes > nodeBudget) break;
    if (bestLen <= d1 + 1) break;
    if (bestLen <= EXIT_LEN && d1 >= 11) break;
  }
}
function solveCube(): void {
  nodes = 0;
  nodeBudget = totalBudget;
  bestLen = 99;
  bestSeqLen = 0;
  verifyFailures = 0;
  // variant 0: identity
  copyCubie(origCp, origCo, origEp, origEo, varCp, varCo, varEp, varEo);
  mapBackMode = 0;
  solveVariant();
  // variant 1: inverse
  if (nodes <= nodeBudget && !(STOP_LEN > 0 && bestLen <= STOP_LEN)) {
    invertCubeInto(origCp, origCo, origEp, origEo, varCp, varCo, varEp, varEo);
    mapBackMode = 1;
    solveVariant();
  }
  // variant 2: rotZ
  if (nodes <= nodeBudget && !(STOP_LEN > 0 && bestLen <= STOP_LEN)) {
    rotateCubeInto(origCp, origCo, origEp, origEo, ROT_Z_CP, ROT_Z_CO, ROT_Z_EP, ROT_Z_EO, varCp, varCo, varEp, varEo);
    mapBackMode = 2;
    solveVariant();
  }
  // variant 3: invert(rotZ)
  if (nodes <= nodeBudget && !(STOP_LEN > 0 && bestLen <= STOP_LEN)) {
    rotateCubeInto(origCp, origCo, origEp, origEo, ROT_Z_CP, ROT_Z_CO, ROT_Z_EP, ROT_Z_EO, tmp2Cp, tmp2Co, tmp2Ep, tmp2Eo);
    invertCubeInto(tmp2Cp, tmp2Co, tmp2Ep, tmp2Eo, varCp, varCo, varEp, varEo);
    mapBackMode = 3;
    solveVariant();
  }
  // variant 4: rotX
  if (nodes <= nodeBudget && !(STOP_LEN > 0 && bestLen <= STOP_LEN)) {
    rotateCubeInto(origCp, origCo, origEp, origEo, ROT_X_CP, ROT_X_CO, ROT_X_EP, ROT_X_EO, varCp, varCo, varEp, varEo);
    mapBackMode = 4;
    solveVariant();
  }
  // variant 5: invert(rotX)
  if (nodes <= nodeBudget && !(STOP_LEN > 0 && bestLen <= STOP_LEN)) {
    rotateCubeInto(origCp, origCo, origEp, origEo, ROT_X_CP, ROT_X_CO, ROT_X_EP, ROT_X_EO, tmp2Cp, tmp2Co, tmp2Ep, tmp2Eo);
    invertCubeInto(tmp2Cp, tmp2Co, tmp2Ep, tmp2Eo, varCp, varCo, varEp, varEo);
    mapBackMode = 5;
    solveVariant();
  }
}

// ---------------- exports ----------------
export function setBudget(b: i32): void { totalBudget = b; }
export function getInputPtr(): usize { return inBuf.dataStart; }
export function getOutputPtr(): usize { return outBuf.dataStart; }
export function getOutputLen(): i32 { return outLen; }
export function getNodes(): i32 { return nodes; }
export function getVerifyFailures(): i32 { return verifyFailures; }
export function solve(): i32 {
  for (let i: i32 = 0; i < 8; i++) { origCp[i] = inBuf[i]; origCo[i] = inBuf[8 + i]; }
  for (let i: i32 = 0; i < 12; i++) { origEp[i] = inBuf[16 + i]; origEo[i] = inBuf[28 + i]; }
  solveCube();
  if (bestSeqLen == 0) { outLen = 0; return 0; }
  for (let i: i32 = 0; i < bestSeqLen; i++) outBuf[i] = bestSeq[i];
  outLen = bestSeqLen;
  return 1;
}
