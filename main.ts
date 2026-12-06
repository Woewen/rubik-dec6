// WASM two-phase Rubik's Cube solver.
// The search core is compiled to WebAssembly (AssemblyScript, src/solver.ts);
// this file handles I/O: facelet parsing, loading the .wasm, and writing
// solution files. Node 22, standard library only.
// Deterministic: fixed node budget, never the wall clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';

const HERE = dirname(fileURLToPath(import.meta.url));

// ---------------- Facelet -> cubie (same model as the TS solver) ----------------
const CORNER_FACELET: number[][] = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET: number[][] = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

interface Cubie { cp: number[]; co: number[]; ep: number[]; eo: number[]; }

function fromFacelets(s: string): Cubie | null {
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== 'URFDLB'[i]) return null;
  const cp = new Array(8); const co = new Array(8);
  const ep = new Array(12); const eo = new Array(12);
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c0 = s[CORNER_FACELET[i][ori]];
    const c1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) {
      if (CORNER_COLOR[k][0] === c0 && CORNER_COLOR[k][1] === c1 && CORNER_COLOR[k][2] === c2) { j = k; break; }
    }
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j; co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]]; const b = s[EDGE_FACELET[i][1]];
    let j = -1; let o = 0;
    for (let k = 0; k < 12; k++) {
      if (EDGE_COLOR[k][0] === a && EDGE_COLOR[k][1] === b) { j = k; o = 0; break; }
    }
    if (j < 0) {
      for (let k = 0; k < 12; k++) {
        if (EDGE_COLOR[k][0] === b && EDGE_COLOR[k][1] === a) { j = k; o = 1; break; }
      }
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}

const MOVE_NAME = (m: number): string => 'URFDLB'[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------- main ----------------
const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const wasmBuf = readFileSync(join(HERE, 'solver.wasm'));
let wasmMemory: WebAssembly.Memory | null = null;
function decodeAsString(ptr: number): string {
  if (!wasmMemory || ptr === 0) return '';
  const mem = new Uint8Array(wasmMemory.buffer);
  const len = new DataView(wasmMemory.buffer).getInt32(ptr - 4, true);
  let s = '';
  for (let i = 0; i < len; i++) s += String.fromCharCode(mem[ptr + i * 2] | (mem[ptr + i * 2 + 1] << 8));
  return s;
}
const { instance } = await WebAssembly.instantiate(wasmBuf, {
  env: {
    abort(msgPtr: number, filePtr: number, line: number, col: number) {
      throw new Error(`wasm abort: ${decodeAsString(msgPtr)} at ${decodeAsString(filePtr)}:${line}:${col}`);
    },
  },
});
const wasm = instance.exports as any;
const memory = wasm.memory as WebAssembly.Memory;
wasmMemory = memory;
wasm.buildTables();

const inPtr = wasm.getInputPtr() as number;
const outPtr = wasm.getOutputPtr() as number;

for (const id of readdirSync(IN_DIR).sort()) {
  const facelets = readFileSync(join(IN_DIR, id, 'cube.txt'), 'utf8').trim();
  const cube = fromFacelets(facelets);
  if (cube === null) throw new Error('bad cube ' + id);
  const inView = new Uint8Array(memory.buffer, inPtr, 40);
  for (let i = 0; i < 8; i++) { inView[i] = cube.cp[i]; inView[8 + i] = cube.co[i]; }
  for (let i = 0; i < 12; i++) { inView[16 + i] = cube.ep[i]; inView[28 + i] = cube.eo[i]; }
  const ok = wasm.solve() as number;
  if (ok !== 1) throw new Error('no solution for ' + id);
  const len = wasm.getOutputLen() as number;
  const outView = new Uint8Array(memory.buffer, outPtr, len);
  const moves: string[] = [];
  for (let i = 0; i < len; i++) moves.push(MOVE_NAME(outView[i]));
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  writeFileSync(join(OUT_DIR, id, 'solution.txt'), moves.join(' ') + '\n');
}
