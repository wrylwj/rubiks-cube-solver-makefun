// A Rubik's Cube solver for make.fun's rubiks-cube-solver-01, written from scratch for this bounty.
//
// Approach: Herbert Kociemba's two-phase algorithm, run exhaustively for short answers.
// Phase 1 drives the cube into the subgroup H = <U, D, R2, F2, L2, B2>; phase 2 finishes inside it.
//
//  - The phase-1 pruning table covers the whole coordinate (edge flip x middle-slice position x
//    corner twist), reduced by the 16 symmetries that keep the U/D axis: 64430 x 2187 bytes,
//    breadth-first filled to depth 8 at start-up (entries beyond hold 9, still a lower bound).
//  - Each cube is searched in six views: three choices of the phase-1 axis, each on the cube
//    and on its inverse.
//  - A phase-1 path is also pruned with the same table read on the other two axes: the whole
//    solution must be shorter than the best known one, so those distances bound it too.
//  - The ten cubes share one budget, counted in search nodes. The next piece of work always
//    goes to the cube whose next phase-1 depth is cheap and whose answer is still long.
//
// The search never reads a clock or a random number, so two runs answer byte for byte the same.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- the cube model

const FACES = 'URFDLB';

// Corners URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB; edges UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR.
const URF = 0, UFL = 1, ULB = 2, UBR = 3, DFR = 4, DLF = 5, DBL = 6, DRB = 7;
const UR = 0, UF = 1, UL = 2, UB = 3, DR = 4, DF = 5, DL = 6, DB = 7, FR = 8, FL = 9, BL = 10, BR = 11;

const faceletIndex = (face: string, n: number): number => 9 * FACES.indexOf(face) + n - 1;
// The three facelets of each corner position, in the order their colours are listed in CORNER_COLOR.
const CORNER_FACELET: number[][] = [
  [faceletIndex('U', 9), faceletIndex('R', 1), faceletIndex('F', 3)],
  [faceletIndex('U', 7), faceletIndex('F', 1), faceletIndex('L', 3)],
  [faceletIndex('U', 1), faceletIndex('L', 1), faceletIndex('B', 3)],
  [faceletIndex('U', 3), faceletIndex('B', 1), faceletIndex('R', 3)],
  [faceletIndex('D', 3), faceletIndex('F', 9), faceletIndex('R', 7)],
  [faceletIndex('D', 1), faceletIndex('L', 9), faceletIndex('F', 7)],
  [faceletIndex('D', 7), faceletIndex('B', 9), faceletIndex('L', 7)],
  [faceletIndex('D', 9), faceletIndex('R', 9), faceletIndex('B', 7)],
];
const EDGE_FACELET: number[][] = [
  [faceletIndex('U', 6), faceletIndex('R', 2)],
  [faceletIndex('U', 8), faceletIndex('F', 2)],
  [faceletIndex('U', 4), faceletIndex('L', 2)],
  [faceletIndex('U', 2), faceletIndex('B', 2)],
  [faceletIndex('D', 6), faceletIndex('R', 8)],
  [faceletIndex('D', 2), faceletIndex('F', 8)],
  [faceletIndex('D', 4), faceletIndex('L', 8)],
  [faceletIndex('D', 8), faceletIndex('B', 8)],
  [faceletIndex('F', 6), faceletIndex('R', 4)],
  [faceletIndex('F', 4), faceletIndex('L', 6)],
  [faceletIndex('B', 6), faceletIndex('L', 4)],
  [faceletIndex('B', 4), faceletIndex('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The six quarter turns, clockwise as seen looking at the face. For each, cp[to] is the
// position the cubie now at `to` came from, co[to] the twist it gains arriving there; same for
// the edges. Derived from the cube's geometry (a turn is a 90-degree rotation of one layer).
const BASIC: { cp: number[]; co: number[]; ep: number[]; eo: number[] }[] = [
  { cp: [UBR, URF, UFL, ULB, DFR, DLF, DBL, DRB], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UB, UR, UF, UL, DR, DF, DL, DB, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [DFR, UFL, ULB, URF, DRB, DLF, DBL, UBR], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [FR, UF, UL, UB, BR, DF, DL, DB, DR, FL, BL, UR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [UFL, DLF, ULB, UBR, URF, DFR, DBL, DRB], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [UR, FL, UL, UB, DR, FR, DL, DB, UF, DF, BL, BR], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [URF, UFL, ULB, UBR, DLF, DBL, DRB, DFR], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UR, UF, UL, UB, DF, DL, DB, DR, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, ULB, DBL, UBR, DFR, UFL, DLF, DRB], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [UR, UF, BL, UB, DR, DF, FL, DB, FR, UL, DL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, UFL, UBR, DRB, DFR, DLF, ULB, DBL], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [UR, UF, UL, BR, DR, DF, DL, BL, FR, FL, UB, DB], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

/** A cube as cubies: cp/co for the 8 corners, ep/eo for the 12 edges. */
class Cube {
  cp: number[];
  co: number[];
  ep: number[];
  eo: number[];
  constructor() {
    this.cp = [0, 1, 2, 3, 4, 5, 6, 7];
    this.co = [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    this.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }
  toFacelets(): string {
    const out = new Array<string>(54);
    for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
    for (let i = 0; i < 8; i++)
      for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + this.co[i]) % 3]] = CORNER_COLOR[this.cp[i]][n];
    for (let i = 0; i < 12; i++)
      for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + this.eo[i]) % 2]] = EDGE_COLOR[this.ep[i]][n];
    return out.join('');
  }
  /** The cube a facelet string names, or null when it names none a cube can be in. */
  static fromFacelets(s: string): Cube | null {
    if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
    for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
    const c = new Cube();
    const seenC = new Set<number>();
    for (let i = 0; i < 8; i++) {
      let ori = 0;
      while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
      if (ori === 3) return null;
      const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
      const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
      const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
      if (j < 0 || seenC.has(j)) return null;
      seenC.add(j);
      c.cp[i] = j;
      c.co[i] = ori;
    }
    const seenE = new Set<number>();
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
      c.ep[i] = j;
      c.eo[i] = o;
    }
    if (c.toFacelets() !== s) return null;
    return c;
  }
}

const moveName = (m: number): string => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------- cubie arithmetic and symmetries

type Cubies = { cp: number[]; co: number[]; ep: number[]; eo: number[] };

/** The product a * b. Corner orientations 3..5 mark a mirrored cube (only symmetries use them). */
function mul(a: Cubies, b: Cubies): Cubies {
  const cp: number[] = [], co: number[] = [], ep: number[] = [], eo: number[] = [];
  for (let i = 0; i < 8; i++) {
    cp[i] = a.cp[b.cp[i]];
    const x = a.co[b.cp[i]];
    const y = b.co[i];
    if (x < 3 && y < 3) co[i] = (x + y) % 3;
    else if (x < 3) co[i] = x + y >= 6 ? x + y - 3 : x + y;
    else if (y < 3) co[i] = x - y < 3 ? x - y + 3 : x - y;
    else co[i] = (x - y + 3) % 3;
  }
  for (let i = 0; i < 12; i++) {
    ep[i] = a.ep[b.ep[i]];
    eo[i] = (a.eo[b.ep[i]] + b.eo[i]) & 1;
  }
  return { cp, co, ep, eo };
}
const same = (a: Cubies, b: Cubies): boolean =>
  a.cp.join() === b.cp.join() && a.co.join() === b.co.join() && a.ep.join() === b.ep.join() && a.eo.join() === b.eo.join();

const ID: Cubies = new Cube();
const ZERO8 = [0, 0, 0, 0, 0, 0, 0, 0];
const ZERO12 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
// Kociemba's symmetry generators: half turn about F, quarter turn about U, left-right mirror,
// and the third turn about the URF corner that exchanges the three axes.
const S_F2: Cubies = { cp: [5, 4, 7, 6, 1, 0, 3, 2], co: ZERO8, ep: [6, 5, 4, 7, 2, 1, 0, 3, 9, 8, 11, 10], eo: ZERO12 };
const S_U4: Cubies = { cp: [3, 0, 1, 2, 7, 4, 5, 6], co: ZERO8, ep: [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10], eo: [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] };
const S_LR: Cubies = { cp: [1, 0, 3, 2, 5, 4, 7, 6], co: [3, 3, 3, 3, 3, 3, 3, 3], ep: [2, 1, 0, 3, 6, 5, 4, 7, 9, 8, 11, 10], eo: ZERO12 };
const S_URF: Cubies = { cp: [0, 4, 5, 1, 3, 7, 6, 2], co: [1, 2, 1, 2, 2, 1, 2, 1], ep: [1, 8, 5, 9, 3, 11, 7, 10, 0, 4, 6, 2], eo: [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1] };

/** The 16 symmetries that keep the U/D axis, and their inverses. */
const SYMS: Cubies[] = [];
for (let f = 0, s = ID; f < 2; f++, s = mul(s, S_F2))
  for (let u = 0, t = s; u < 4; u++, t = mul(t, S_U4))
    for (let l = 0, v = t; l < 2; l++, v = mul(v, S_LR)) SYMS.push(v);
const SINV: Cubies[] = SYMS.map((s) => SYMS.find((t) => same(mul(s, t), ID))!);

/** The 18 moves as cubies, numbered face * 3 + power. */
const MV: Cubies[] = [];
for (let f = 0; f < 6; f++) {
  let c: Cubies = ID;
  for (let p = 0; p < 3; p++) {
    c = mul(c, BASIC[f]);
    MV.push(c);
  }
}

/** The cube seen with axis a (0, 1, 2) as the phase-1 axis. */
const S_URF2 = mul(S_URF, S_URF);
const ROT = [ID, S_URF, S_URF2];
const ROT_INV = [ID, S_URF2, S_URF];
const view = (c: Cubies, a: number): Cubies => mul(mul(ROT_INV[a], c), ROT[a]);
/** AXIS_MOVE[a][m]: what move m becomes in view a. */
const AXIS_MOVE: Int32Array[] = [0, 1, 2].map((a) => Int32Array.from(MV.map((m) => {
  const x = view(m, a);
  return MV.findIndex((y) => same(y, x));
})));
const AM1 = AXIS_MOVE[1];
const AM2 = AXIS_MOVE[2];

// ---------------------------------------------------------------- phase-1 coordinates

const N_SLICE = 495;
const N_FLIP = 2048;
const NT = 2187; // corner twists
const N_FS = N_SLICE * N_FLIP;
const N_CLASS = 64430; // flip x slice classes under the 16 symmetries

/** Which 4 positions hold the middle-layer edges, numbered so the solved set is 0. */
const sliceMasks: number[] = [];
for (let m = 4095; m >= 0; m--) {
  let c = 0;
  for (let i = 0; i < 12; i++) c += (m >> i) & 1;
  if (c === 4) sliceMasks.push(m);
}
const sliceOfMask = new Int16Array(4096);
sliceMasks.forEach((m, i) => (sliceOfMask[m] = i));

/** A cube with the given slice and flip coordinates (a flipslice value is slice * 2048 + flip). */
function flipSliceCube(fs: number): Cubies {
  const mask = sliceMasks[fs >> 11];
  const ep: number[] = [], eo: number[] = [];
  let inSlice = 8, outside = 0, parity = 0;
  for (let i = 0; i < 12; i++) ep[i] = (mask >> i) & 1 ? inSlice++ : outside++;
  for (let i = 0; i < 11; i++) {
    eo[i] = (fs >> i) & 1;
    parity ^= eo[i];
  }
  eo[11] = parity;
  return { cp: ID.cp, co: ID.co, ep, eo };
}
const sliceOf = (ep: number[]): number => {
  let m = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) m |= 1 << i;
  return sliceOfMask[m];
};
const flipOf = (eo: number[]): number => {
  let v = 0;
  for (let i = 0; i < 11; i++) v |= eo[i] << i;
  return v;
};
function twistCube(t: number): Cubies {
  const co: number[] = [];
  let sum = 0;
  for (let i = 0; i < 7; i++) {
    co[i] = t % 3;
    sum += co[i];
    t = (t / 3) | 0;
  }
  co[7] = (3 - (sum % 3)) % 3;
  return { cp: ID.cp, co, ep: ID.ep, eo: ID.eo };
}
const twistOf = (co: number[]): number => {
  let v = 0;
  for (let i = 6; i >= 0; i--) v = v * 3 + co[i];
  return v;
};

const sliceMove = new Int32Array(N_SLICE * 18);
const flipMove = new Int32Array(N_FLIP * 18);
const twistMove = new Int32Array(NT * 18);
for (let s = 0; s < N_SLICE; s++) {
  const c = flipSliceCube(s << 11);
  for (let m = 0; m < 18; m++) sliceMove[s * 18 + m] = sliceOf(mul(c, MV[m]).ep);
}
for (let f = 0; f < N_FLIP; f++) {
  const c = flipSliceCube(f);
  for (let m = 0; m < 18; m++) flipMove[f * 18 + m] = flipOf(mul(c, MV[m]).eo);
}
for (let t = 0; t < NT; t++) {
  const c = twistCube(t);
  for (let m = 0; m < 18; m++) twistMove[t * 18 + m] = twistOf(mul(c, MV[m]).co);
}

// fsInfo[fs] = class * 16 + s, where symmetry s takes fs to the class representative.
const fsInfo = new Int32Array(N_FS).fill(-1);
const classRep = new Int32Array(N_CLASS);
const classSelf = new Int32Array(N_CLASS); // bit s set: symmetry s fixes the representative
{
  let n = 0;
  for (let fs = 0; fs < N_FS; fs++) {
    if (fsInfo[fs] >= 0) continue;
    const rep = flipSliceCube(fs);
    classRep[n] = fs;
    for (let s = 0; s < 16; s++) {
      // the edges of SINV[s] * rep * SYMS[s], computed without allocating
      const a = SINV[s], b = SYMS[s];
      let mask = 0, flip = 0;
      for (let i = 0; i < 12; i++) {
        const j = b.ep[i];
        const e = rep.ep[j];
        if (a.ep[e] >= 8) mask |= 1 << i;
        if (i < 11) flip |= (a.eo[e] ^ rep.eo[j] ^ b.eo[i]) << i;
      }
      const y = sliceOfMask[mask] * N_FLIP + flip;
      if (y === fs) classSelf[n] |= 1 << s;
      if (fsInfo[y] < 0) fsInfo[y] = n * 16 + s;
    }
    n++;
  }
}
// twistConj[t * 16 + s] = twist of SYMS[s] * t * SINV[s]
const twistConj = new Int32Array(NT * 16);
for (let t = 0; t < NT; t++) {
  const c = twistCube(t);
  for (let s = 0; s < 16; s++) twistConj[t * 16 + s] = twistOf(mul(mul(SYMS[s], c), SINV[s]).co);
}

// ---------------------------------------------------------------- phase-1 pruning table

/** Distances are exact up to DEPTH; every other entry holds DEPTH + 1. */
const DEPTH = 8;
const prun = new Uint8Array(N_CLASS * NT).fill(255);
{
  const base = new Int32Array(18);
  const sym = new Int32Array(18);
  let ready = -1; // the class whose 18 neighbours are in base and sym
  /** Gives every unfilled neighbour of entry (class c, twist t) the distance d. */
  const expand = (c: number, t: number, d: number, filled: number[] | null): void => {
    if (ready !== c) {
      ready = c;
      const fs = classRep[c];
      for (let m = 0; m < 18; m++) {
        const info = fsInfo[sliceMove[(fs >> 11) * 18 + m] * N_FLIP + flipMove[(fs & 2047) * 18 + m]];
        base[m] = info >> 4;
        sym[m] = info & 15;
      }
    }
    for (let m = 0; m < 18; m++) {
      const t2 = twistConj[twistMove[t * 18 + m] * 16 + sym[m]];
      const j = base[m] * NT + t2;
      if (prun[j] !== 255) continue;
      prun[j] = d;
      filled?.push(j);
      // a symmetric class holds the same position under several twists
      const self = classSelf[base[m]];
      if (self !== 1)
        for (let s = 1; s < 16; s++)
          if ((self >> s) & 1) {
            const j2 = base[m] * NT + twistConj[t2 * 16 + s];
            if (prun[j2] === 255) {
              prun[j2] = d;
              filled?.push(j2);
            }
          }
    }
  };
  // The shallow levels are tiny, so they are walked as lists; the deep ones by scanning.
  const LISTED = 6;
  const start = (fsInfo[0] >> 4) * NT;
  prun[start] = 0;
  let frontier = [start];
  for (let d = 1; d <= LISTED; d++) {
    const next: number[] = [];
    for (const i of frontier) expand((i / NT) | 0, i % NT, d, next);
    frontier = next;
  }
  for (let d = LISTED + 1; d <= DEPTH; d++)
    for (let c = 0; c < N_CLASS; c++)
      for (let t = 0; t < NT; t++) if (prun[c * NT + t] === d - 1) expand(c, t, d, null);
  for (let i = 0; i < prun.length; i++) if (prun[i] === 255) prun[i] = DEPTH + 1;
}

// ---------------------------------------------------------------- phase-2 tables

/** Rank of the permutation p[off .. off + n - 1]. */
const permIndex = (p: ArrayLike<number>, off: number, n: number): number => {
  let r = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[off + j] < p[off + i]) c++;
    r = r * (n - i) + c;
  }
  return r;
};
const permOf = (index: number, n: number): number[] => {
  const code: number[] = [];
  for (let i = n - 1; i >= 0; i--) {
    code[i] = index % (n - i);
    index = (index / (n - i)) | 0;
  }
  const pool = Array.from({ length: n }, (_, i) => i);
  return code.map((c) => pool.splice(c, 1)[0]);
};

/** Phase 2's moves: U, U2, U', R2, F2, D, D2, D', L2, B2. */
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_H = new Uint8Array(18);
const K2 = new Int32Array(18).fill(-1);
MOVES2.forEach((m, k) => {
  IN_H[m] = 1;
  K2[m] = k;
});

const cpMove = new Uint16Array(40320 * 18); // corner permutation
const udMove = new Uint16Array(40320 * 10); // permutation of the 8 U and D edges
const spMove = new Uint8Array(24 * 10); // permutation of the 4 slice edges
for (let i = 0; i < 40320; i++) {
  const p = permOf(i, 8);
  for (let m = 0; m < 18; m++) cpMove[i * 18 + m] = permIndex(MV[m].cp.map((f) => p[f]), 0, 8);
  const e = p.concat([8, 9, 10, 11]);
  for (let k = 0; k < 10; k++) udMove[i * 10 + k] = permIndex(MV[MOVES2[k]].ep.map((f) => e[f]), 0, 8);
}
for (let i = 0; i < 24; i++) {
  const e = [0, 1, 2, 3, 4, 5, 6, 7].concat(permOf(i, 4).map((x) => x + 8));
  for (let k = 0; k < 10; k++) spMove[i * 10 + k] = permIndex(MV[MOVES2[k]].ep.map((f) => e[f]), 8, 4);
}

/** Exact phase-2 distances of (an 8-permutation, the slice permutation). */
function phase2Table(move: Uint16Array, stride: number, column: number[]): Uint8Array {
  const table = new Uint8Array(40320 * 24).fill(255);
  table[0] = 0;
  let frontier = [0];
  for (let d = 0; frontier.length; d++) {
    const next: number[] = [];
    for (const i of frontier) {
      const a = (i / 24) | 0;
      const b = i % 24;
      for (let k = 0; k < 10; k++) {
        const j = move[a * stride + column[k]] * 24 + spMove[b * 10 + k];
        if (table[j] === 255) {
          table[j] = d + 1;
          next.push(j);
        }
      }
    }
    frontier = next;
  }
  return table;
}
const cpSp = phase2Table(cpMove, 18, MOVES2);
const udSp = phase2Table(udMove, 10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);

// ---------------------------------------------------------------- the search

/**
 * The moves allowed after a move of face `last` (no face twice running; opposite faces only
 * in one order). `last` 6 means no previous move.
 */
const NEXT: Int32Array[] = Array.from({ length: 7 }, (_, last) => {
  const out: number[] = [];
  for (let f = 0; f < 6; f++)
    if (last === 6 || (f !== last && f !== last - 3)) for (let p = 0; p < 3; p++) out.push(f * 3 + p);
  return Int32Array.from(out);
});

type View = { cube: Cubies; coords: number[]; cp: number; h: number };

const path = new Int32Array(40);
let root: View;
let maxLen = 0; // the longest solution still wanted
let phase1Len = 0;
let found = -1; // length of the solution in `path`, or -1
let nodes = 0; // work done, the only measure of the budget
let nodeLimit = 0;

function phase2(depth: number, togo: number, cp: number, ud: number, sp: number, last: number): boolean {
  if (togo === 0) return cp === 0 && ud === 0 && sp === 0;
  const next = NEXT[last];
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    const k2 = K2[m];
    if (k2 < 0) continue;
    nodes++;
    const c = cpMove[cp * 18 + m];
    const s = spMove[sp * 10 + k2];
    if (cpSp[c * 24 + s] > togo - 1) continue;
    const u = udMove[ud * 10 + k2];
    if (udSp[u * 24 + s] > togo - 1) continue;
    path[depth] = m;
    if (phase2(depth + 1, togo - 1, c, u, s, (m / 3) | 0)) return true;
  }
  return false;
}

const edgesA = new Int32Array(12);
const edgesB = new Int32Array(12);
/** A phase-1 solution of length d1 is in `path`: try to finish it within maxLen moves. */
function startPhase2(d1: number): void {
  let cp = root.cp;
  for (let i = 0; i < d1; i++) cp = cpMove[cp * 18 + path[i]];
  const room = maxLen - d1;
  let a = edgesA;
  let b = edgesB;
  for (let j = 0; j < 12; j++) a[j] = root.cube.ep[j];
  for (let i = 0; i < d1; i++) {
    const mv = MV[path[i]].ep;
    for (let j = 0; j < 12; j++) b[j] = a[mv[j]];
    const t = a;
    a = b;
    b = t;
  }
  const sp = permIndex(a, 8, 4);
  if (cpSp[cp * 24 + sp] > room) return;
  const ud = permIndex(a, 0, 8);
  if (udSp[ud * 24 + sp] > room) return;
  const last = d1 ? (path[d1 - 1] / 3) | 0 : 6;
  for (let d2 = Math.max(cpSp[cp * 24 + sp], udSp[ud * 24 + sp]); d2 <= room; d2++)
    if (phase2(d1, d2, cp, ud, sp, last)) {
      found = d1 + d2;
      return;
    }
}

/**
 * Phase 1: (a, at), (b, bt), (c, ct) are the flipslice and twist of the position on the three
 * axes. Axis a must reach H in exactly `togo` more moves; b and c only have to be reachable
 * within the moves the whole solution has left.
 */
function phase1(depth: number, togo: number, a: number, at: number, b: number, bt: number, c: number, ct: number, last: number): void {
  if (togo >= 5 && nodes >= nodeLimit) return;
  const next = NEXT[last];
  const left = togo - 1;
  const all = left + maxLen - phase1Len;
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    // a phase 1 ending in a phase-2 move was already searched with a shorter phase 1
    if (left === 0 && IN_H[m]) continue;
    nodes++;
    const a2 = sliceMove[(a >> 11) * 18 + m] * N_FLIP + flipMove[(a & 2047) * 18 + m];
    const at2 = twistMove[at * 18 + m];
    let i = fsInfo[a2];
    const da = prun[(i >> 4) * NT + twistConj[at2 * 16 + (i & 15)]];
    if (da > left) continue;
    const m1 = AM1[m];
    const b2 = sliceMove[(b >> 11) * 18 + m1] * N_FLIP + flipMove[(b & 2047) * 18 + m1];
    const bt2 = twistMove[bt * 18 + m1];
    i = fsInfo[b2];
    const db = prun[(i >> 4) * NT + twistConj[bt2 * 16 + (i & 15)]];
    if (db > all) continue;
    const m2 = AM2[m];
    const c2 = sliceMove[(c >> 11) * 18 + m2] * N_FLIP + flipMove[(c & 2047) * 18 + m2];
    const ct2 = twistMove[ct * 18 + m2];
    i = fsInfo[c2];
    const dc = prun[(i >> 4) * NT + twistConj[ct2 * 16 + (i & 15)]];
    if (dc > all) continue;
    // the same non-zero distance on all three axes means at least one move more
    if (da === all && db === all && dc === all && all !== 0 && all <= DEPTH) continue;
    path[depth] = m;
    if (left === 0) startPhase2(depth + 1);
    else phase1(depth + 1, left, a2, at2, b2, bt2, c2, ct2, (m / 3) | 0);
    if (found >= 0) return;
  }
}

// ---------------------------------------------------------------- driver

/** Search nodes for the whole set: this, not the clock, fixes the work and so the answers. */
const NODE_BUDGET = 280_000_000;

const inverse = (c: Cubies): Cubies => {
  const r: Cubies = new Cube();
  for (let i = 0; i < 8; i++) {
    r.cp[c.cp[i]] = i;
    r.co[c.cp[i]] = (3 - c.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    r.ep[c.ep[i]] = i;
    r.eo[c.ep[i]] = c.eo[i];
  }
  return r;
};

/** Whether face turns can solve this cube (twist, flip and permutation parity all agree). */
function solvable(c: Cubies): boolean {
  const parity = (p: number[]): number => {
    let s = 0;
    for (let i = 0; i < p.length; i++) for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) s ^= 1;
    return s;
  };
  const sum = (a: number[]): number => a.reduce((x, y) => x + y, 0);
  return sum(c.co) % 3 === 0 && sum(c.eo) % 2 === 0 && parity(c.cp) === parity(c.ep);
}

/** The six views of a cube: views 0..2 of the cube, 3..5 of its inverse. */
function viewsOf(cube: Cubies): View[] {
  const out: View[] = [];
  for (const base of [cube, inverse(cube)])
    for (let a = 0; a < 3; a++) {
      const x = view(base, a);
      const coords: number[] = [];
      for (let b = 0; b < 3; b++) {
        const y = view(x, b);
        coords.push(sliceOf(y.ep) * N_FLIP + flipOf(y.eo), twistOf(y.co));
      }
      const i = fsInfo[coords[0]];
      out.push({ cube: x, coords, cp: permIndex(x.cp, 0, 8), h: prun[(i >> 4) * NT + twistConj[coords[1] * 16 + (i & 15)]] });
    }
  return out;
}

/** A solution of view v, rewritten as a solution of the cube itself. */
function mapBack(moves: number[], v: number): number[] {
  const toOriginal = AXIS_MOVE[v % 3];
  const out = moves.map((m) => toOriginal.indexOf(m));
  if (v < 3) return out;
  return out.reverse().map((m) => m - (m % 3) + (2 - (m % 3)));
}

/** One cube's progress: the best answer so far and the next (phase-1 depth, view) to search. */
type Job = { id: string; views: View[]; best: number; answer: number[]; d1: number; v: number };

function searchAll(jobs: Job[]): void {
  let total = 0;
  for (;;) {
    // Cubes without any answer come first and ignore the budget. Otherwise prefer a shallow
    // next depth (cheap) and a long current answer (likely to improve).
    let job: Job | null = null;
    let rank = Infinity;
    for (const j of jobs) {
      if (j.d1 >= j.best) continue; // every shorter solution has been ruled out
      if (j.best <= 22 && total >= NODE_BUDGET) continue;
      const r = j.d1 - j.best;
      if (r < rank) {
        job = j;
        rank = r;
      }
    }
    if (job === null) return;
    root = job.views[job.v];
    if (root.h <= job.d1) {
      maxLen = job.best - 1;
      phase1Len = job.d1;
      found = -1;
      nodes = 0;
      nodeLimit = job.best <= 22 ? NODE_BUDGET - total : Infinity;
      const [a, at, b, bt, c, ct] = root.coords;
      if (phase1Len === 0) startPhase2(0);
      else phase1(0, phase1Len, a, at, b, bt, c, ct, 6);
      total += nodes;
      if (found >= 0) {
        job.best = found;
        job.answer = mapBack(Array.from(path.subarray(0, found)), job.v);
        continue; // the same view again, now looking for something shorter
      }
    }
    if (++job.v === 6) {
      job.v = 0;
      job.d1++;
    }
  }
}

// These two variables only say where the files are (the local grader's process driver sets
// them); they never change an answer.
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ids = readdirSync(INPUT_DIR).sort();
const jobs: Job[] = [];
for (const id of ids) {
  try {
    const cube = Cube.fromFacelets(readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim());
    if (cube === null || !solvable(cube)) continue;
    jobs.push({ id, views: viewsOf(cube), best: 23, answer: [], d1: 0, v: 0 });
  } catch {
    // an unreadable instance still gets an (empty) answer file below
  }
}
searchAll(jobs);
for (const id of ids) {
  const answer = jobs.find((j) => j.id === id)?.answer ?? [];
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), answer.map(moveName).join(' ') + '\n');
}
