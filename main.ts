// A Rubik's Cube solver for make.fun's rubiks-cube-solver-01, written from scratch for this bounty.
//
// Approach: Herbert Kociemba's two-phase algorithm. Phase 1 drives the cube into the subgroup
// <U, D, R2, F2, L2, B2> (all corners and edges oriented, the four middle-layer edges in the
// middle layer); phase 2 finishes it inside that subgroup, where only half turns of the side
// faces are needed. Both phases are depth-first IDA* searches guided by pruning tables, and the
// search counts nodes, never the clock, so two runs answer byte for byte the same.
//
// To find short answers the solver runs the same search on twelve views of the cube: the
// three choices of which face pair is the phase-1 axis (U/D, F/B, L/R, by whole-cube
// rotations), each as the cube, its inverse, its mirror image and the mirror's inverse,
// and keeps the shortest answer any view finds. The node budget is fixed per view, so the
// work - and therefore the answer - does not depend on machine speed.
//
// The cube model, coordinates and tables below are the standard published Kociemba model
// (facelet order U R F D L B, cubie coordinates, pruning tables built by breadth-first search);
// the code, the search order, the multi-view strategy and the budgeting are this entry's own.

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
  constructor(o?: Cube) {
    this.cp = o ? o.cp.slice() : [0, 1, 2, 3, 4, 5, 6, 7];
    this.co = o ? o.co.slice() : [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = o ? o.ep.slice() : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    this.eo = o ? o.eo.slice() : [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }
  clone(): Cube { return new Cube(this); }
  cornerMultiply(m: { cp: number[]; co: number[] }): Cube {
    const cp = new Array<number>(8);
    const co = new Array<number>(8);
    for (let to = 0; to < 8; to++) {
      const from = m.cp[to];
      cp[to] = this.cp[from];
      co[to] = (this.co[from] + m.co[to]) % 3;
    }
    this.cp = cp;
    this.co = co;
    return this;
  }
  edgeMultiply(m: { ep: number[]; eo: number[] }): Cube {
    const ep = new Array<number>(12);
    const eo = new Array<number>(12);
    for (let to = 0; to < 12; to++) {
      const from = m.ep[to];
      ep[to] = this.ep[from];
      eo[to] = (this.eo[from] + m.eo[to]) % 2;
    }
    this.ep = ep;
    this.eo = eo;
    return this;
  }
  /** Applies move number m (face x 3 + power: 0 quarter, 1 half, 2 counter-quarter). */
  turn(m: number): Cube {
    const face = BASIC[(m / 3) | 0];
    for (let k = 0; k <= m % 3; k++) this.cornerMultiply(face).edgeMultiply(face);
    return this;
  }
  apply(moves: number[]): Cube {
    for (const m of moves) this.turn(m);
    return this;
  }
  isSolved(): boolean {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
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

// ---------------------------------------------------------------- coordinates

const cnk = (n: number, k: number): number => {
  if (n < k) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) {
    s *= i;
    s /= j;
  }
  return s;
};
const factorial = (n: number): number => {
  let r = 1;
  for (let i = 2; i <= n; i++) r *= i;
  return r;
};
const rotateLeft = (a: number[], l: number, r: number): void => {
  const t = a[l];
  for (let i = l; i < r; i++) a[i] = a[i + 1];
  a[r] = t;
};
const rotateRight = (a: number[], l: number, r: number): void => {
  const t = a[r];
  for (let i = r; i > l; i--) a[i] = a[i - 1];
  a[l] = t;
};

/**
 * The index of a slice of the cubies: which positions the cubies `start..end` sit in
 * (a combination) and in what order (a permutation). `fromEnd` counts the combination from
 * the far end of the positions, which is how the middle-layer edges are numbered.
 */
function permutationIndex(corners: boolean, start: number, end: number, fromEnd = false) {
  const span = end - start;
  const maxB = factorial(span + 1);
  const last = corners ? 7 : 11;
  const name = corners ? 'cp' : 'ep';
  const our = new Array<number>(span + 1).fill(0);
  return {
    set(cube: Cube, index: number): Cube {
      for (let i = 0; i <= span; i++) our[i] = i + start;
      let b = index % maxB;
      let a = (index / maxB) | 0;
      const perm = (cube as unknown as Record<string, number[]>)[name];
      for (let i = 0; i <= last; i++) perm[i] = -1;
      for (let j = 1; j <= span; j++) {
        let k = b % (j + 1);
        b = (b / (j + 1)) | 0;
        while (k > 0) {
          rotateRight(our, 0, j);
          k--;
        }
      }
      let x = span;
      if (fromEnd) {
        for (let j = 0; j <= last; j++) {
          const c = cnk(last - j, x + 1);
          if (a - c >= 0) {
            perm[j] = our[span - x];
            a -= c;
            x--;
          }
        }
      } else {
        for (let j = last; j >= 0; j--) {
          const c = cnk(j, x + 1);
          if (a - c >= 0) {
            perm[j] = our[x];
            a -= c;
            x--;
          }
        }
      }
      return cube;
    },
    get(cube: Cube): number {
      const perm = (cube as unknown as Record<string, number[]>)[name];
      for (let i = 0; i <= span; i++) our[i] = -1;
      let a = 0;
      let b = 0;
      let x = 0;
      if (fromEnd) {
        for (let j = last; j >= 0; j--) {
          if (start <= perm[j] && perm[j] <= end) {
            a += cnk(last - j, x + 1);
            our[span - x] = perm[j];
            x++;
          }
        }
      } else {
        for (let j = 0; j <= last; j++) {
          if (start <= perm[j] && perm[j] <= end) {
            a += cnk(j, x + 1);
            our[x] = perm[j];
            x++;
          }
        }
      }
      for (let j = span; j >= 0; j--) {
        let k = 0;
        while (our[j] !== start + j) {
          rotateLeft(our, 0, j);
          k++;
        }
        b = (j + 1) * b + k;
      }
      return a * maxB + b;
    },
  };
}

const COORD = {
  twist: {
    set(cube: Cube, twist: number): Cube {
      let parity = 0;
      for (let i = 6; i >= 0; i--) {
        const ori = twist % 3;
        twist = (twist / 3) | 0;
        cube.co[i] = ori;
        parity += ori;
      }
      cube.co[7] = (3 - (parity % 3)) % 3;
      return cube;
    },
    get(cube: Cube): number {
      let v = 0;
      for (let i = 0; i <= 6; i++) v = 3 * v + cube.co[i];
      return v;
    },
  },
  flip: {
    set(cube: Cube, flip: number): Cube {
      let parity = 0;
      for (let i = 10; i >= 0; i--) {
        const ori = flip % 2;
        flip = (flip / 2) | 0;
        cube.eo[i] = ori;
        parity += ori;
      }
      cube.eo[11] = (2 - (parity % 2)) % 2;
      return cube;
    },
    get(cube: Cube): number {
      let v = 0;
      for (let i = 0; i <= 10; i++) v = 2 * v + cube.eo[i];
      return v;
    },
  },
  URFtoDLF: permutationIndex(true, 0, 5),
  URtoUL: permutationIndex(false, 0, 2),
  UBtoDF: permutationIndex(false, 3, 5),
  URtoDF: permutationIndex(false, 0, 5),
  FRtoBR: permutationIndex(false, 8, 11, true),
};

const cornerParity = (cube: Cube): number => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cube.cp[j] > cube.cp[i]) s++;
  return s % 2;
};

// ---------------------------------------------------------------- tables

const N_TWIST = 2187;
const N_FLIP = 2048;
const N_FRTOBR = 11880;
const N_SLICE = 495;
const N_SLICE2 = 24;
const N_URFTODLF = 20160;
const N_URTODF = 20160;
const N_URTOUL = 1320;
const N_UBTODF = 1320;
const N_PARITY = 2;

// How a move flips the corner parity (a quarter turn of U, F, D, L flips it; R and B do not).
const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];

/** Phase 2's moves: U, U2, U', R2, F2, D, D2, D', L2, B2. */
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;

/**
 * The moves allowed after a move of face `last` (no face twice running; opposite faces only
 * in the order U D, R L, F B, so a sequence and its commute are not both searched).
 * `last` 6 means no previous move.
 */
const NEXT1: Int8Array[] = Array.from({ length: 7 }, (_, last) => {
  const out: number[] = [];
  for (let face = 0; face < 6; face++)
    if (last === 6 || (face !== last && face !== last - 3))
      for (let p = 0; p < 3; p++) out.push(face * 3 + p);
  return Int8Array.from(out);
});
const NEXT2: Int8Array[] = Array.from({ length: 7 }, (_, last) =>
  Int8Array.from(MOVES2.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3))),
);

const T: Record<string, Int32Array | Uint8Array> = {};

/** A move table for one coordinate: table[i * 18 + m] is the coordinate after move m. */
function moveTable(corners: boolean, coord: string, size: number): Int32Array {
  const table = new Int32Array(size * 18);
  const cube = new Cube();
  const apply = corners ? 'cornerMultiply' : 'edgeMultiply';
  const get = (COORD as Record<string, { get: (c: Cube) => number; set: (c: Cube, v: number) => Cube }>)[coord];
  for (let i = 0; i < size; i++) {
    get.set(cube, i);
    for (let j = 0; j < 6; j++) {
      for (let k = 0; k < 3; k++) {
        (cube as unknown as Record<string, (m: { cp: number[]; co: number[]; ep: number[]; eo: number[] }) => Cube>)[apply](BASIC[j]);
        table[i * 18 + j * 3 + k] = get.get(cube);
      }
      (cube as unknown as Record<string, (m: { cp: number[]; co: number[]; ep: number[]; eo: number[] }) => Cube>)[apply](BASIC[j]);
    }
  }
  return table;
}

/** A pruning table by breadth-first search: the fewest moves from the solved coordinate. */
function pruningTable(size: number, moves: number[], next: (i: number, m: number) => number): Uint8Array {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  let done = 1;
  for (let depth = 0; done < size; depth++) {
    for (let i = 0; i < size; i++) {
      if (table[i] !== depth) continue;
      for (const m of moves) {
        const j = next(i, m);
        if (table[j] === 255) {
          table[j] = depth + 1;
          done++;
        }
      }
    }
  }
  return table;
}

/** Builds every table once (about a second); deterministic pure computation. */
function initTables(): void {
  if (T.ready) return;
  T.twist = moveTable(true, 'twist', N_TWIST);
  T.flip = moveTable(false, 'flip', N_FLIP);
  T.FRtoBR = moveTable(false, 'FRtoBR', N_FRTOBR);
  T.URFtoDLF = moveTable(true, 'URFtoDLF', N_URFTODLF);
  T.URtoDF = moveTable(false, 'URtoDF', N_URTODF);
  T.URtoUL = moveTable(false, 'URtoUL', N_URTOUL);
  T.UBtoDF = moveTable(false, 'UBtoDF', N_UBTODF);
  // Merging the two edge slices: only the 336 values each can take inside phase 1's subgroup.
  T.merge = new Int32Array(336 * 336);
  const a = new Cube();
  const b = new Cube();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      COORD.URtoUL.set(a, x);
      COORD.UBtoDF.set(b, y);
      let v = 0;
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) {
            v = -1;
            break;
          }
          b.ep[i] = a.ep[i];
        }
      }
      (T.merge as Int32Array)[x * 336 + y] = v === -1 ? -1 : COORD.URtoDF.get(b);
    }
  }
  const all = Array.from({ length: 18 }, (_, m) => m);
  const twist = T.twist as Int32Array;
  const flip = T.flip as Int32Array;
  const frtobr = T.FRtoBR as Int32Array;
  const urftodlf = T.URFtoDLF as Int32Array;
  const urtodf = T.URtoDF as Int32Array;
  T.sliceTwist = pruningTable(N_SLICE * N_TWIST, all, (i, m) => {
    const slice = i % N_SLICE;
    const tw = (i / N_SLICE) | 0;
    return twist[tw * 18 + m] * N_SLICE + ((frtobr[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceFlip = pruningTable(N_SLICE * N_FLIP, all, (i, m) => {
    const slice = i % N_SLICE;
    const fl = (i / N_SLICE) | 0;
    return flip[fl * 18 + m] * N_SLICE + ((frtobr[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceURFtoDLFParity = pruningTable(N_SLICE2 * N_URFTODLF * N_PARITY, MOVES2, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE2;
    const c = (i / 2 / N_SLICE2) | 0;
    return (urftodlf[c * 18 + m] * N_SLICE2 + frtobr[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.sliceURtoDFParity = pruningTable(N_SLICE2 * N_URTODF * N_PARITY, MOVES2, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE2;
    const c = (i / 2 / N_SLICE2) | 0;
    return (urtodf[c * 18 + m] * N_SLICE2 + frtobr[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.ready = new Uint8Array([1]);
}

// ---------------------------------------------------------------- the search

/**
 * The shortest solution of `cube` this search finds, shorter than `cap` moves and within
 * `nodes` search nodes. Phase 1 is iterative deepening into the subgroup; for every phase-1
 * solution found, phase 2 is tried from its shortest possible length upward. With `first` it
 * stops at the first solution (a guaranteed answer); otherwise it keeps looking for shorter
 * ones until the node budget is spent. {moves, used}; moves is null when none was found.
 * Deterministic: the search counts nodes, never the clock.
 */
function solveSearch(
  cube: Cube,
  cap: number,
  nodes: number,
  first = false,
): { moves: number[] | null; used: number } {
  initTables();
  const twist = T.twist as Int32Array;
  const flip = T.flip as Int32Array;
  const frtobr = T.FRtoBR as Int32Array;
  const urftodlf = T.URFtoDLF as Int32Array;
  const urtodf = T.URtoDF as Int32Array;
  const urtoul = T.URtoUL as Int32Array;
  const ubtodf = T.UBtoDF as Int32Array;
  const merge = T.merge as Int32Array;
  const sliceTwist = T.sliceTwist as Uint8Array;
  const sliceFlip = T.sliceFlip as Uint8Array;
  const sliceURFtoDLFParity = T.sliceURFtoDLFParity as Uint8Array;
  const sliceURtoDFParity = T.sliceURtoDFParity as Uint8Array;

  const flip0 = COORD.flip.get(cube);
  const twist0 = COORD.twist.get(cube);
  const frtobr0 = COORD.FRtoBR.get(cube);
  const slice0 = (frtobr0 / 24) | 0;
  const parity0 = cornerParity(cube);
  const urftodlf0 = COORD.URFtoDLF.get(cube);
  const urtoul0 = COORD.URtoUL.get(cube);
  const ubtodf0 = COORD.UBtoDF.get(cube);

  const path = new Int8Array(64);
  let best: number[] | null = null;
  let bestLen = cap;
  let spent = 0;
  let stop = false;

  // Lower bounds on the moves still needed: phase 1 from (flip, twist, slice), phase 2 from
  // the edge/corner permutations, each the stronger of two pruning tables.
  const dist1 = (fl: number, tw: number, sl: number): number =>
    Math.max(sliceFlip[N_SLICE * fl + sl], sliceTwist[N_SLICE * tw + sl]);
  const dist2 = (ud: number, uf: number, fb: number, pa: number): number =>
    Math.max(
      sliceURtoDFParity[(N_SLICE2 * ud + fb) * 2 + pa],
      sliceURFtoDLFParity[(N_SLICE2 * uf + fb) * 2 + pa],
    );

  function phase2(depth: number, togo: number, ud: number, uf: number, fb: number, pa: number, last: number): boolean {
    if (++spent > nodes) {
      stop = true;
      return false;
    }
    if (togo === 0) return dist2(ud, uf, fb, pa) === 0;
    if (dist2(ud, uf, fb, pa) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, urtodf[ud * 18 + m], urftodlf[uf * 18 + m], frtobr[fb * 18 + m], PARITY_MOVE[pa][m], (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1: number): void {
    let uf = urftodlf0;
    let fb = frtobr0;
    let pa = parity0;
    let ul = urtoul0;
    let ub = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      uf = urftodlf[uf * 18 + m];
      fb = frtobr[fb * 18 + m];
      pa = PARITY_MOVE[pa][m];
      ul = urtoul[ul * 18 + m];
      ub = ubtodf[ub * 18 + m];
    }
    const ud = merge[ul * 336 + ub];
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(ud, uf, fb, pa);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, ud, uf, fb, pa, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        if (first) stop = true;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth: number, togo: number, fl: number, tw: number, sl: number, last: number): void {
    if (++spent > nodes) {
      stop = true;
      return;
    }
    if (togo === 0) {
      // A phase-1 solution whose last move is a phase-2 move would be found again with the
      // boundary one step later; skip it so no solution is searched twice.
      if (dist1(fl, tw, sl) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (dist1(fl, tw, sl) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, flip[fl * 18 + m], twist[tw * 18 + m], (frtobr[sl * 24 * 18 + m] / 24) | 0, (m / 3) | 0);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
  return { moves: best, used: Math.min(spent, nodes) };
}

// ---------------------------------------------------------------- whole-cube views

/**
 * The two non-trivial whole-cube rotations, as facelet permutations. For a rotation,
 * perm[j] is the facelet of the original cube that sits at position j after the rotation,
 * relabel maps an original colour to the face it ends up on, and faceMap maps a face of
 * the rotated cube back to the face of the original cube it came from. Derived from the
 * 3D geometry of the 54 facelets (a rotation is a 3x3 matrix on positions and normals).
 * FB turns the cube so F becomes U; LR turns it so R becomes U. Together with the
 * identity they are the three choices of phase-1 axis.
 */
const ROT_FB = {
  perm: [18, 19, 20, 21, 22, 23, 24, 25, 26, 15, 12, 9, 16, 13, 10, 17, 14, 11, 27, 28, 29, 30, 31, 32, 33, 34, 35, 53, 52, 51, 50, 49, 48, 47, 46, 45, 38, 41, 44, 37, 40, 43, 36, 39, 42, 8, 7, 6, 5, 4, 3, 2, 1, 0],
  faceMap: [2, 1, 3, 5, 4, 0],
  relabel: [5, 1, 0, 2, 4, 3],
};
const ROT_LR = {
  perm: [11, 14, 17, 10, 13, 16, 9, 12, 15, 29, 32, 35, 28, 31, 34, 27, 30, 33, 20, 23, 26, 19, 22, 25, 18, 21, 24, 38, 41, 44, 37, 40, 43, 36, 39, 42, 2, 5, 8, 1, 4, 7, 0, 3, 6, 51, 48, 45, 52, 49, 46, 53, 50, 47],
  faceMap: [1, 3, 2, 4, 0, 5],
  relabel: [4, 0, 2, 1, 3, 5],
};
const ROTATIONS = [
  { name: 'UD', perm: null as number[] | null, faceMap: [0, 1, 2, 3, 4, 5], relabel: [0, 1, 2, 3, 4, 5] },
  { name: 'FB', perm: ROT_FB.perm, faceMap: ROT_FB.faceMap, relabel: ROT_FB.relabel },
  { name: 'LR', perm: ROT_LR.perm, faceMap: ROT_LR.faceMap, relabel: ROT_LR.relabel },
];

/** The facelet string of the cube after a whole-cube rotation, colours relabelled so the
 * new U centre is U, the new R centre R, and so on (a rotation only renames the colours). */
function rotateString(s: string, rot: (typeof ROTATIONS)[number]): string {
  if (!rot.perm) return s;
  let out = '';
  for (let j = 0; j < 54; j++) out += FACES[rot.relabel[FACES.indexOf(s[rot.perm[j]])]];
  return out;
}

/** The mirror image (reflection through the left-right plane), as a facelet permutation.
 * A move on the mirrored cube maps back with the face mirrored (R<->L) and the turn
 * reversed (a reflection flips clockwise to counter-clockwise). */
const MIRROR = {
  perm: [2, 1, 0, 5, 4, 3, 8, 7, 6, 38, 37, 36, 41, 40, 39, 44, 43, 42, 20, 19, 18, 23, 22, 21, 26, 25, 24, 29, 28, 27, 32, 31, 30, 35, 34, 33, 11, 10, 9, 14, 13, 12, 17, 16, 15, 47, 46, 45, 50, 49, 48, 53, 52, 51],
  faceMap: [0, 4, 2, 3, 1, 5],
  relabel: [0, 4, 2, 3, 1, 5],
};

/** The facelet string of the cube's mirror image, colours relabelled to the standard faces. */
function mirrorString(s: string): string {
  let out = '';
  for (let j = 0; j < 54; j++) out += FACES[MIRROR.relabel[FACES.indexOf(s[MIRROR.perm[j]])]];
  return out;
}

/** A move sequence on a mirrored cube, rewritten for the unmirrored cube's faces. */
function mapBackMirror(moves: number[]): number[] {
  return moves.map((m) => {
    const f = (m / 3) | 0;
    const p = m % 3;
    return MIRROR.faceMap[f] * 3 + (p === 0 ? 2 : p === 2 ? 0 : 1);
  });
}
function invertCube(c: Cube): Cube {
  const inv = new Cube();
  for (let i = 0; i < 8; i++) {
    inv.cp[c.cp[i]] = i;
    inv.co[c.cp[i]] = (3 - c.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    inv.ep[c.ep[i]] = i;
    inv.eo[c.ep[i]] = c.eo[i];
  }
  return inv;
}

/** The inverse of a move sequence: reversed, each move inverted (quarter <-> counter, half stays). */
function invertMoves(moves: number[]): number[] {
  return moves
    .slice()
    .reverse()
    .map((m) => ((m / 3) | 0) * 3 + (m % 3 === 0 ? 2 : m % 3 === 2 ? 0 : 1));
}

/** A move sequence on a rotated cube, rewritten for the original cube's faces. */
function mapMoves(moves: number[], faceMap: number[]): number[] {
  return moves.map((m) => faceMap[(m / 3) | 0] * 3 + (m % 3));
}

// ---------------------------------------------------------------- driver

/** Search nodes spent on one view of one cube; the whole run's work, and so its answers,
 * are fixed by this number, not by the clock. */
const NODES_PER_SEARCH = 2000000;

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

initTables();
for (const id of readdirSync(INPUT_DIR).sort()) {
  let answer = '';
  try {
    const cube = Cube.fromFacelets(readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim());
    if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
    let best: number[] | null = null;
    let bestLen = 23;
    // Twelve views: three axes, each as the cube, its inverse, its mirror image and the
    // mirror's inverse. Each search only keeps answers shorter than the best so far, so
    // later views prune harder.
    for (const rot of ROTATIONS) {
      const rotated = rotateString(cube.toFacelets(), rot);
      for (const mirrored of [false, true]) {
        const s = mirrored ? mirrorString(rotated) : rotated;
        const turned = Cube.fromFacelets(s);
        if (turned === null) continue;
        for (const inverted of [false, true]) {
          const view = inverted ? invertCube(turned) : turned;
          const found = solveSearch(view, bestLen, NODES_PER_SEARCH);
          if (found.moves === null) continue;
          let moves = inverted ? invertMoves(found.moves) : found.moves;
          if (mirrored) moves = mapBackMirror(moves);
          moves = mapMoves(moves, rot.faceMap);
          if (moves.length < bestLen) {
            best = moves;
            bestLen = moves.length;
          }
        }
      }
    }
    if (best === null) {
      // No budgeted search answered: take the first solution, however long, so the
      // instance is still answered.
      const fallback = solveSearch(cube, 23, Infinity, true);
      if (fallback.moves !== null) best = fallback.moves;
    }
    if (best !== null) answer = best.map(moveName).join(' ');
  } catch {
    // A bad instance still gets an (empty) answer file rather than no file at all.
    answer = '';
  }
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), answer + '\n');
}
