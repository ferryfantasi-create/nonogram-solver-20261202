// Nonogram solver: line solving (forward/backward DP) + probing + backtracking search.
// Plain JavaScript, stdlib only, no clock, no environment reads, no network.
// Deterministic: every cutoff is a count of line solves, never a time.
// One program answers all 10 instances in /input/<id>/puzzle.txt, writing
// /output/<id>/solution.txt ('#' filled, '.' empty, one line per row).
// Unsolved instances get a well-formed grid (unknowns as '.'), so every instance
// is answered in format. Budgets: 250,000 line solves per puzzle, 800,000 total.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0, FILLED = 1, EMPTY = 2;
const PER_PUZZLE_WORK = 250000;
const TOTAL_WORK = 800000;
const PROBE_DEPTH = 100;
const PROBE_BUDGET = 50000;

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return { width, height, rows: lines.slice(1, 1 + height).map(clue), cols: lines.slice(1 + height, 1 + height + width).map(clue) };
}

class Solver {
  constructor(puzzle) {
    this.p = puzzle;
    const { width: W, height: H } = puzzle;
    this.W = W; this.H = H;
    this.maxL = Math.max(W, H);
    this.maxK = 0;
    for (const c of [...puzzle.rows, ...puzzle.cols]) if (c.length > this.maxK) this.maxK = c.length;
    const L = this.maxL, K = this.maxK;
    this.fw = new Uint8Array((K + 1) * (L + 1));
    this.bw = new Uint8Array((K + 1) * (L + 2));
    this.eb = new Int32Array(L + 1);
    this.fb = new Int32Array(L + 1);
    this.canEmpty = new Uint8Array(L);
    this.fillMark = new Int32Array(L + 1);
    this.lineBuf = new Int8Array(L);
    this.lineOut = new Int8Array(L);
    this.cP = new Float64Array((K + 1) * (L + 1));
    this.cS = new Float64Array((K + 1) * (L + 2));
    this.fillC = new Float64Array(L);
    this.emptyC = new Float64Array(L);
    this.lineTotal = new Float64Array(H + W);
    this.lineTotalValid = new Uint8Array(H + W);
    this.scratchA = new Int8Array(W * H);
    this.scratchB = new Int8Array(W * H);
    this.seenGen = new Int32Array(H + W);
    this.gen = 0;
    this.nodes = 0;
    this.lineSolves = 0;
    this.probeSolves = 0;
  }

  // Forced cells of one line vs its clue, into out[]. False = no placement fits.
  // Reused DP tables are zeroed on every call: stale cells from a previous line
  // (different stride) corrupt feasibility otherwise.
  solveLine(line, clue, out) {
    const L = line.length, k = clue.length;
    const W1 = L + 1, W2 = L + 2;
    const { fw: f, bw: b, eb: emptyBefore, fb: filledBefore } = this;
    f.fill(0); b.fill(0);
    emptyBefore[0] = 0; filledBefore[0] = 0;
    for (let i = 0; i < L; i++) {
      emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
      filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a, c) => emptyBefore[c] - emptyBefore[a] === 0;
    const noFilled = (a, c) => filledBefore[c] - filledBefore[a] === 0;
    for (let i = 0; i <= L; i++) f[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      for (let i = 1; i <= L; i++) {
        let ok = f[base + i - 1] === 1 && line[i - 1] !== FILLED;
        const s = i - len;
        if (!ok && s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = f[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && f[(j - 1) * W1 + s - 1] === 1;
        }
        f[base + i] = ok ? 1 : 0;
      }
    }
    if (f[k * W1 + L] !== 1) return false;
    for (let i = 0; i <= L; i++) b[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W2;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && b[base + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = b[k * W2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && b[(j + 1) * W2 + e + 1] === 1;
        }
        b[base + i] = ok ? 1 : 0;
      }
    }
    const canEmpty = this.canEmpty;
    const fillMark = this.fillMark;
    canEmpty.fill(0); fillMark.fill(0);
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (f[j * W1 + c] === 1 && b[j * W2 + c + 1] === 1) { canEmpty[c] = 1; break; }
      }
    }
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        const left = j === 0 ? f[s] === 1 : s >= 1 && line[s - 1] !== FILLED && f[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right = j === k - 1 ? b[k * W2 + e] === 1 : e < L && line[e] !== FILLED && b[(j + 1) * W2 + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++; fillMark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const canF = run > 0, canE = canEmpty[c] === 1;
      if (!canF && !canE) return false;
      out[c] = canF && canE ? UNKNOWN : canF ? FILLED : EMPTY;
    }
    return true;
  }

  // Number of placements of a line (capped at 1e15).
  countTotal(line, clue) {
    const L = line.length, k = clue.length;
    const W1 = L + 1, P = this.cP, CAP = 1e15;
    P.fill(0);
    const { eb: emptyBefore, fb: filledBefore } = this;
    emptyBefore[0] = 0; filledBefore[0] = 0;
    for (let i = 0; i < L; i++) {
      emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
      filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    }
    for (let i = 0; i <= L; i++) P[i] = filledBefore[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1], base = j * W1;
      for (let i = 1; i <= L; i++) {
        let v = P[base + i - 1] * (line[i - 1] !== FILLED ? 1 : 0);
        const s = i - len;
        if (s >= 0 && emptyBefore[i] - emptyBefore[s] === 0) {
          if (j === 1) v += P[s];
          else if (s >= 1 && line[s - 1] !== FILLED) v += P[(j - 1) * W1 + s - 1];
        }
        P[base + i] = v > CAP ? CAP : v;
      }
    }
    return P[k * W1 + L];
  }

  // Per-cell fill/empty placement counts of a line. Shared cP/cS/fillC/emptyC.
  countDetail(line, clue) {
    const L = line.length, k = clue.length;
    const W1 = L + 1, W2 = L + 2, P = this.cP, S = this.cS, CAP = 1e15;
    P.fill(0); S.fill(0);
    const { eb: emptyBefore, fb: filledBefore } = this;
    emptyBefore[0] = 0; filledBefore[0] = 0;
    for (let i = 0; i < L; i++) {
      emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
      filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    }
    for (let i = 0; i <= L; i++) P[i] = filledBefore[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1], base = j * W1;
      for (let i = 1; i <= L; i++) {
        let v = P[base + i - 1] * (line[i - 1] !== FILLED ? 1 : 0);
        const s = i - len;
        if (s >= 0 && emptyBefore[i] - emptyBefore[s] === 0) {
          if (j === 1) v += P[s];
          else if (s >= 1 && line[s - 1] !== FILLED) v += P[(j - 1) * W1 + s - 1];
        }
        P[base + i] = v > CAP ? CAP : v;
      }
    }
    const total = P[k * W1 + L];
    if (total === 0) return { total: 0 };
    for (let i = 0; i <= L; i++) S[k * W2 + i] = filledBefore[L] - filledBefore[i] === 0 ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j], base = j * W2;
      for (let i = L - 1; i >= 0; i--) {
        let v = S[base + i + 1] * (line[i] !== FILLED ? 1 : 0);
        const e = i + len;
        if (e <= L && emptyBefore[e] - emptyBefore[i] === 0) {
          if (j === k - 1) v += S[k * W2 + e];
          else if (e < L && line[e] !== FILLED) v += S[(j + 1) * W2 + e + 1];
        }
        S[base + i] = v > CAP ? CAP : v;
      }
    }
    const { fillC: fill, emptyC: empty } = this;
    fill.fill(0); empty.fill(0);
    for (let c = 0; c < L; c++) {
      let e = 0;
      for (let j = 0; j <= k; j++) e += P[j * W1 + c] * S[j * W2 + c + 1];
      empty[c] = e > CAP ? CAP : e;
    }
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (emptyBefore[s + len] - emptyBefore[s] !== 0) continue;
        const left = j === 0 ? P[s] : s >= 1 && line[s - 1] !== FILLED ? P[j * W1 + s - 1] : 0;
        if (left === 0) continue;
        const e = s + len;
        const right = j === k - 1 ? S[k * W2 + e] : e < L && line[e] !== FILLED ? S[(j + 1) * W2 + e + 1] : 0;
        if (right === 0) continue;
        const ways = left * right > CAP ? CAP : left * right;
        for (let c = s; c < e; c++) { fill[c] += ways; if (fill[c] > CAP) fill[c] = CAP; }
      }
    }
    return { total, fill, empty };
  }

  // Line-solve to a fixed point. dirtyRows/dirtyCols: Uint8Array flags (null = all).
  // Returns {status, changedRows, changedCols, solves}.
  propagate(grid, dirtyRows = null, dirtyCols = null) {
    const { width: W, height: H, rows, cols } = this.p;
    const s0 = this.lineSolves;
    const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
    const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
    const changedRows = [], changedCols = [];
    const gen = ++this.gen;
    const seen = this.seenGen;
    for (let more = true; more;) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        let unk = 0;
        for (let x = 0; x < W; x++) { this.lineBuf[x] = grid[y * W + x]; if (this.lineBuf[x] === UNKNOWN) unk++; }
        if (unk === 0) continue;
        this.lineSolves++;
        if (!this.solveLine(this.lineBuf.subarray(0, W), rows[y], this.lineOut)) return { status: 'contradiction', changedRows, changedCols, solves: this.lineSolves - s0 };
        for (let x = 0; x < W; x++) {
          if (this.lineOut[x] !== this.lineBuf[x]) {
            grid[y * W + x] = this.lineOut[x];
            colDirty[x] = 1;
            if (seen[y] !== gen) { seen[y] = gen; changedRows.push(y); }
            if (seen[H + x] !== gen) { seen[H + x] = gen; changedCols.push(x); }
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unk = 0;
        for (let y = 0; y < H; y++) { this.lineBuf[y] = grid[y * W + x]; if (this.lineBuf[y] === UNKNOWN) unk++; }
        if (unk === 0) continue;
        this.lineSolves++;
        if (!this.solveLine(this.lineBuf.subarray(0, H), cols[x], this.lineOut)) return { status: 'contradiction', changedRows, changedCols, solves: this.lineSolves - s0 };
        for (let y = 0; y < H; y++) {
          if (this.lineOut[y] !== this.lineBuf[y]) {
            grid[y * W + x] = this.lineOut[y];
            rowDirty[y] = 1;
            if (seen[y] !== gen) { seen[y] = gen; changedRows.push(y); }
            if (seen[H + x] !== gen) { seen[H + x] = gen; changedCols.push(x); }
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return { status: 'stuck', changedRows, changedCols, solves: this.lineSolves - s0 };
    return { status: this.verify(grid) ? 'solved' : 'contradiction', changedRows, changedCols, solves: this.lineSolves - s0 };
  }

  verify(grid) {
    const { width: W, height: H, rows, cols } = this.p;
    const clueOf = (cells) => {
      const out = []; let run = 0;
      for (const c of cells) {
        if (c === FILLED) run++;
        else if (run > 0) { out.push(run); run = 0; }
      }
      if (run > 0) out.push(run);
      return out;
    };
    const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
    for (let y = 0; y < H; y++) if (!same(clueOf(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
    for (let x = 0; x < W; x++) if (!same(clueOf(Array.from({ length: H }, (_, y) => grid[y * W + x])), cols[x])) return false;
    return true;
  }

  // One trial: grid copy in scratch, cell set, propagate with dirty row/col.
  // The trial grid stays in `scratch` (overwritten by the next trial).
  trial(grid, cell, value, scratch) {
    const { width: W, height: H } = this.p;
    scratch.set(grid);
    scratch[cell] = value;
    const dr = new Uint8Array(H), dc = new Uint8Array(W);
    dr[(cell / W) | 0] = 1; dc[cell % W] = 1;
    const r = this.propagate(scratch, dr, dc);
    return { status: r.status, solves: r.solves };
  }

  // Probing on `grid` (changed in place; assumed propagated). Tries each unknown
  // cell both ways; a contradicting value is ruled out, agreed cells are set.
  // Work-capped. Returns {status, used} (used = line solves spent).
  probe(grid, budget) {
    let used = 0;
    const A = this.scratchA, B = this.scratchB;
    for (let moved = true; moved;) {
      moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        const a = this.trial(grid, cell, FILLED, A);
        used += a.solves;
        if (a.status === 'solved') { grid.set(A); return { status: 'solved', used }; }
        if (used > budget) return { status: 'stuck', used };
        const b = this.trial(grid, cell, EMPTY, B);
        used += b.solves;
        if (used > budget) return { status: 'stuck', used };
        if (b.status === 'solved' && a.status === 'contradiction') { grid.set(B); return { status: 'solved', used }; }
        if (a.status === 'contradiction' && b.status === 'contradiction') return { status: 'contradiction', used };
        let changed = false;
        if (a.status === 'contradiction') { grid.set(B); changed = true; }
        else if (b.status === 'contradiction') { grid.set(A); changed = true; }
        else {
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && A[i] !== UNKNOWN && A[i] === B[i]) { grid[i] = A[i]; changed = true; }
          }
          if (changed) {
            const r = this.propagate(grid);
            used += r.solves;
            if (r.status !== 'stuck') return { status: r.status, used };
            if (used > budget) return { status: 'stuck', used };
          }
        }
        if (changed) moved = true;
      }
    }
    return { status: 'stuck', used };
  }

  refreshTotals(grid, changedRows, changedCols) {
    const { width: W, height: H, rows, cols } = this.p;
    for (const y of changedRows) {
      for (let x = 0; x < W; x++) this.lineBuf[x] = grid[y * W + x];
      this.lineTotal[y] = this.countTotal(this.lineBuf.subarray(0, W), rows[y]);
      this.lineTotalValid[y] = 1;
    }
    for (const x of changedCols) {
      for (let y = 0; y < H; y++) this.lineBuf[y] = grid[y * W + x];
      this.lineTotal[H + x] = this.countTotal(this.lineBuf.subarray(0, H), cols[x]);
      this.lineTotalValid[H + x] = 1;
    }
  }

  // Branch on the most balanced unknown cell of the line with fewest placements.
  pickBranch(grid) {
    const { width: W, height: H, rows, cols } = this.p;
    let best = -1, bestTotal = Infinity;
    for (let i = 0; i < H + W; i++) {
      if (!this.lineTotalValid[i]) continue;
      const t = this.lineTotal[i];
      if (t > 1 && t < bestTotal) { bestTotal = t; best = i; }
    }
    if (best < 0) return null;
    const isRow = best < H;
    const idx = isRow ? best : best - H;
    const L = isRow ? W : H;
    for (let i = 0; i < L; i++) this.lineBuf[i] = isRow ? grid[idx * W + i] : grid[i * W + idx];
    const { fill, empty } = this.countDetail(this.lineBuf.subarray(0, L), isRow ? rows[idx] : cols[idx]);
    if (fill === undefined) return null;
    let cell = -1, cellFill = 0, cellEmpty = 0, bestBal = -1;
    for (let i = 0; i < L; i++) {
      if (this.lineBuf[i] !== UNKNOWN) continue;
      const bal = Math.min(fill[i], empty[i]);
      if (bal > bestBal) { bestBal = bal; cell = i; cellFill = fill[i]; cellEmpty = empty[i]; }
    }
    const pos = isRow ? idx * W + cell : cell * W + idx;
    return { cell: pos, first: cellFill >= cellEmpty ? FILLED : EMPTY, second: cellFill >= cellEmpty ? EMPTY : FILLED };
  }

  // Solve one puzzle. workBudget caps total line solves (propagate + probe).
  // Returns {solution (Int8Array|null), bestGrid, nodes, lineSolves, probeSolves}.
  solve(workBudget) {
    const { width: W, height: H } = this.p;
    this.nodes = 0; this.lineSolves = 0; this.probeSolves = 0;
    const unk = (g) => { let n = 0; for (let i = 0; i < g.length; i++) if (g[i] === UNKNOWN) n++; return n; };
    const grid0 = new Int8Array(W * H);
    const r0 = this.propagate(grid0);
    if (r0.status === 'solved') return { solution: grid0, bestGrid: grid0, nodes: 0, lineSolves: this.lineSolves, probeSolves: 0 };
    if (r0.status === 'contradiction') return { solution: null, bestGrid: grid0, nodes: 0, lineSolves: this.lineSolves, probeSolves: 0 };
    // Root probe; repeat probing in the search only when it determines cells.
    let probing = false;
    const before = unk(grid0);
    const pr = this.probe(grid0, Math.min(PROBE_BUDGET, workBudget - this.lineSolves - this.probeSolves));
    this.probeSolves += pr.used;
    if (pr.status === 'solved') return { solution: grid0, bestGrid: grid0, nodes: 0, lineSolves: this.lineSolves, probeSolves: this.probeSolves };
    if (pr.status === 'contradiction') return { solution: null, bestGrid: grid0, nodes: 0, lineSolves: this.lineSolves, probeSolves: this.probeSolves };
    probing = (before - unk(grid0)) >= 20;
    this.lineTotalValid.fill(0);
    this.refreshTotals(grid0, Array.from({ length: H }, (_, i) => i), Array.from({ length: W }, (_, i) => i));
    const stack = [{ grid: grid0, changedRows: [], changedCols: [], branch: null, values: null, next: 0, depth: 0 }];
    while (stack.length > 0) {
      const frame = stack[stack.length - 1];
      if (frame.branch === null) {
        if (this.lineSolves + this.probeSolves >= workBudget) return { solution: null, bestGrid: grid0, nodes: this.nodes, lineSolves: this.lineSolves, probeSolves: this.probeSolves };
        this.nodes++;
        for (const y of frame.changedRows) this.lineTotalValid[y] = 0;
        for (const x of frame.changedCols) this.lineTotalValid[H + x] = 0;
        this.refreshTotals(frame.grid, frame.changedRows, frame.changedCols);
        if (probing && frame.depth <= PROBE_DEPTH && frame.depth > 0) {
          const b2 = unk(frame.grid);
          const p2 = this.probe(frame.grid, Math.min(PROBE_BUDGET, workBudget - this.lineSolves - this.probeSolves));
          this.probeSolves += p2.used;
          if (p2.status === 'solved') return { solution: frame.grid, bestGrid: grid0, nodes: this.nodes, lineSolves: this.lineSolves, probeSolves: this.probeSolves };
          if (p2.status === 'contradiction') { stack.pop(); continue; }
          if (p2.used >= 5000 && unk(frame.grid) === b2) probing = false;
          this.lineTotalValid.fill(0);
          this.refreshTotals(frame.grid, Array.from({ length: H }, (_, i) => i), Array.from({ length: W }, (_, i) => i));
        }
        const b = this.pickBranch(frame.grid);
        if (!b) { stack.pop(); continue; }
        frame.branch = b;
        frame.values = [b.first, b.second];
        frame.next = 0;
      }
      if (frame.next >= 2) { stack.pop(); continue; }
      const v = frame.values[frame.next++];
      const g = frame.grid.slice();
      g[frame.branch.cell] = v;
      const dr = new Uint8Array(H), dc = new Uint8Array(W);
      dr[(frame.branch.cell / W) | 0] = 1; dc[frame.branch.cell % W] = 1;
      const r = this.propagate(g, dr, dc);
      if (r.status === 'contradiction') continue;
      if (r.status === 'solved') return { solution: g, bestGrid: grid0, nodes: this.nodes, lineSolves: this.lineSolves, probeSolves: this.probeSolves };
      stack.push({ grid: g, changedRows: r.changedRows, changedCols: r.changedCols, branch: null, values: null, next: 0, depth: frame.depth + 1 });
    }
    return { solution: null, bestGrid: grid0, nodes: this.nodes, lineSolves: this.lineSolves, probeSolves: this.probeSolves };
  }
}

function render(grid, W, H) {
  const lines = [];
  for (let y = 0; y < H; y++) {
    let row = '';
    for (let x = 0; x < W; x++) row += grid[y * W + x] === FILLED ? '#' : '.';
    lines.push(row);
  }
  return lines.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
let totalLeft = TOTAL_WORK;
for (const id of readdirSync(I).sort()) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const budget = Math.min(PER_PUZZLE_WORK, totalLeft);
  let grid;
  if (budget <= 0) {
    // Out of global work: line-solve only, unknowns as '.'.
    const s = new Solver(puzzle);
    const g = new Int8Array(puzzle.width * puzzle.height);
    s.propagate(g);
    grid = g;
  } else {
    const s = new Solver(puzzle);
    const r = s.solve(budget);
    totalLeft -= (r.lineSolves + r.probeSolves);
    grid = r.solution ?? r.bestGrid;
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), render(grid, puzzle.width, puzzle.height));
}
