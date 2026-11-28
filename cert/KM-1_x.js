// KM-1 independent cross-check (Node.js, integer bitmask arithmetic, no floats in any decision).
//
// Written without reference to KM-1.py code. Differences in method from the primary:
//  * completability: column-by-column. For each empty column, list every bijection from the
//    empty rows to the symbols missing from that column that avoids each row's filled symbols;
//    then pick one bijection per column so that no row repeats a symbol (exact, exhaustive).
//    (Primary: row-by-row orderings of each row's missing symbols.)
//  * Gamma_b: Kuhl-McGinn Def. 5.1 applied literally to every array obtained by permuting the
//    rows 3..n in all (n-2)! ways and moving each empty column to the last position; for every
//    admissible (i,k) every i-subset T of [n] is tried. Symbol permutations, permutations of
//    columns 1..b, and swapping rows 1 and 2 are not enumerated: Def. 5.1 is stated with an
//    existential T (symbol-free), reads only the bottom k rows and the last column, so these
//    moves cannot change whether an array is bad. Other empty columns are not read either.
//    (Primary: subsets K of rows and their common symbols.)
//  * enumeration of PLS(2,3;n) with first row 1..n: columns 1-3 first (as full permutations),
//    then the rest of row 2.  (Primary: row 2 first, then columns.)  No caching of results.
//  * sanity: the paper's own bad arrays (Example 5.2, and Y, Z of Section 4 for b = 2) are
//    recognised as members of Gamma_b and found non-completable.
'use strict';
const fs = require('fs');
const crypto = require('crypto');
const os = require('os');
const { execSync } = require('child_process');

let fails = 0;
function check(cond, msg) {
  console.log((cond ? '  ok    ' : '  FAIL  ') + msg);
  if (!cond) fails++;
}

function header() {
  let commit = 'unknown';
  try { commit = execSync('git rev-parse HEAD', { cwd: __dirname }).toString().trim(); } catch (e) {}
  const sha = crypto.createHash('sha256').update(fs.readFileSync(__filename)).digest('hex');
  console.log('KM-1 cross-check (Node.js, column matchings + literal Def. 5.1)');
  console.log('command : node ' + process.argv.slice(1).join(' '));
  console.log('date    : ' + new Date().toISOString());
  console.log('commit  : ' + commit);
  console.log('script sha256: ' + sha);
  console.log('node    : ' + process.version + ' (V8 ' + process.versions.v8 + ') on ' + os.type() + ' ' + os.release());
  console.log('libraries: Node core only (fs, crypto, os, child_process)');
  console.log('');
}

// ---------------------------------------------------------------- helpers
function permsOf(arr) {
  if (arr.length <= 1) return [arr.slice()];
  const out = [];
  for (let t = 0; t < arr.length; t++) {
    const rest = arr.slice(0, t).concat(arr.slice(t + 1));
    for (const p of permsOf(rest)) out.push([arr[t]].concat(p));
  }
  return out;
}
const bit = s => 1 << (s - 1);
function popcount(m) { let c = 0; while (m) { m &= m - 1; c++; } return c; }

function shapeIsPLS(P, a, b) {
  const n = P.length;
  for (let r = 0; r < n; r++) {
    if (P[r].length !== n) return false;
    for (let c = 0; c < n; c++) {
      const filled = P[r][c] !== 0;
      if (filled !== (r < a || c < b)) return false;
      if (filled && (P[r][c] < 1 || P[r][c] > n)) return false;
    }
  }
  for (let r = 0; r < n; r++) { let m = 0; for (let c = 0; c < n; c++) if (P[r][c]) { if (m & bit(P[r][c])) return false; m |= bit(P[r][c]); } }
  for (let c = 0; c < n; c++) { let m = 0; for (let r = 0; r < n; r++) if (P[r][c]) { if (m & bit(P[r][c])) return false; m |= bit(P[r][c]); } }
  return true;
}

// number of completions (or early exit after first if stopAtOne), column-matching method
function countCompletions(P, a, b, stopAtOne) {
  const n = P.length, full = (1 << n) - 1;
  const rows = [], cols = [];
  for (let r = a; r < n; r++) rows.push(r);
  for (let c = b; c < n; c++) cols.push(c);
  const rowFilled = rows.map(r => { let m = 0; for (let c = 0; c < b; c++) m |= bit(P[r][c]); return m; });
  // matchings per empty column: arrays (indexed by empty row) of symbols
  const match = cols.map(c => {
    let colm = 0; for (let r = 0; r < a; r++) colm |= bit(P[r][c]);
    const need = []; for (let s = 1; s <= n; s++) if (!(colm & bit(s))) need.push(s);
    if (need.length !== rows.length) return [];
    return permsOf(need).filter(p => p.every((s, t) => !(rowFilled[t] & bit(s))));
  });
  const used = rowFilled.slice();  // symbols present in each empty row so far
  let count = 0;
  function rec(ci) {
    if (ci === cols.length) { count++; return stopAtOne; }
    for (const p of match[ci]) {
      let ok = true;
      for (let t = 0; t < rows.length; t++) if (used[t] & bit(p[t])) { ok = false; break; }
      if (!ok) continue;
      for (let t = 0; t < rows.length; t++) used[t] |= bit(p[t]);
      const stop = rec(ci + 1);
      for (let t = 0; t < rows.length; t++) used[t] &= ~bit(p[t]);
      if (stop) return true;
    }
    return false;
  }
  rec(0);
  // independent re-check of a full row condition is implicit: each empty row receives
  // n-b distinct symbols outside its b filled ones, hence exactly its missing symbols.
  void full;
  return count;
}

// literal Def. 5.1 over row permutations of rows a..n-1 and choice of last column
const subsetCache = {};
function subsetsOfSize(n, i) {
  const key = n + ',' + i;
  if (!subsetCache[key]) { const L = []; for (let m = 0; m < (1 << n); m++) if (popcount(m) === i) L.push(m); subsetCache[key] = L; }
  return subsetCache[key];
}
const permCache = {};
function permIdx(R) { if (!permCache[R]) permCache[R] = permsOf([...Array(R).keys()]); return permCache[R]; }

function isBadArray(X, b) {   // X: array in PLS(2,b;n), tested literally against Def. 5.1
  const n = X.length, j = n - b - 1;
  if (!(b + 2 <= n && n <= 2 * b + 1)) return false;
  const rowSet = r => { let m = 0; for (let c = 0; c < n; c++) if (X[r][c]) m |= bit(X[r][c]); return m; };
  const lastCol = []; for (let r = 0; r < n; r++) if (X[r][n - 1]) lastCol.push(X[r][n - 1]);
  for (let i = j; i <= b; i++) {
    for (let k = b + j - i; k <= b; k++) {
      if (k < 1) continue;
      for (const T of subsetsOfSize(n, i)) {
        let allContain = true;
        for (let r = n - k; r < n; r++) if ((rowSet(r) & T) !== T) { allContain = false; break; }
        if (!allContain) continue;
        if (lastCol.length === 2 && lastCol.every(s => !(T & bit(s)))) return true;
      }
    }
  }
  return false;
}

function inGamma(P, a, b) {
  const n = P.length, R = n - a;
  for (const pi of permIdx(R)) {
    for (let c = b; c < n; c++) {
      // build the isotope: rows a.. reordered by pi, columns c and n-1 swapped
      const X = [];
      for (let r = 0; r < a; r++) X.push(P[r].slice());
      for (let t = 0; t < R; t++) X.push(P[a + pi[t]].slice());
      for (const row of X) { const tmp = row[c]; row[c] = row[n - 1]; row[n - 1] = tmp; }
      if (isBadArray(X, b)) return true;
    }
  }
  return false;
}

// faster equivalent for the bulk count (same literal semantics, row masks precomputed);
// it is checked against inGamma() on every non-completable square and every 97th square below.
function inGammaFast(P, a, b) {
  const n = P.length, R = n - a, j = n - b - 1;
  if (!(b + 2 <= n && n <= 2 * b + 1)) return false;
  const e = []; for (let r = a; r < n; r++) { let m = 0; for (let c = 0; c < b; c++) m |= bit(P[r][c]); e.push(m); }
  const d = []; for (let c = b; c < n; c++) { let m = 0; for (let r = 0; r < a; r++) m |= bit(P[r][c]); d.push(m); }
  for (const pi of permIdx(R)) {
    for (let c = 0; c < n - b; c++) {
      for (let i = j; i <= b; i++) for (let k = Math.max(1, b + j - i); k <= b; k++) {
        let inter = (1 << n) - 1;
        for (let t = R - k; t < R; t++) inter &= e[pi[t]];
        for (const T of subsetsOfSize(n, i)) if ((inter & T) === T && (d[c] & T) === 0) return true;
      }
    }
  }
  return false;
}

function show(P) { for (const r of P) console.log('     ' + r.map(x => x ? String(x) : '.').join(' ')); }
function parse(lines, n) { return lines.map(s => { const r = s.split('').map(Number); while (r.length < n) r.push(0); return r; }); }

// ---------------------------------------------------------------- main
header();

console.log('0. sanity: the paper\'s own examples');
const ex1 = parse(['12345', '41523', '352', '534', '241'], 5);
const ex2 = parse(['123456789', '315249678', '2541', '4325', '5413', '9876', '6987', '7698', '8769'], 9);
const Y = parse(['1234', '3421', '23', '41'], 4);
const Z = parse(['12345', '31254', '23', '45', '54'], 5);
for (const [name, A, b] of [['Example 5.2 (b=3,n=5)', ex1, 3], ['Example 5.2 (b=4,n=9)', ex2, 4], ['Section 4 Y (b=2,n=4)', Y, 2], ['Section 4 Z (b=2,n=5)', Z, 2]]) {
  check(shapeIsPLS(A, 2, b), name + ': in PLS(2,' + b + ';' + A.length + ')');
  check(inGamma(A, 2, b), name + ': in Gamma_' + b + ' (literal Def. 5.1 up to isotopy)');
  check(countCompletions(A, 2, b, true) === 0, name + ': not completable');
}
check(isBadArray(ex1, 3), 'Example 5.2 (b=3,n=5) is itself a bad array (no isotopism needed)');
console.log('');

console.log('A. (b,n) = (3,6): the square W');
const W = parse(['123456', '654231', '415', '231', '562', '346'], 6);
show(W);
check(shapeIsPLS(W, 2, 3), 'W is in PLS(2,3;6)');
check(countCompletions(W, 2, 3, false) === 0, 'number of completions of W (column matchings, exhaustive) = 0');
check(!inGamma(W, 2, 3), 'W is not in Gamma_3 (all 24 row orders x 3 last columns x all (i,k,T))');
console.log('');

console.log('B. (b,n) = (4,7): the square V');
const V = parse(['1234567', '5367241', '6451', '4123', '7512', '3675', '2746'], 7);
show(V);
check(shapeIsPLS(V, 2, 4), 'V is in PLS(2,4;7)');
check(countCompletions(V, 2, 4, false) === 0, 'number of completions of V = 0');
check(!inGamma(V, 2, 4), 'V is not in Gamma_4 (all 120 row orders x 3 last columns x all (i,k,T))');
console.log('');

console.log('C. counts over PLS(2,3;n) with first row 1..n (columns-first enumeration, no caching)');
const expected = { 5: [1680, 432, 432, 0], 6: [501888, 12672, 10368, 2304] };
for (const n of [5, 6]) {
  const t0 = Date.now();
  let tot = 0, nonc = 0, gam = 0, odd = 0, gamComp = 0, sampled = 0, sampleAgree = 0;
  const colPerms = [0, 1, 2].map(c => permsOf([...Array(n).keys()].map(x => x + 1)).filter(p => p[0] === c + 1));
  for (const c0 of colPerms[0]) for (const c1 of colPerms[1]) {
    let ok = true; for (let r = 0; r < n; r++) if (c1[r] === c0[r]) { ok = false; break; }
    if (!ok) continue;
    for (const c2 of colPerms[2]) {
      let ok2 = true; for (let r = 0; r < n; r++) if (c2[r] === c0[r] || c2[r] === c1[r]) { ok2 = false; break; }
      if (!ok2) continue;
      const usedRow2 = bit(c0[1]) | bit(c1[1]) | bit(c2[1]);
      const rest = []; for (let s = 1; s <= n; s++) if (!(usedRow2 & bit(s))) rest.push(s);
      for (const q of permsOf(rest)) {
        let ok3 = true; for (let t = 0; t < n - 3; t++) if (q[t] === t + 4) { ok3 = false; break; }
        if (!ok3) continue;
        const P = [];
        P.push([...Array(n).keys()].map(x => x + 1));
        P.push([c0[1], c1[1], c2[1]].concat(q));
        for (let r = 2; r < n; r++) P.push([c0[r], c1[r], c2[r]].concat(Array(n - 3).fill(0)));
        tot++;
        const comp = countCompletions(P, 2, 3, true) > 0;
        const g = inGammaFast(P, 2, 3);
        if (!comp || tot % 97 === 1) { sampled++; if (inGamma(P, 2, 3) === g) sampleAgree++; }
        if (!comp) nonc++;
        if (g) gam++;
        if (g && comp) gamComp++;
        if (!comp && !g) odd++;
      }
    }
  }
  console.log('     n=' + n + ': squares ' + tot + ', non-completable ' + nonc + ', in Gamma_3 ' + gam +
              ', non-completable and not in Gamma_3 ' + odd + '  (' + ((Date.now() - t0) / 1000) + ' s)');
  check(gamComp === 0, 'n=' + n + ': no member of Gamma_3 is completable');
  check(sampleAgree === sampled, 'n=' + n + ': fast and array-building Gamma tests agree on ' + sampled + ' squares (all non-completable ones + every 97th)');
  const got = [tot, nonc, gam, odd];
  check(got.every((v, t) => v === expected[n][t]), 'n=' + n + ' counts equal ' + JSON.stringify(expected[n]));
}
console.log('');
console.log('failed checks: ' + fails);
console.log(fails === 0 ? 'PASS' : 'FAIL');
process.exit(fails === 0 ? 0 : 1);
