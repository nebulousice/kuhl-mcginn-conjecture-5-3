"""KM-1 prover helper: mechanical re-check of every step of the hand proofs in KM1_PROOF.md.

This is NOT the certificate (that is cert/KM-1.py and cert/KM-1_x.js).  It is a third,
separately written check whose only job is to confirm that each sentence of the written proof
says what the arrays say.  Exact integer / finite-set computation, standard library only.

Sections (numbers refer to KM1_PROOF.md):
  S1  W and V are in PLS(2,3;6), PLS(2,4;7)                               (Lemma 4)
  S2  the row tables and the two forced chains for W and for V            (Lemmas 5, 6)
  S3  cell-by-cell backtracking count of completions (third method)       (Lemmas 5, 6)
  S4  symbol/row incidences, intersections, mu(W) = 4, mu(V) = 5          (Lemmas 7, 8)
  S5  Lemma 1 by brute force for every (b, n), 3 <= n <= 6, 1 <= b <= n-1
  S6  Def. 5.1 applied literally to theta(W) for ALL (alpha, beta) in S_6 x S_6, and to
      theta(V) for all shape-preserving (alpha, beta)                     (Lemma 3, Lemmas 7, 8)
  S7  smallest case b = 2: the criterion of Lemma 3 picks out exactly the isotopes of the
      paper's Y (n = 4) and Z (n = 5), and exactly the non-completable squares (K-M Thm 4.1)
  S8  the paper's Example 5.2 (first array is bad as printed; second needs column 5 last)
  S9  conjugates of W and V do not have the shape of PLS(2,b;n)           (Remark 9)
  S10 every empty column of W and of V can be filled on its own           (Remark 10)
  S11 the counts of Proposition 11, by a third enumeration                (Proposition 11)
Exit code 0 and last line PASS iff every check holds.
"""
import sys
import hashlib
from itertools import permutations, combinations, product

FAILS = []


def check(cond, msg):
    print(("  ok    " if cond else "  FAIL  ") + msg)
    if not cond:
        FAILS.append(msg)


W = [[1, 2, 3, 4, 5, 6],
     [6, 5, 4, 2, 3, 1],
     [4, 1, 5, 0, 0, 0],
     [2, 3, 1, 0, 0, 0],
     [5, 6, 2, 0, 0, 0],
     [3, 4, 6, 0, 0, 0]]

V = [[1, 2, 3, 4, 5, 6, 7],
     [5, 3, 6, 7, 2, 4, 1],
     [6, 4, 5, 1, 0, 0, 0],
     [4, 1, 2, 3, 0, 0, 0],
     [7, 5, 1, 2, 0, 0, 0],
     [3, 6, 7, 5, 0, 0, 0],
     [2, 7, 4, 6, 0, 0, 0]]


# ---------------------------------------------------------------- basic definitions
def in_pls(P, a, b):
    """P in PLS(a,b;n): first a rows and first b columns filled, all else empty, rows and
    columns Latin over [n]."""
    n = len(P)
    for r in range(n):
        for c in range(n):
            if (P[r][c] != 0) != (r < a or c < b):
                return False
            if P[r][c] != 0 and not 1 <= P[r][c] <= n:
                return False
    for r in range(n):
        s = [x for x in P[r] if x]
        if len(set(s)) != len(s):
            return False
    for c in range(n):
        s = [P[r][c] for r in range(n) if P[r][c]]
        if len(set(s)) != len(s):
            return False
    return True


def E_sets(P, b):      # {row number (1-based): set of symbols in the row}, rows 3..n
    return {r + 1: frozenset(P[r][:b]) for r in range(2, len(P))}


def D_sets(P, b):      # {column number (1-based): set of the two symbols}, columns b+1..n
    return {c + 1: frozenset((P[0][c], P[1][c])) for c in range(b, len(P))}


def is_bad_literal(X, b):
    """Kuhl-McGinn Def. 5.1, word for word, for X in PLS(2,b;n)."""
    n = len(X)
    if not (b + 2 <= n <= 2 * b + 1):
        return False
    j = n - b - 1
    last = set(X[r][n - 1] for r in range(n) if X[r][n - 1])
    rowset = [set(x for x in X[r] if x) for r in range(n)]
    for i in range(j, b + 1):                       # j <= i <= b
        for k in range(b + j - i, b + 1):           # b + j - i <= k <= b
            if k < 1:
                continue
            common = set.intersection(*[rowset[r] for r in range(n - k, n)])
            for T in combinations(sorted(common), i):   # T inside each of the bottom k rows
                if len(last) == 2 and not (last & set(T)):
                    return True
    return False


def criterion(P, b):
    """Lemma 3: exists empty column c, rows K >= 3, T inside all E_r (r in K), T disjoint from
    D_c, j <= |T| <= b, b + j - |T| <= |K| <= b."""
    n = len(P)
    if not (b + 2 <= n <= 2 * b + 1):
        return False
    j = n - b - 1
    E, D = E_sets(P, b), D_sets(P, b)
    for c in D:
        for k in range(1, b + 1):
            for K in combinations(sorted(E), k):
                m = len(frozenset.intersection(*[E[r] for r in K]) - D[c])
                for i in range(j, b + 1):
                    if b + j - i <= k and m >= i:
                        return True
    return False


def count_completions(P, stop_at_one=False):
    """Cell-by-cell backtracking over the empty cells in row-major order.  Returns the exact
    number of completions, or (stop_at_one) 1 as soon as one completion is found, else 0."""
    n = len(P)
    L = [row[:] for row in P]
    cells = [(r, c) for r in range(n) for c in range(n) if P[r][c] == 0]

    def rec(t):
        if t == len(cells):
            return 1
        r, c = cells[t]
        tot = 0
        for s in range(1, n + 1):
            if s in L[r] or any(L[x][c] == s for x in range(n)):
                continue
            L[r][c] = s
            tot += rec(t + 1)
            L[r][c] = 0
            if stop_at_one and tot:
                return tot
        return tot

    return rec(0)


def row_options(P, b):
    """{row: list of fillings (tuples for columns b+1..n) using the row's missing symbols and
    avoiding the two symbols already in each column}."""
    n = len(P)
    E, D = E_sets(P, b), D_sets(P, b)
    full = set(range(1, n + 1))
    out = {}
    for r in E:
        out[r] = [p for p in permutations(sorted(full - E[r]))
                  if all(p[t] not in D[b + 1 + t] for t in range(n - b))]
    return out


def mu(P, b):
    E = E_sets(P, b)
    return max(len(K) + len(frozenset.intersection(*[E[r] for r in K]))
               for k in range(1, len(E) + 1) for K in combinations(sorted(E), k))


def apply_iso(P, alpha, beta, gamma=None):
    """theta(P): triple (r, c, s) goes to (alpha[r], beta[c], gamma[s]) (0-based rows/columns)."""
    n = len(P)
    Q = [[0] * n for _ in range(n)]
    for r in range(n):
        for c in range(n):
            s = P[r][c]
            if s:
                Q[alpha[r]][beta[c]] = gamma[s - 1] + 1 if gamma else s
    return Q


def has_shape(P, a, b):
    n = len(P)
    return all((P[r][c] != 0) == (r < a or c < b) for r in range(n) for c in range(n))


# ---------------------------------------------------------------- sections
def s1():
    print("S1. membership")
    check(in_pls(W, 2, 3), "W is in PLS(2,3;6)")
    check(in_pls(V, 2, 4), "V is in PLS(2,4;7)")
    print("     E(W) =", {r: sorted(e) for r, e in E_sets(W, 3).items()})
    print("     D(W) =", {c: sorted(d) for c, d in D_sets(W, 3).items()})
    print("     E(V) =", {r: sorted(e) for r, e in E_sets(V, 4).items()})
    print("     D(V) =", {c: sorted(d) for c, d in D_sets(V, 4).items()})
    check({r: sorted(e) for r, e in E_sets(W, 3).items()} ==
          {3: [1, 4, 5], 4: [1, 2, 3], 5: [2, 5, 6], 6: [3, 4, 6]}, "row sets of W as in the proof")
    check({c: sorted(d) for c, d in D_sets(W, 3).items()} == {4: [2, 4], 5: [3, 5], 6: [1, 6]},
          "column pairs of W as in the proof")
    check({r: sorted(e) for r, e in E_sets(V, 4).items()} ==
          {3: [1, 4, 5, 6], 4: [1, 2, 3, 4], 5: [1, 2, 5, 7], 6: [3, 5, 6, 7], 7: [2, 4, 6, 7]},
          "row sets of V as in the proof")
    check({c: sorted(d) for c, d in D_sets(V, 4).items()} == {5: [2, 5], 6: [4, 6], 7: [1, 7]},
          "column pairs of V as in the proof")
    print()


def s2():
    print("S2. row tables and forced chains")
    ow = row_options(W, 3)
    for r in sorted(ow):
        print("     W row %d: %s" % (r, ["".join(map(str, p)) for p in ow[r]]))
    check(ow == {3: [(3, 6, 2), (6, 2, 3)], 4: [(5, 6, 4), (6, 4, 5)],
                 5: [(1, 4, 3), (3, 1, 4)], 6: [(1, 2, 5), (5, 1, 2)]},
          "W: Table 1 of the proof (two fillings per row)")
    # Case 1: row 3 = 362.  Column 4 then forces rows 5, 6, 4 in this order.
    r5 = [p for p in ow[5] if p[0] != 3]
    r6 = [p for p in ow[6] if p[0] not in (3, r5[0][0])]
    r4 = [p for p in ow[4] if p[0] not in (3, r5[0][0], r6[0][0])]
    check(r5 == [(1, 4, 3)] and r6 == [(5, 1, 2)] and r4 == [(6, 4, 5)],
          "W case 1 (row 3 = 362): column 4 forces row 5 = 143, row 6 = 512, row 4 = 645")
    check([(3, 6, 2)[1], r4[0][1], r5[0][1], r6[0][1]] == [6, 4, 4, 1],
          "W case 1: column 5 reads 6, 4, 4, 1 in rows 3-6 (4 twice, rows 4 and 5)")
    r4 = [p for p in ow[4] if p[0] != 6]
    r6 = [p for p in ow[6] if p[0] not in (6, r4[0][0])]
    r5 = [p for p in ow[5] if p[0] not in (6, r4[0][0], r6[0][0])]
    check(r4 == [(5, 6, 4)] and r6 == [(1, 2, 5)] and r5 == [(3, 1, 4)],
          "W case 2 (row 3 = 623): column 4 forces row 4 = 564, row 6 = 125, row 5 = 314")
    check([(6, 2, 3)[1], r4[0][1], r5[0][1], r6[0][1]] == [2, 6, 1, 2],
          "W case 2: column 5 reads 2, 6, 1, 2 in rows 3-6 (2 twice, rows 3 and 6)")

    ov = row_options(V, 4)
    for r in sorted(ov):
        print("     V row %d: %s" % (r, ["".join(map(str, p)) for p in ov[r]]))
    check(ov == {3: [(3, 7, 2), (7, 2, 3), (7, 3, 2)], 4: [(6, 7, 5), (7, 5, 6)],
                 5: [(4, 3, 6), (6, 3, 4)], 6: [(1, 2, 4), (4, 1, 2)],
                 7: [(1, 3, 5), (1, 5, 3), (3, 1, 5)]},
          "V: Table 2 of the proof")
    check(all(p[1] == 3 for p in ov[5]), "V: row 5 has symbol 3 in column 6 in both fillings")
    r3 = [p for p in ov[3] if p[1] != 3]
    r7 = [p for p in ov[7] if p[1] != 3]
    check(r3 == [(3, 7, 2), (7, 2, 3)] and r7 == [(1, 5, 3), (3, 1, 5)],
          "V: hence row 3 is 372 or 723 and row 7 is 153 or 315")
    # Case A: row 3 = 372 (7 in column 6)
    a4 = [p for p in ov[4] if p[1] != 7]
    a7 = [p for p in r7 if p[1] != a4[0][1]]
    a6 = [p for p in ov[6] if p[1] != a7[0][1]]
    check(a4 == [(7, 5, 6)] and a7 == [(3, 1, 5)] and a6 == [(1, 2, 4)],
          "V case A (row 3 = 372): column 6 forces row 4 = 756, row 7 = 315, row 6 = 124")
    check((3, 7, 2)[0] == 3 and a7[0][0] == 3, "V case A: column 5 has 3 in rows 3 and 7")
    # Case B: row 3 = 723 (2 in column 6)
    b6 = [p for p in ov[6] if p[1] != 2]
    b7 = [p for p in r7 if p[1] != b6[0][1]]
    b4 = [p for p in ov[4] if p[1] != b7[0][1]]
    check(b6 == [(4, 1, 2)] and b7 == [(1, 5, 3)] and b4 == [(6, 7, 5)],
          "V case B (row 3 = 723): column 6 forces row 6 = 412, row 7 = 153, row 4 = 675")
    check((7, 2, 3)[2] == 3 and b7[0][2] == 3, "V case B: column 7 has 3 in rows 3 and 7")
    print()


def s3():
    print("S3. completions by cell-by-cell backtracking (third method)")
    check(count_completions(W) == 0, "W has 0 completions")
    check(count_completions(V) == 0, "V has 0 completions")
    for name, P, b in (("W", W, 3), ("V", V, 4)):
        n = len(P)
        E = E_sets(P, b)
        full = set(range(1, n + 1))
        cand = [list(permutations(sorted(full - E[r]))) for r in sorted(E)]
        total = latin = 0
        for choice in product(*cand):
            total += 1
            L = [row[:] for row in P]
            for t, p in enumerate(choice):
                L[2 + t][b:] = list(p)
            if all(len(set(L[r][c] for r in range(n))) == n for c in range(n)):
                latin += 1
        expect = 1
        for x in cand:
            expect *= len(x)
        check(total == expect == (1296 if name == "W" else 7776) and latin == 0,
              "%s: unpruned enumeration of all %d fillings (every ordering of each row's %d missing symbols): %d Latin"
              % (name, total, n - b, latin))
    ctrl = [[1, 2, 3, 4, 5, 6], [2, 3, 4, 5, 6, 1], [3, 4, 5, 0, 0, 0], [4, 5, 6, 0, 0, 0],
            [5, 6, 1, 0, 0, 0], [6, 1, 2, 0, 0, 0]]
    check(in_pls(ctrl, 2, 3) and count_completions(ctrl) > 0,
          "positive control (cyclic square, the Lean Control array) has a completion")
    print()


def s4():
    print("S4. incidences and mu")
    for name, P, b in (("W", W, 3), ("V", V, 4)):
        E = E_sets(P, b)
        n = len(P)
        inc = {s: [r for r in sorted(E) if s in E[r]] for s in range(1, n + 1)}
        print("     %s: rows containing each symbol: %s" % (name, inc))
        pair = {(x, y): sorted(E[x] & E[y]) for x, y in combinations(sorted(E), 2)}
        print("     %s: pairwise intersections: %s" % (name, pair))
        if name == "W":
            check(inc == {1: [3, 4], 2: [4, 5], 3: [4, 6], 4: [3, 6], 5: [3, 5], 6: [5, 6]},
                  "W: every symbol lies in exactly two of the rows 3-6, as tabulated")
            check(all(len(v) == 1 for v in pair.values()), "W: any two row sets share exactly one symbol")
            check(mu(P, b) == 4, "mu(W) = 4 < n - 1 = 5")
        else:
            check(inc == {1: [3, 4, 5], 2: [4, 5, 7], 3: [4, 6], 4: [3, 4, 7], 5: [3, 5, 6],
                          6: [3, 6, 7], 7: [5, 6, 7]}, "V: incidence table as in the proof")
            check(max(len(v) for v in pair.values()) == 2, "V: any two row sets share at most two symbols")
            triples = [tuple(v) for v in inc.values() if len(v) == 3]
            check(len(set(triples)) == len(triples) == 6 and max(len(v) for v in inc.values()) == 3,
                  "V: no symbol lies in four rows; the six 3-row symbols lie in six different triples")
            check(mu(P, b) == 5, "mu(V) = 5 < n - 1 = 6")
    print()


def s5():
    print("S5. Lemma 1 by brute force: (alpha x beta) keeps the filled-cell set of PLS(2,b;n)")
    print("     iff alpha keeps {1,2} and beta keeps {1..b}")
    for n in range(3, 7):
        perms = list(permutations(range(n)))
        for b in range(1, n):
            filled = frozenset((r, c) for r in range(n) for c in range(n) if r < 2 or c < b)
            # the image of F under (alpha, beta) is F iff both hold: test all pairs
            good_a = [al for al in perms if set(al[:2]) == {0, 1}]
            good_b = [be for be in perms if set(be[:b]) == set(range(b))]
            cnt = 0
            ok = True
            flist = sorted(filled, key=lambda x: (-x[0], -x[1]))
            for al in perms:
                for be in perms:
                    img_ok = True
                    for (r, c) in flist:
                        if (al[r], be[c]) not in filled:
                            img_ok = False
                            break
                    if img_ok:
                        cnt += 1
                        if not (set(al[:2]) == {0, 1} and set(be[:b]) == set(range(b))):
                            ok = False
            check(ok and cnt == len(good_a) * len(good_b),
                  "n=%d b=%d: %d shape-preserving pairs = 2!(n-2)! b!(n-b)! = %d, all of the stated form"
                  % (n, b, cnt, len(good_a) * len(good_b)))
    print()


def s6():
    print("S6. Def. 5.1 literally on isotopes")
    n = 6
    perms = list(permutations(range(n)))
    shape = bad = 0
    for al in perms:
        for be in perms:
            # quick reject: the empty cell (3,4) of W must not land on a filled position etc.
            Q = apply_iso(W, al, be)
            if not has_shape(Q, 2, 3):
                continue
            shape += 1
            if is_bad_literal(Q, 3):
                bad += 1
    check(shape == 1728 and bad == 0,
          "W: of all 720^2 = 518400 pairs (alpha, beta), %d give an array of the shape PLS(2,3;6); %d of them are bad arrays"
          % (shape, bad))
    # symbol permutations do not matter: spot check with all 720 gamma on the identity pair
    idp = tuple(range(n))
    check(not any(is_bad_literal(apply_iso(W, idp, idp, g), 3) for g in perms),
          "W: no symbol permutation of W itself is a bad array (720 tested)")
    n = 7
    rows = [(0, 1) + p for p in permutations(range(2, 7))] + [(1, 0) + p for p in permutations(range(2, 7))]
    cols = [p + q for p in permutations(range(4)) for q in permutations(range(4, 7))]
    tot = bad = 0
    for al in rows:
        for be in cols:
            Q = apply_iso(V, al, be)
            tot += 1
            if is_bad_literal(Q, 4):
                bad += 1
    check(tot == 34560 and bad == 0,
          "V: all %d shape-preserving pairs (alpha, beta) tested; %d bad arrays" % (tot, bad))
    check(not criterion(W, 3) and not criterion(V, 4), "criterion of Lemma 3 is false for W and for V")
    print()


def enumerate_pls2b(n, b):
    row1 = list(range(1, n + 1))
    for row2 in permutations(row1):
        if any(row2[x] == row1[x] for x in range(n)):
            continue
        pools = [[x for x in row1 if x not in (row1[c], row2[c])] for c in range(b)]

        def cols(c, acc):
            if c == b:
                yield acc
                return
            for p in permutations(pools[c]):
                if all(p[r] != q[r] for q in acc for r in range(n - 2)):
                    yield from cols(c + 1, acc + [p])

        for cs in cols(0, []):
            yield [row1, list(row2)] + [[cs[c][r] for c in range(b)] + [0] * (n - b) for r in range(n - 2)]


def s7():
    print("S7. smallest case b = 2 (paper: Gamma_2 = isotopes of Y and Z; Theorem 4.1)")
    Y = [[1, 2, 3, 4], [3, 4, 2, 1], [2, 3, 0, 0], [4, 1, 0, 0]]
    Z = [[1, 2, 3, 4, 5], [3, 1, 2, 5, 4], [2, 3, 0, 0, 0], [4, 5, 0, 0, 0], [5, 4, 0, 0, 0]]
    for name, B, n in (("Y", Y, 4), ("Z", Z, 5)):
        check(in_pls(B, 2, 2), "%s is in PLS(2,2;%d)" % (name, n))
        rows = [a + tuple(x + 2 for x in p) for a in ((0, 1), (1, 0)) for p in permutations(range(n - 2))]
        cols = rows
        orbit = set()
        for al in rows:
            for be in cols:
                Q = apply_iso(B, al, be)
                for g in permutations(range(n)):
                    if all(g[Q[0][c] - 1] == c for c in range(n)):      # first row becomes 1..n
                        orbit.add(tuple(tuple(g[x - 1] + 1 if x else 0 for x in row) for row in Q))
        tot = 0
        crit, nonc = set(), set()
        for P in enumerate_pls2b(n, 2):
            tot += 1
            key = tuple(tuple(r) for r in P)
            if criterion(P, 2):
                crit.add(key)
            if count_completions(P, stop_at_one=True) == 0:
                nonc.add(key)
        check(crit == nonc == orbit,
              "n=%d: %d squares with first row 1..n; non-completable = criterion of Lemma 3 = isotopes of %s: %d squares"
              % (n, tot, name, len(nonc)))
        mus = sorted(set(mu([list(r) for r in key], 2) for key in crit))
        check(all(m >= n - 1 for m in mus),
              "n=%d: Corollary 3a, every square meeting the criterion has mu >= n - 1 = %d (values of mu: %s)"
              % (n, n - 1, mus))
    tot = nonc = 0
    for P in enumerate_pls2b(6, 2):
        tot += 1
        if count_completions(P, stop_at_one=True) == 0:
            nonc += 1
        if criterion(P, 2):
            FAILS.append("criterion true at n = 6, b = 2")
    check(nonc == 0, "n=6: all %d squares of PLS(2,2;6) with first row 1..6 are completable (Gamma_2 has no member of order 6)" % tot)
    print()


def s8():
    print("S8. the paper's Example 5.2")
    ex1 = [[1, 2, 3, 4, 5], [4, 1, 5, 2, 3], [3, 5, 2, 0, 0], [5, 3, 4, 0, 0], [2, 4, 1, 0, 0]]
    ex2 = [[1, 2, 3, 4, 5, 6, 7, 8, 9], [3, 1, 5, 2, 4, 9, 6, 7, 8]] + \
          [r + [0] * 5 for r in ([2, 5, 4, 1], [4, 3, 2, 5], [5, 4, 1, 3], [9, 8, 7, 6], [6, 9, 8, 7],
                                 [7, 6, 9, 8], [8, 7, 6, 9])]
    check(in_pls(ex1, 2, 3) and is_bad_literal(ex1, 3), "first array (order 5) is a bad array exactly as printed")
    check(in_pls(ex2, 2, 4) and not is_bad_literal(ex2, 4),
          "second array (order 9) is in PLS(2,4;9) and is not a bad array as printed (the paper presents it as an isotope of one)")
    idr = tuple(range(9))
    sw = [0, 1, 2, 3, 8, 5, 6, 7, 4]            # swap columns 5 and 9
    check(is_bad_literal(apply_iso(ex2, idr, sw), 4), "after swapping columns 5 and 9 it is a bad array")
    check(criterion(ex1, 3) and criterion(ex2, 4), "criterion of Lemma 3 holds for both")
    check(count_completions(ex1) == 0, "first array has 0 completions")
    print()


def s9():
    print("S9. conjugates: fill profile (sorted numbers of filled cells per row / per column)")
    names = ["(r,c,s)", "(c,r,s)", "(s,c,r)", "(r,s,c)", "(c,s,r)", "(s,r,c)"]
    order = [(0, 1, 2), (1, 0, 2), (2, 1, 0), (0, 2, 1), (1, 2, 0), (2, 0, 1)]
    for name, P, b in (("W", W, 3), ("V", V, 4)):
        n = len(P)
        triples = [(r, c, P[r][c] - 1) for r in range(n) for c in range(n) if P[r][c]]
        target = (sorted([n, n] + [b] * (n - 2)), sorted([n] * b + [2] * (n - b)))
        same = []
        for nm, od in zip(names, order):
            cells = set((t[od[0]], t[od[1]]) for t in triples)
            prof = (sorted(sum(1 for x in cells if x[0] == r) for r in range(n)),
                    sorted(sum(1 for x in cells if x[1] == c) for c in range(n)))
            print("     %s %s: rows %s columns %s" % (name, nm, prof[0], prof[1]))
            if prof == target:
                same.append(nm)
        check(same == ["(r,c,s)"], "%s: only the identity conjugate has the fill profile of PLS(2,%d;%d)" % (name, b, n))
    print()


def s10():
    print("S10. single columns")
    for name, P, b in (("W", W, 3), ("V", V, 4)):
        n = len(P)
        E, D = E_sets(P, b), D_sets(P, b)
        full = set(range(1, n + 1))
        for c in sorted(D):
            sol = next((p for p in permutations(sorted(full - D[c]))
                        if all(p[t] not in E[3 + t] for t in range(n - 2))), None)
            check(sol is not None, "%s column %d can be filled on its own, e.g. rows 3..%d get %s" % (name, c, n, sol))
    print()


def s11():
    print("S11. counts over PLS(2,3;n) with first row 1..n (third enumeration; results cached by the")
    print("     sorted row sets and sorted column pairs, which determine both properties)")
    expected = {5: (1680, 432, 432, 0), 6: (501888, 12672, 10368, 2304)}
    for n in (5, 6):
        cache = {}
        tot = nonc = gam = odd = 0
        for P in enumerate_pls2b(n, 3):
            tot += 1
            E, D = E_sets(P, 3), D_sets(P, 3)
            key = (tuple(sorted(tuple(sorted(e)) for e in E.values())),
                   tuple(sorted(tuple(sorted(d)) for d in D.values())))
            if key not in cache:
                cache[key] = (count_completions(P, stop_at_one=True) == 0, criterion(P, 3), mu(P, 3))
            nc, g, m = cache[key]
            nonc += nc
            gam += g
            odd += nc and not g
            if g and not nc:
                FAILS.append("a member of Gamma_3 is completable")
        check((tot, nonc, gam, odd) == expected[n],
              "n=%d: squares %d, non-completable %d, in Gamma_3 %d, non-completable and not in Gamma_3 %d (classes %d)"
              % (n, tot, nonc, gam, odd, len(cache)))
        mus = sorted(set(v[2] for v in cache.values() if v[1]))
        check(all(x >= n - 1 for x in mus),
              "n=%d: Corollary 3a, every class in Gamma_3 has mu >= n - 1 = %d (values of mu: %s)" % (n, n - 1, mus))
        low = sorted(set(v[2] for v in cache.values() if v[0] and not v[1]))
        print("     n=%d: values of mu over the non-completable classes outside Gamma_3: %s" % (n, low))
    print()


def main():
    with open(__file__, "rb") as f:
        print("km1_hand.py sha256:", hashlib.sha256(f.read()).hexdigest())
    print("python:", sys.version.replace("\n", " "))
    print()
    import time
    for f in (s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11):
        t0 = time.time()
        f()
        sys.stdout.flush()
        print("%s done in %d s" % (f.__name__, round(time.time() - t0)), file=sys.stderr)
    print("failed checks: %d" % len(FAILS))
    print("PASS" if not FAILS else "FAIL")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
