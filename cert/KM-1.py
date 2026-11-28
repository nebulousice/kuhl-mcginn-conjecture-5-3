"""KM-1 primary certificate (exact integer / finite-set computation, pure Python, no floats).

Claim KM-1: Kuhl-McGinn Conjecture 5.3 (Australas. J. Combin. 68(2) (2017) 186-201, p. 197)
    "Let A in PLS(2,b;n). Then A cannot be completed if and only if A in Gamma_b."
fails ("only if" direction) at (b,n) = (3,6) and (4,7).

Definitions used (audited against the PDF text layer, see CERT.md):
  * PLS(a,b;n): partial Latin squares of order n over [n] whose first a rows and first b columns
    are filled, all other cells empty.
  * Bad array (Def. 5.1): b+2 <= n <= 2b+1, n = b+1+j, j <= i <= b; there is T subset [n],
    |T| = i, contained in each of the bottom k rows (b+j-i <= k <= b), and the last column
    contains 2 symbols from [n] \\ T.
  * Gamma_b: arrays isotopic (rows, columns, symbols permuted) to a bad array in PLS(2,b;n).

Isotopy reduction used HERE (the cross-check KM-1_x.js does NOT use it; it applies the
definition literally over row orders and last-column choices):
  An isotopism between two members of PLS(2,b;n) (b < n-1) maps rows {1,2} to {1,2},
  columns [b] to [b], rows 3..n to rows 3..n, empty columns to empty columns (count filled cells).
  Def. 5.1 only looks at the SET of symbols in each bottom row (E_r) and the SET of the two
  symbols of the last column (D_j); these sets are carried along by symbol permutations and
  are unchanged by permuting columns within [b] or swapping rows 1,2.  Hence
     A in Gamma_b  <=>  exists empty column c, a set K of k rows >= 3, a set T of i symbols with
                        T subset E_r (r in K), T disjoint from D_c, j<=i<=b, b+j-i<=k<=b.
  (Move the rows of K to the bottom and column c to the end.)

Sections:
  A. The (3,6) square W of BRIEF section 6 L3: shape, PLS, non-completability by exhaustive
     enumeration of all 6^4 row orderings, the human-checkable 16-case table and the 2-case
     argument of the brief, and W not in Gamma_3.
  B. A (4,7) square V: shape, PLS, non-completability (exhaustive row-wise search), not in Gamma_4.
  C. Counts over all members of PLS(2,3;n) with first row 1..n, n = 5, 6:
       expected n=5: 1680 squares, 432 non-completable, 432 in Gamma_3, 0 non-completable not in Gamma_3
       expected n=6: 501888, 12672, 10368, 2304.
Exit code 0 and final line "PASS" iff every check holds.
"""
import sys
import platform
import hashlib
import datetime
import subprocess
from itertools import permutations, combinations, product

FAILS = []


def check(cond, msg):
    print(("  ok    " if cond else "  FAIL  ") + msg)
    if not cond:
        FAILS.append(msg)


# ------------------------------------------------------------------ generic helpers
def shape_ok(P, a, b):
    n = len(P)
    return all(len(r) == n for r in P) and all(
        (P[i][j] != 0) == (i < a or j < b) for i in range(n) for j in range(n))


def is_pls(P):
    n = len(P)
    lines = [list(r) for r in P] + [[P[i][j] for i in range(n)] for j in range(n)]
    for ln in lines:
        s = [x for x in ln if x != 0]
        if len(s) != len(set(s)) or any(not (1 <= x <= n) for x in s):
            return False
    return True


def rows_cols(P, a, b):
    n = len(P)
    E = [frozenset(P[r][:b]) for r in range(a, n)]          # symbols in filled part of row r
    D = [frozenset(P[i][c] for i in range(a)) for c in range(b, n)]   # symbols in empty column c
    return E, D


def completions_exhaustive(P, a, b):
    """Number of Latin squares extending P: every row r >= a gets an ordering of its missing
    symbols in columns b..n-1 (this is forced: a Latin row contains every symbol once).
    Row-wise DFS with column checks; exact count, no heuristics."""
    n = len(P)
    full = set(range(1, n + 1))
    E, D = rows_cols(P, a, b)
    opts = [list(permutations(sorted(full - E[r]))) for r in range(n - a)]
    colused = [set(D[c]) for c in range(n - b)]   # rows 1..a of column c

    def rec(r):
        if r == n - a:
            return 1
        tot = 0
        for p in opts[r]:
            if all(p[c] not in colused[c] for c in range(n - b)):
                for c in range(n - b):
                    colused[c].add(p[c])
                tot += rec(r + 1)
                for c in range(n - b):
                    colused[c].discard(p[c])
        return tot

    return rec(0)


def in_gamma(P, a, b):
    """Gamma_b membership via the isotopy reduction in the module docstring.
    Returns a witness (column, rows K, T) or None."""
    n = len(P)
    j = n - b - 1
    if not (b + 2 <= n <= 2 * b + 1):
        return None
    E, D = rows_cols(P, a, b)
    R = n - a
    for c in range(n - b):
        for k in range(1, b + 1):
            for K in combinations(range(R), k):
                common = frozenset.intersection(*[E[r] for r in K]) - D[c]
                for i in range(j, b + 1):
                    if b + j - i <= k <= b and len(common) >= i:
                        T = sorted(common)[:i]
                        return (c + b + 1, [r + a + 1 for r in K], T)
    return None


def column_fillable_alone(P, a, b):
    """For each empty column: can its empty cells be filled (distinct symbols, avoiding the
    row's filled symbols and the column's symbols)?  Brute force over orderings."""
    n = len(P)
    full = set(range(1, n + 1))
    E, D = rows_cols(P, a, b)
    res = []
    for c in range(n - b):
        need = sorted(full - D[c])
        res.append(any(all(p[r] not in E[r] for r in range(n - a)) for p in permutations(need)))
    return res


def show(P):
    for r in P:
        print("     " + " ".join(str(x) if x else "." for x in r))


# ------------------------------------------------------------------ header
def header():
    root = None
    try:
        root = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True,
                              cwd=sys.path[0] or ".").stdout.strip()
    except Exception:
        pass
    with open(__file__, "rb") as f:
        sha = hashlib.sha256(f.read()).hexdigest()
    print("KM-1 primary certificate (Python, exact finite enumeration)")
    print("command : python " + " ".join(sys.argv))
    print("date    : " + datetime.datetime.now().astimezone().isoformat(timespec="seconds"))
    print("commit  : " + str(root))
    print("script sha256: " + sha)
    print("python  : " + sys.version.replace("\n", " ") + " on " + platform.platform())
    print("libraries: standard library only (itertools)")
    print()


# ------------------------------------------------------------------ A. the (3,6) square
W = [[1, 2, 3, 4, 5, 6],
     [6, 5, 4, 2, 3, 1],
     [4, 1, 5, 0, 0, 0],
     [2, 3, 1, 0, 0, 0],
     [5, 6, 2, 0, 0, 0],
     [3, 4, 6, 0, 0, 0]]


def section_A():
    print("A. (b,n) = (3,6): the square W of BRIEF section 6 L3")
    show(W)
    n, a, b = 6, 2, 3
    check(shape_ok(W, a, b), "W has the shape of PLS(2,3;6)")
    check(is_pls(W), "W is a partial Latin square over [6]")
    full = set(range(1, n + 1))
    E, D = rows_cols(W, a, b)
    print("     row sets E_3..E_6 =", [sorted(e) for e in E], "; column pairs D_4..D_6 =", [sorted(d) for d in D])

    # A2: completely unpruned enumeration of all 6^4 = 1296 choices of row orderings
    cand = [list(permutations(sorted(full - E[r]))) for r in range(4)]
    total = good = 0
    for choice in product(*cand):
        total += 1
        L = [row[:] for row in W]
        for r in range(4):
            L[r + 2][3:] = list(choice[r])
        if all(sorted(L[i]) == list(range(1, 7)) for i in range(6)) and \
           all(sorted(L[i][jj] for i in range(6)) == list(range(1, 7)) for jj in range(6)):
            good += 1
    check(total == 1296 and good == 0,
          "all %d candidate fillings (every ordering of each row's 3 missing symbols) checked: %d are Latin" % (total, good))
    check(completions_exhaustive(W, a, b) == 0, "row-wise DFS count of completions of W = 0")

    # A3: human-checkable table
    allowed = []
    for r in range(4):
        al = [p for p in cand[r] if all(p[c] not in D[c] for c in range(3))]
        allowed.append(al)
        print("     row %d: fillings of columns 4-6 avoiding the column pairs: %s" % (r + 3, al))
    expect = [[(3, 6, 2), (6, 2, 3)], [(5, 6, 4), (6, 4, 5)], [(1, 4, 3), (3, 1, 4)], [(1, 2, 5), (5, 1, 2)]]
    check(allowed == expect, "each of rows 3-6 has exactly the two fillings stated in the brief")
    print("     the 16 combinations and a repeated symbol in a column (certificate table):")
    all_fail = True
    for choice in product(*allowed):
        bad = None
        for c in range(3):
            col = [choice[r][c] for r in range(4)]
            dup = [s for s in set(col) if col.count(s) > 1]
            if dup:
                bad = (c + 4, min(dup))
                break
        all_fail &= bad is not None
        print("       %s -> column %s repeats symbol %s" % (" ".join("".join(map(str, p)) for p in choice),
                                                          bad[0] if bad else "-", bad[1] if bad else "-"))
    check(all_fail, "every one of the 16 combinations repeats a symbol in some column")

    # the 2-case argument of the brief
    case3 = [p for p in allowed[0] if p[0] == 3][0]   # row 3 starts with 3
    f5 = [p for p in allowed[2] if p[0] != 3]
    f6 = [p for p in allowed[3] if p[0] not in (3, f5[0][0])] if len(f5) == 1 else []
    f4 = [p for p in allowed[1] if p[0] not in (3, f5[0][0], f6[0][0])] if len(f6) == 1 else []
    ok1 = (len(f5) == 1 and f5[0] == (1, 4, 3) and len(f6) == 1 and f6[0] == (5, 1, 2)
           and len(f4) == 1 and f4[0] == (6, 4, 5)
           and [case3[1], f4[0][1], f5[0][1], f6[0][1]].count(4) == 2)
    check(ok1, "case row 3 = (3,6,2): column 4 forces rows 5,6,4 = 143, 512, 645; column 5 gets 4 twice")
    case6 = [p for p in allowed[0] if p[0] == 6][0]   # row 3 starts with 6
    g4 = [p for p in allowed[1] if p[0] != 6]
    g6 = [p for p in allowed[3] if p[0] not in (6, g4[0][0])] if len(g4) == 1 else []
    g5 = [p for p in allowed[2] if p[0] not in (6, g4[0][0], g6[0][0])] if len(g6) == 1 else []
    ok2 = (len(g4) == 1 and g4[0] == (5, 6, 4) and len(g6) == 1 and g6[0] == (1, 2, 5)
           and len(g5) == 1 and g5[0] == (3, 1, 4)
           and [case6[1], g4[0][1], g5[0][1], g6[0][1]].count(2) == 2)
    check(ok2, "case row 3 = (6,2,3): column 4 forces rows 4,6,5 = 564, 125, 314; column 5 gets 2 twice")

    # A4: not in Gamma_3
    mx = max(k + len(frozenset.intersection(*[E[r] for r in K]))
             for k in range(1, 5) for K in combinations(range(4), k))
    check(mx == 4, "max over nonempty row sets K of |K| + |common symbols of K| = %d (< n-1 = 5)" % mx)
    pair = sorted(len(E[x] & E[y]) for x, y in combinations(range(4), 2))
    check(pair == [1] * 6, "row sets meet pairwise in exactly one symbol: %s" % pair)
    check(in_gamma(W, a, b) is None, "W is not in Gamma_3 (no column c, rows K, symbols T as in Def. 5.1)")
    check(column_fillable_alone(W, a, b) == [True] * 3, "each empty column of W can be filled on its own")
    print()


# ------------------------------------------------------------------ B. the (4,7) square
V = [[1, 2, 3, 4, 5, 6, 7],
     [5, 3, 6, 7, 2, 4, 1],
     [6, 4, 5, 1, 0, 0, 0],
     [4, 1, 2, 3, 0, 0, 0],
     [7, 5, 1, 2, 0, 0, 0],
     [3, 6, 7, 5, 0, 0, 0],
     [2, 7, 4, 6, 0, 0, 0]]


def section_B():
    print("B. (b,n) = (4,7): the square V")
    show(V)
    n, a, b = 7, 2, 4
    check(shape_ok(V, a, b), "V has the shape of PLS(2,4;7)")
    check(is_pls(V), "V is a partial Latin square over [7]")
    E, D = rows_cols(V, a, b)
    print("     row sets E_3..E_7 =", [sorted(e) for e in E], "; column pairs D_5..D_7 =", [sorted(d) for d in D])
    check(completions_exhaustive(V, a, b) == 0, "row-wise DFS count of completions of V = 0 (all 6^5 = 7776 orderings covered)")
    check(in_gamma(V, a, b) is None, "V is not in Gamma_4")
    check(column_fillable_alone(V, a, b) == [True] * 3, "each empty column of V can be filled on its own")
    print()


# ------------------------------------------------------------------ C. counts
def enumerate_pls23(n):
    row1 = list(range(1, n + 1))
    R = n - 2
    for row2 in permutations(row1):
        if any(row2[x] == row1[x] for x in range(n)):
            continue
        s = [[x for x in row1 if x not in (row1[c], row2[c])] for c in range(3)]
        for c1 in permutations(s[0]):
            for c2 in permutations(s[1]):
                if any(c2[r] == c1[r] for r in range(R)):
                    continue
                for c3 in permutations(s[2]):
                    if any(c3[r] in (c1[r], c2[r]) for r in range(R)):
                        continue
                    yield [row1, list(row2)] + [[c1[r], c2[r], c3[r]] + [0] * (n - 3) for r in range(R)]


def section_C():
    print("C. counts over PLS(2,3;n) with first row 1..n")
    print("     (results cached by the multisets of row sets and column pairs, which determine both")
    print("      completability and Gamma_3 membership: both tests use only E_r and D_c)")
    expected = {5: (1680, 432, 432, 0), 6: (501888, 12672, 10368, 2304)}
    for n in (5, 6):
        cache = {}
        tot = nonc = gam = odd = 0
        for P in enumerate_pls23(n):
            tot += 1
            E, D = rows_cols(P, 2, 3)
            key = (tuple(sorted(tuple(sorted(e)) for e in E)), tuple(sorted(tuple(sorted(d)) for d in D)))
            if key not in cache:
                comp = completions_exhaustive(P, 2, 3) > 0
                g = in_gamma(P, 2, 3) is not None
                if g and comp:
                    FAILS.append("n=%d: a member of Gamma_3 is completable %s" % (n, P))
                cache[key] = (comp, g)
            comp, g = cache[key]
            nonc += not comp
            gam += g
            odd += (not comp) and (not g)
        got = (tot, nonc, gam, odd)
        print("     n=%d: squares %d, rectangle classes %d, non-completable %d, in Gamma_3 %d, non-completable and not in Gamma_3 %d"
              % (n, tot, len(cache), nonc, gam, odd))
        check(got == expected[n], "n=%d counts equal %s" % (n, expected[n]))
    print()


def main():
    header()
    section_A()
    section_B()
    section_C()
    print("failed checks: %d" % len(FAILS))
    print("PASS" if not FAILS else "FAIL")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
