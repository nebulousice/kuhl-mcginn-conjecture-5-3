"""Shared helpers for the Kuhl-McGinn PLS(2,3;n) target (exploration code, not a certificate).

Conventions (Kuhl-McGinn 2017, Casselgren-Goransson 2020):
  * PLS(a,b;n): n x n partial Latin squares over [n] = {1..n} whose first a rows and
    first b columns are filled and all other cells are empty.
  * A square is a list of n lists; empty cells are 0; symbols are 1..n.
  * Rectangle form: for rows i > a, E_i = set of symbols in the filled columns of row i;
    for columns j > b, D_j = set of symbols in the filled rows of column j.
    P is completable iff the (n-a) x (n-b) empty rectangle can be filled with a Latin
    array X such that X(i,j) is not in E_i or D_j.  (Rows 1..a and columns 1..b of P are
    already Latin, so nothing else of P matters.)

Two independent completion routines:
  solve_exact_cover  - Algorithm X (Knuth) on (cell), (row,symbol), (column,symbol)
  solve_dfs          - bitmask depth-first search on the cell with fewest candidates
"""
import random


# ---------------------------------------------------------------- basic checks
def is_pls(P):
    n = len(P)
    for line in list(P) + [list(c) for c in zip(*P)]:
        s = [x for x in line if x]
        if len(s) != len(set(s)) or any(x < 1 or x > n for x in s):
            return False
    return True


def is_latin(L):
    n = len(L)
    full = set(range(1, n + 1))
    return all(set(r) == full for r in L) and all(set(c) == full for c in zip(*L))


def extends(L, P):
    return all(P[i][j] in (0, L[i][j]) for i in range(len(P)) for j in range(len(P)))


def shape_ok(P, a, b):
    n = len(P)
    return all((P[i][j] != 0) == (i < a or j < b) for i in range(n) for j in range(n))


def rect_form(P, a=2, b=3):
    """Return (E, D): E[i] for rows a..n-1, D[j] for columns b..n-1 (frozensets)."""
    n = len(P)
    E = [frozenset(P[i][:b]) for i in range(a, n)]
    D = [frozenset(P[i][j] for i in range(a)) for j in range(b, n)]
    return E, D


# ---------------------------------------------------------------- solver 1: exact cover
def solve_exact_cover(n, E, D):
    """Fill the len(E) x len(D) rectangle; return list of rows or None (exhaustive)."""
    R, C = len(E), len(D)
    full = set(range(1, n + 1))
    A = [full - E[i] for i in range(R)]
    B = [full - D[j] for j in range(C)]
    if any(len(x) != C for x in A) or any(len(x) != R for x in B):
        return None
    Y = {}
    for i in range(R):
        for j in range(C):
            for s in A[i] & B[j]:
                Y[(i, j, s)] = [("c", i, j), ("r", i, s), ("k", j, s)]
    X = {}
    for i in range(R):
        for j in range(C):
            X[("c", i, j)] = set()
        for s in A[i]:
            X[("r", i, s)] = set()
    for j in range(C):
        for s in B[j]:
            X[("k", j, s)] = set()
    for o, cons in Y.items():
        for c in cons:
            X[c].add(o)
    sol = []

    def select(o):
        removed = []
        for c in Y[o]:
            for o2 in X[c]:
                for c2 in Y[o2]:
                    if c2 != c:
                        X[c2].remove(o2)
            removed.append(X.pop(c))
        return removed

    def deselect(o, removed):
        for c in reversed(Y[o]):
            X[c] = removed.pop()
            for o2 in X[c]:
                for c2 in Y[o2]:
                    if c2 != c:
                        X[c2].add(o2)

    def search():
        if not X:
            return True
        c = min(X, key=lambda c: len(X[c]))
        if not X[c]:
            return False
        for o in list(X[c]):
            sol.append(o)
            rem = select(o)
            if search():
                return True
            deselect(o, rem)
            sol.pop()
        return False

    if not search():
        return None
    G = [[0] * C for _ in range(R)]
    for (i, j, s) in sol:
        G[i][j] = s
    return G


# ---------------------------------------------------------------- solver 2: bitmask DFS
def solve_dfs(n, E, D):
    R, C = len(E), len(D)
    fullm = (1 << n) - 1
    rowm = [fullm & ~sum(1 << (s - 1) for s in E[i]) for i in range(R)]
    colm = [fullm & ~sum(1 << (s - 1) for s in D[j]) for j in range(C)]
    if any(bin(m).count("1") != C for m in rowm) or any(bin(m).count("1") != R for m in colm):
        return None
    G = [[0] * C for _ in range(R)]

    def rec(left):
        if left == 0:
            return True
        best = None
        bc = 99
        for i in range(R):
            ri = rowm[i]
            Gi = G[i]
            for j in range(C):
                if Gi[j] == 0:
                    m = ri & colm[j]
                    c = bin(m).count("1")
                    if c < bc:
                        bc, best = c, (i, j, m)
                        if c == 0:
                            return False
        # every symbol still owed to a row (column) needs a free cell that accepts it
        for i in range(R):
            m = 0
            for j in range(C):
                if G[i][j] == 0:
                    m |= colm[j]
            if rowm[i] & ~m:
                return False
        for j in range(C):
            m = 0
            for i in range(R):
                if G[i][j] == 0:
                    m |= rowm[i]
            if colm[j] & ~m:
                return False
        i, j, m = best
        while m:
            bit = m & -m
            m ^= bit
            G[i][j] = bit.bit_length()
            rowm[i] ^= bit
            colm[j] ^= bit
            if rec(left - 1):
                return True
            rowm[i] ^= bit
            colm[j] ^= bit
            G[i][j] = 0
        return False

    return G if rec(R * C) else None


def check_rect(n, E, D, G):
    """Independent check of a rectangle filling."""
    R, C = len(E), len(D)
    full = set(range(1, n + 1))
    return (all(set(G[i]) == full - E[i] for i in range(R))
            and all({G[i][j] for i in range(R)} == full - D[j] for j in range(C)))


def complete(P, a=2, b=3, solver=solve_exact_cover):
    """Return a completion of P (list of lists) or None."""
    n = len(P)
    E, D = rect_form(P, a, b)
    G = solver(n, E, D)
    if G is None:
        return None
    L = [row[:] for row in P]
    for i in range(a, n):
        for j in range(b, n):
            L[i][j] = G[i - a][j - b]
    assert is_latin(L) and extends(L, P)
    return L


# ---------------------------------------------------------------- single-column Hall test
def column_hall_ok(n, E, D):
    """True iff every empty column can be filled on its own (matching rows -> symbols).
    A failure is a Hall violation inside one column, i.e. a 'bad array' pattern
    (Kuhl-McGinn Def. 5.1; see BRIEF section 6)."""
    full = set(range(1, n + 1))
    R = len(E)
    for Dj in D:
        adj = [sorted(full - E[i] - Dj) for i in range(R)]
        match = {}

        def aug(i, seen):
            for s in adj[i]:
                if s in seen:
                    continue
                seen.add(s)
                if s not in match or aug(match[s], seen):
                    match[s] = i
                    return True
            return False

        if sum(aug(i, set()) for i in range(R)) < R:
            return False
    return True


# ---------------------------------------------------------------- cycle types
def necklace(bits):
    """Canonical rotation of a 0/1 string: the lexicographically largest one."""
    return max(bits[k:] + bits[:k] for k in range(len(bits)))


def cycle_type(P, b=3):
    """Cycle type of the (1,2)-row-permutation sigma(P[0][j]) = P[1][j] (C-G section 3.1):
    a sorted tuple of (necklace, multiplicity). A symbol is labelled 1 iff it lies in the
    upper-left 1 x b subarray."""
    n = len(P)
    sigma = {P[0][j]: P[1][j] for j in range(n)}
    corner = set(P[0][:b])
    seen, out = set(), {}
    for s in range(1, n + 1):
        if s in seen:
            continue
        cyc, x = [], s
        while x not in seen:
            seen.add(x)
            cyc.append(x)
            x = sigma[x]
        w = necklace("".join("1" if y in corner else "0" for y in cyc))
        out[w] = out.get(w, 0) + 1
    return tuple(sorted(out.items()))


# C-G Theorem 3.3 families; value = the cycles other than the (00) cycles, as necklaces
# (101 ~ 110 and 10101 ~ 11010 under rotation).
FAMILIES = {
    "a": (("10", 3),),
    "b": (("10", 1), ("11", 1)),
    "c": (("10", 1), ("110", 1)),
    "d": (("10", 1), ("1010", 1)),
    "e": (("111", 1),),
    "f": (("1110", 1),),
    "g": (("11010", 1),),
    "h": (("101010", 1),),
}
REDUCED_CYCLES = {"00", "10", "11", "110", "111", "1010", "1110", "11010", "101010"}


def family(ct):
    """Letter a-h if the cycle type is one of the C-G families (any number of 00 cycles)."""
    rest = tuple(sorted((w, m) for (w, m) in ct if w != "00"))
    for k, v in FAMILIES.items():
        if rest == tuple(sorted(v)):
            return k
    return None


def completely_reduced(ct):
    return all(w in REDUCED_CYCLES for (w, _) in ct)


# ---------------------------------------------------------------- random instances
def random_columns(n, row1, row2, b, rng):
    """Random Latin fill of rows 3..n of the first b columns (rejection on dead ends)."""
    while True:
        cols = []
        ok = True
        for j in range(b):
            syms = [s for s in range(1, n + 1) if s not in (row1[j], row2[j])]
            for _ in range(400):
                rng.shuffle(syms)
                if all(all(syms[i] != c[i] for c in cols) for i in range(n - 2)):
                    cols.append(syms[:])
                    break
            else:
                ok = False
                break
        if ok:
            return cols


def random_pls(n, rng, b=3, row2=None):
    row1 = list(range(1, n + 1))
    if row2 is None:
        while True:
            row2 = row1[:]
            rng.shuffle(row2)
            if all(x != y for x, y in zip(row1, row2)):
                break
    cols = random_columns(n, row1, row2, b, rng)
    P = [row1[:], row2[:]] + [[cols[j][i] for j in range(b)] + [0] * (n - b) for i in range(n - 2)]
    assert is_pls(P) and shape_ok(P, 2, b)
    return P


def row2_for_family(fam, n):
    """Second row (first row = identity) realising family fam in order n; corner symbols 1,2,3."""
    special = {
        "a": [(1, 4), (2, 5), (3, 6)],
        "b": [(1, 2), (3, 4)],
        "c": [(1, 4, 2), (3, 5)],
        "d": [(1, 4, 2, 5), (3, 6)],
        "e": [(1, 2, 3)],
        "f": [(1, 2, 3, 4)],
        "g": [(1, 4, 2, 5, 3)],
        "h": [(1, 4, 2, 5, 3, 6)],
    }[fam]
    used = sum(len(c) for c in special)
    rest = list(range(used + 1, n + 1))
    if len(rest) % 2:
        raise ValueError("parity: family %s has no member of order %d" % (fam, n))
    cycles = special + [(rest[i], rest[i + 1]) for i in range(0, len(rest), 2)]
    sigma = {}
    for c in cycles:
        for i, x in enumerate(c):
            sigma[x] = c[(i + 1) % len(c)]
    return [sigma[j] for j in range(1, n + 1)]
