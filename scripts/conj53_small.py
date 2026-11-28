"""Test of Kuhl-McGinn Conjecture 5.3 for b = 3 in orders 5 and 6 at the level of squares
(numerical evidence; not a certificate).

Conjecture 5.3 (AJC 68(2) (2017), p. 197): A in PLS(2,b;n) cannot be completed if and only
if A is isotopic to a bad array (Definition 5.1).  A bad array has k bottom rows that all
contain a set T of i symbols, and a last column whose two symbols lie outside T, with
k + i + 2 > n.  Up to isotopism this says: some empty column fails Hall's condition on its
own (see BRIEF section 6 for the two-line equivalence).  `bad_array` below tests the
definition directly (all row subsets, all empty columns); `column_hall_ok` tests the
matching form.  Both are compared.

Method: enumerate every member of PLS(2,3;n) with first row 1..n (all second rows, all
fillings of columns 1-3), solve the completion by a naive row-by-row enumeration that is
independent of pls.solve_exact_cover and pls.solve_dfs, and compare all three.

Run:  python conj53_small.py        (about 1 minute)
"""
import sys
import time
from itertools import permutations, combinations

from pls import is_pls, shape_ok, rect_form, solve_exact_cover, solve_dfs, column_hall_ok, complete


def naive_completable(n, E, D):
    """Row-by-row enumeration of all fillings of the empty rectangle."""
    full = set(range(1, n + 1))
    R, C = len(E), len(D)
    row_opts = []
    for i in range(R):
        opts = [p for p in permutations(sorted(full - E[i]))
                if all(p[j] not in D[j] for j in range(C))]
        row_opts.append(opts)
    used = [set() for _ in range(C)]

    def rec(i):
        if i == R:
            return True
        for p in row_opts[i]:
            if all(p[j] not in used[j] for j in range(C)):
                for j in range(C):
                    used[j].add(p[j])
                if rec(i + 1):
                    return True
                for j in range(C):
                    used[j].discard(p[j])
        return False

    return rec(0)


def bad_array(n, E, D):
    """Definition 5.1 up to isotopism: rows K (|K| = k), T = common symbols of the E_i (i in K)
    minus D_j, and k + |T| + 2 > n for some empty column j."""
    R = len(E)
    for Dj in D:
        for k in range(1, R + 1):
            for K in combinations(range(R), k):
                T = set.intersection(*[set(E[i]) for i in K]) - Dj
                if T and k + len(T) + 2 > n:
                    return True
    return False


def enumerate_pls(n):
    """All P in PLS(2,3;n) with first row 1..n."""
    row1 = list(range(1, n + 1))
    rows = list(range(n - 2))
    for row2 in permutations(row1):
        if any(row2[j] == row1[j] for j in range(n)):
            continue
        s = [[x for x in row1 if x not in (row1[j], row2[j])] for j in range(3)]
        for c1 in permutations(s[0]):
            for c2 in permutations(s[1]):
                if any(c2[i] == c1[i] for i in rows):
                    continue
                for c3 in permutations(s[2]):
                    if any(c3[i] == c1[i] or c3[i] == c2[i] for i in rows):
                        continue
                    yield [row1, list(row2)] + [[c1[i], c2[i], c3[i]] + [0] * (n - 3) for i in rows]


def main():
    print("  n  squares(row1=id)  rect-classes  non-completable  bad arrays  non-completable-but-not-bad")
    for n in (5, 6):
        t0 = time.time()
        cache = {}
        tot = nonc = bad = odd = 0
        witness = None
        for P in enumerate_pls(n):
            tot += 1
            E, D = rect_form(P)
            key = (tuple(sorted(tuple(sorted(e)) for e in E)), tuple(sorted(tuple(sorted(d)) for d in D)))
            if key not in cache:
                a = naive_completable(n, E, D)
                b = solve_exact_cover(n, E, D) is not None
                c = solve_dfs(n, E, D) is not None
                assert a == b == c, (P, a, b, c)
                h = column_hall_ok(n, E, D)
                bd = bad_array(n, E, D)
                assert bd == (not h), (P, bd, h)
                cache[key] = (a, bd)
            a, bd = cache[key]
            nonc += (not a)
            bad += bd
            if bd:
                assert not a
            if (not a) and (not bd):
                odd += 1
                if witness is None:
                    witness = P
        print("  %d  %16d  %12d  %15d  %10d  %27d   (%.0f s)" % (
            n, tot, len(cache), nonc, bad, odd, time.time() - t0))
        if witness:
            print("  first non-completable square of order %d that is not a bad array:" % n)
            for r in witness:
                print("     " + " ".join(str(x) if x else "." for x in r))
            assert is_pls(witness) and shape_ok(witness, 2, 3) and complete(witness) is None
        sys.stdout.flush()

    # the explicit witness used in the brief
    W = [[1, 2, 3, 4, 5, 6],
         [6, 5, 4, 2, 3, 1],
         [4, 1, 5, 0, 0, 0],
         [2, 3, 1, 0, 0, 0],
         [5, 6, 2, 0, 0, 0],
         [3, 4, 6, 0, 0, 0]]
    assert is_pls(W) and shape_ok(W, 2, 3)
    E, D = rect_form(W)
    res = (naive_completable(6, E, D), solve_exact_cover(6, E, D) is not None,
           solve_dfs(6, E, D) is not None, column_hall_ok(6, E, D), bad_array(6, E, D))
    print("  brief witness W: completable by naive / exact cover / dfs = %s %s %s; "
          "every column fillable alone = %s; bad array = %s" % res)
    full = set(range(1, 7))
    for i in range(4):
        opts = [p for p in permutations(sorted(full - E[i])) if all(p[j] not in D[j] for j in range(3))]
        print("     row %d: allowed fillings of columns 4-6: %s" % (i + 3, opts))
    return res == (False, False, False, True, False)


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
