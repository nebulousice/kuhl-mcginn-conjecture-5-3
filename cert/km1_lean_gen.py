"""Generate lean/Pipeline/KuhlMcGinn/Main.lean (KM-1 Lean check). Do not edit the output by hand.

Usage: python km1_lean_gen.py <path to Main.lean>

For each partial square Q (W of order 6 with b = 3, V of order 7 with b = 4) the generated file
contains, all checked by the kernel (`decide +kernel`, no native code, standard axioms only):
  * Q is a partial Latin square of the shape PLS(2,b;n) (filled cells exactly rows 1-2 and
    columns 1..b, entries in 1..n, no repeat in any row or column);
  * `not_completable : ¬ ∃ L : Fin n → Fin n → Fin n, IsCompletion L`, where IsCompletion L
    says L is a Latin square (rows and columns injective) agreeing with Q on filled cells;
    symbol s of the paper is stored as the element s - 1 of Fin n.
The proof: a kernel-decided search over the empty cells in row-major order (each cell value
must avoid the symbols of its row and column in Q and differ from earlier cells of its row and
column; the search is exhausted), plus a short general lemma turning a completion into such
an assignment.
"""
import sys

SQUARES = {
    "W": (3, ["123456", "654231", "415", "231", "562", "346"]),
    "V": (4, ["1234567", "5367241", "6451", "4123", "7512", "3675", "2746"]),
}


def block(name, b, rows, control=False):
    n = len(rows[0])
    tbl = [[int(ch) for ch in r] + [0] * (n - len(r)) for r in rows]
    cells = [(r, c) for r in range(2, n) for c in range(b, n)]
    v = lambda r, c: "x%d%d" % (r, c)
    out = []
    o = out.append
    o("namespace %s" % name)
    o("")
    o("/-- The partial square (rows as lists; symbols 1..%d, 0 = empty cell). -/" % n)
    o("def tbl : List (List Nat) :=")
    o("  [" + ",\n   ".join("[" + ", ".join(map(str, r)) + "]" for r in tbl) + "]")
    o("")
    o("/-- Entry of the partial square in row `i`, column `j` (0-based; 0 = empty). -/")
    o("def P (i j : Fin %d) : Nat := (tbl.getD i.val []).getD j.val 0" % n)
    o("")
    o("/-- `P` has the shape of PLS(2,%d;%d): exactly rows 1-2 and columns 1..%d are filled. -/" % (b, n, b))
    o("theorem shape : ∀ i j : Fin %d, (P i j ≠ 0 ↔ (i.val < 2 ∨ j.val < %d)) := by decide +kernel" % (n, b))
    o("")
    o("/-- `P` is a partial Latin square over [%d]. -/" % n)
    o("theorem partial_latin :")
    o("    (∀ i j : Fin %d, P i j ≤ %d) ∧" % (n, n))
    o("    (∀ i j j' : Fin %d, P i j ≠ 0 → P i j = P i j' → j = j') ∧" % n)
    o("    (∀ i i' j : Fin %d, P i j ≠ 0 → P i j = P i' j → i = i') := by decide +kernel" % n)
    o("")
    o("/-- `L` is a Latin square of order %d (symbol `s` stored as `s - 1`) that agrees with `P`. -/" % n)
    o("def IsCompletion (L : Fin %d → Fin %d → Fin %d) : Prop :=" % (n, n, n))
    o("  (∀ i j, P i j ≠ 0 → (L i j).val + 1 = P i j) ∧")
    o("  (∀ i j j', L i j = L i j' → j = j') ∧")
    o("  (∀ i i' j, L i j = L i' j → i = i')")
    o("")
    o("/-- Symbol `v` (stored as `v`) already occurs in row `i` or in column `j` of `P`. -/")
    o("abbrev Forb (i j v : Fin %d) : Prop := (∃ j' : Fin %d, P i j' = v.val + 1) ∨ (∃ i' : Fin %d, P i' j = v.val + 1)" % (n, n, n))
    o("")
    o("/-- `a` may go into the empty cell `(i, j)` as far as `P` is concerned. -/")
    o("abbrev Allowed (i j a : Fin %d) : Prop := ∀ v : Fin %d, Forb i j v → a ≠ v" % (n, n))
    o("")
    o("theorem allowed_of {L : Fin %d → Fin %d → Fin %d} (h : IsCompletion L) (i j : Fin %d)" % (n, n, n, n))
    o("    (hij : P i j = 0) : Allowed i j (L i j) := by")
    o("  obtain ⟨hP, hr, hc⟩ := h")
    o("  intro v hv heq")
    o("  rcases hv with ⟨j', hj'⟩ | ⟨i', hi'⟩")
    o("  · have h1 := hP i j' (by omega)")
    o("    have h2 : L i j = L i j' := by rw [heq]; ext; omega")
    o("    have h3 := hr i j j' h2")
    o("    subst h3; omega")
    o("  · have h1 := hP i' j (by omega)")
    o("    have h2 : L i j = L i' j := by rw [heq]; ext; omega")
    o("    have h3 := hc i i' j h2")
    o("    subst h3; omega")
    o("")
    if control:
        o("/-- Positive control: the cyclic Latin square `(i + j) mod %d` completes this `P`, so the" % n)
        o("definitions above are satisfiable when they should be. -/")
        o("def Lc (i j : Fin %d) : Fin %d := ⟨(i.val + j.val) %% %d, Nat.mod_lt _ (by decide)⟩" % (n, n, n))
        o("")
        o("theorem completable : ∃ L : Fin %d → Fin %d → Fin %d, IsCompletion L :=" % (n, n, n))
        o("  ⟨Lc, by unfold IsCompletion; decide +kernel⟩")
        o("")
        o("end %s" % name)
        o("")
        return out
    # search theorem
    o("set_option synthInstance.maxSize 1000000 in")
    o("set_option synthInstance.maxHeartbeats 0 in")
    o("set_option maxRecDepth 100000 in")
    o("/-- Exhaustive kernel search over the empty cells (row-major): no assignment survives. -/")
    o("theorem search :")
    holes = []
    for (r, c) in cells:
        hyps = ["Allowed %d %d %s" % (r, c, v(r, c))]
        for r2 in range(2, r):
            hyps.append("%s ≠ %s" % (v(r, c), v(r2, c)))
        for c2 in range(b, c):
            hyps.append("%s ≠ %s" % (v(r, c2), v(r, c)))
        holes.append(len(hyps))
        o("    ∀ %s : Fin %d, %s →" % (v(r, c), n, " → ".join(hyps)))
    o("    False := by decide +kernel")
    o("")
    o("/-- **The partial square cannot be completed to a Latin square.** -/")
    o("theorem not_completable : ¬ ∃ L : Fin %d → Fin %d → Fin %d, IsCompletion L := by" % (n, n, n))
    o("  rintro ⟨L, h⟩")
    o("  have A : ∀ i j, P i j = 0 → Allowed i j (L i j) := allowed_of h")
    o("  have R : ∀ i j j', j ≠ j' → L i j ≠ L i j' := fun i j j' hne e => hne (h.2.1 i j j' e)")
    o("  have C : ∀ i i' j, i ≠ i' → L i j ≠ L i' j := fun i i' j hne e => hne (h.2.2 i i' j e)")
    args = []
    for (r, c), k in zip(cells, holes):
        args.append("(L %d %d)" % (r, c) + " ?_" * k)
    o("  refine search " + "\n    ".join(args))
    o("  all_goals first")
    o("    | exact A _ _ (by decide)")
    o("    | exact R _ _ _ (by decide)")
    o("    | exact C _ _ _ (by decide)")
    o("")
    o("end %s" % name)
    o("")
    return out


def main(path):
    lines = [
        "import Mathlib.Data.Fintype.Basic",
        "",
        "/-! Generated by targets/kuhl-mcginn-pls/cert/km1_lean_gen.py -- do not edit.",
        "",
        "# KM-1: two non-completable partial Latin squares (Kuhl–McGinn Conjecture 5.3)",
        "",
        "Source: J. Kuhl, D. McGinn, Australas. J. Combin. 68(2) (2017) 186–201, Conjecture 5.3.",
        "`W ∈ PLS(2,3;6)` and `V ∈ PLS(2,4;7)` are partial Latin squares that cannot be completed.",
        "That neither is isotopic to a bad array (Def. 5.1) is NOT formalized here; it is certified",
        "by `targets/kuhl-mcginn-pls/cert/KM-1.py` and `KM-1_x.js`.",
        "Everything below is checked by `decide +kernel` plus short tactic proofs; no `native_decide`.",
        "-/",
        "",
        "namespace KuhlMcGinn",
        "",
    ]
    for name, (b, rows) in SQUARES.items():
        lines += block(name, b, rows)
    # positive control: rows 1-2 and columns 1-3 of the cyclic Latin square of order 6
    cyc = [[(i + j) % 6 + 1 for j in range(6)] for i in range(6)]
    crow = ["".join(str(cyc[i][j]) for j in range(6 if i < 2 else 3)) for i in range(6)]
    lines += block("Control", 3, crow, control=True)
    lines += ["end KuhlMcGinn", ""]
    for name in SQUARES:
        lines.append("#print axioms KuhlMcGinn.%s.shape" % name)
        lines.append("#print axioms KuhlMcGinn.%s.partial_latin" % name)
        lines.append("#print axioms KuhlMcGinn.%s.not_completable" % name)
    lines.append("#print axioms KuhlMcGinn.Control.completable")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main(sys.argv[1])
