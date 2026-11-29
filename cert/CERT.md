# KM-1 certificate (2026-11-27)

**Claim KM-1.** Kuhl–McGinn Conjecture 5.3 ([Australas. J. Combin. 68(2) (2017) 186–201](https://ajc.maths.uq.edu.au/pdf/68/ajc_v68_p186.pdf), p. 197) fails in its "only if" direction at $(b,n)=(3,6)$ and at $(b,n)=(4,7)$: there are members of $PLS(2,b;n)$ that are not completable and not in $\Gamma_b$.

## What is certified

| Item | Primary `KM-1.py` (Python, exact) | Cross-check `KM-1_x.js` (Node.js, exact) | Lean `lean/Pipeline/KuhlMcGinn/Main.lean` |
| --- | --- | --- | --- |
| $W$ (below) is in $PLS(2,3;6)$ | PASS | PASS | formalized (`W.shape`, `W.partial_latin`) |
| $W$ is not completable | PASS: all $6^4=1296$ row orderings tried with no pruning (0 Latin), and a row-wise search count of 0 | PASS: column-matching count of 0 | formalized (`W.not_completable`) |
| $W\notin\Gamma_3$ | PASS: largest value of $\lvert K\rvert+\lvert\bigcap_{r\in K}E_r\rvert$ is 4, below $n-1=5$ | PASS: Def. 5.1 applied literally to all 24 row orders × 3 choices of last column × every admissible $(i,k,T)$ | not formalized |
| $V$ (below) is in $PLS(2,4;7)$ and not completable | PASS | PASS | formalized (`V.shape`, `V.partial_latin`, `V.not_completable`) |
| $V\notin\Gamma_4$ | PASS | PASS (120 row orders × 3 last columns) | not formalized |
| Counts over $PLS(2,3;n)$ with first row $1..n$ | PASS | PASS (different enumeration order, no caching) | not formalized |
| The paper's own bad arrays (Ex. 5.2 at orders 5 and 9; $Y$, $Z$ of §4) are in $\Gamma_b$ and not completable | — | PASS (sanity check of the $\Gamma_b$ code) | — |
| Positive control: a completable $P$ gives `∃ L, IsCompletion L` | — | — | formalized (`Control.completable`) |

Certified constants (copy exactly):

| $n$ | squares (first row $1..n$) | not completable | in $\Gamma_3$ | not completable and not in $\Gamma_3$ |
| --- | --- | --- | --- | --- |
| 5 | 1,680 | 432 | 432 | 0 |
| 6 | 501,888 | 12,672 | 10,368 | 2,304 |

The squares ($W$ comes from the exhaustive enumeration of `scripts/conj53_small.py`; $V$ was found by random search with `scripts/pls.py` and is re-checked here from scratch):

```
W (b=3, n=6)      V (b=4, n=7)
1 2 3 4 5 6       1 2 3 4 5 6 7
6 5 4 2 3 1       5 3 6 7 2 4 1
4 1 5 . . .       6 4 5 1 . . .
2 3 1 . . .       4 1 2 3 . . .
5 6 2 . . .       7 5 1 2 . . .
3 4 6 . . .       3 6 7 5 . . .
                  2 7 4 6 . . .
```

Status (the labels of `KM1_PROOF.md` §7): Theorem KM-1 is **proposed; all computational content certified; parts 1–2 (membership and non-completability) formalized**. Every row of the table above marked PASS in both implementations is **certified**: two independent exact implementations agree and both runs are archived. The theorem as a whole is not certified, because $W\notin\Gamma_3$ and $V\notin\Gamma_4$ rest on the isotopy reduction (audit item 2 below; Lemmas 1–3 of `KM1_PROOF.md`), which is a proof step, not a computation. The value $\lvert K\rvert+\lvert\bigcap E_K\rvert\le4$ for $W$ (that is, $\mu(W)=4$) is printed by the primary only and is therefore **numerical**; the cross-check certifies $W\notin\Gamma_3$ directly. Membership and non-completability of $W$ and $V$ are also **formalized**: `scripts/lean_check.sh KuhlMcGinn` passes, with no `sorry`, standard axioms only, and kernel `decide +kernel` (no `native_decide`). The claim that neither square lies in $\Gamma_b$ is not in Lean.

## Hand-checkable certificate for $W$ (archived in `KM-1.out`, section A)

Row 3 has row set $\{1,4,5\}$, row 4 has $\{1,2,3\}$, row 5 has $\{2,5,6\}$ and row 6 has $\{3,4,6\}$. Columns 4, 5 and 6 contain $\{2,4\}$, $\{3,5\}$ and $\{1,6\}$. In a completion, each of rows 3–6 must put its three missing symbols into columns 4–6, avoiding the symbols already in each column. This leaves exactly two fillings per row:

- row 3: 362 or 623;
- row 4: 564 or 645;
- row 5: 143 or 314;
- row 6: 125 or 512.

All 16 combinations are listed in `KM-1.out`, each with a column that repeats a symbol. The two-case argument of the working notes is checked step by step. Column 4 must contain 1, 3, 5 and 6.

- If row 3 starts with 3, then rows 5, 6 and 4 are forced to 143, 512 and 645, and column 5 gets 4 twice.
- If row 3 starts with 6, then rows 4, 6 and 5 are forced to 564, 125 and 314, and column 5 gets 2 twice.

This section (the two fillings per row, the 16 combinations and the two forced chains) is printed by the primary `KM-1.py` only; `KM-1_x.js` does not compute it. It is therefore **numerical**. The certified statement is the non-completability of $W$ in the table above.

$W\notin\Gamma_3$: the four row sets meet pairwise in exactly one symbol, and no symbol lies in three of them. So $\lvert K\rvert+\lvert\bigcap E_K\rvert\le4<5$ for every nonempty set $K$ of rows.

## Definitions audit (against the PDF)

Source: the AJC PDF, fetched 2026-11-27 (sha256 `bd3b9722a9089612aa0910418a24c683e398c811dc53004a9fecb8846275d257`, 280.9 KB), converted with `pdftotext -enc UTF-8 -layout` (poppler, ucrt64). No visual rendering was done. The PDF is not stored in the repo. The relation signs, which the text layer drops, were afterwards read at glyph level by `prover/km_pdf_glyphs.py` (`prover/km_pdf_glyphs.out`, 19 checks, all pass; `KM1_PROOF.md` §1.1): they are `lessorequalslant` and `greaterorequalslant` of MSAM10 and stand exactly where item 3 below places them.

1. **PLS(a,b;n)** (p. 186): the subset of $PLS(n)$ "in which the first a rows and first b columns are filled, and the remaining cells empty". The scripts and Lean use exactly this definition (`shape_ok`, `shapeIsPLS`, Lean `shape`). **Match.**
2. **Isotopism** (p. 187): $\theta=(\alpha,\beta,\gamma)\in S_n^3$ permutes rows, columns and symbols. Conjugates are defined separately in the next paragraph. **$\Gamma_b$** (p. 197): "the set of isotopisms of bad arrays in PLS(2, b; n)". Conjugates are not included, and the scripts use isotopy only. **Match.**
   - When both arrays lie in $PLS(2,b;n)$ with $n\ge b+2$, an isotopism between them must send rows $\{1,2\}$ to $\{1,2\}$ and columns $[b]$ to $[b]$, by counting filled cells.
   - Def. 5.1 reads only the symbol sets of the bottom $k$ rows and the symbol set of the last column, and it quantifies existentially over $T$. So symbol permutations, permutations of columns $1..b$ and swapping rows 1 and 2 cannot change whether an array is bad.
   - Hence $A\in\Gamma_b$ if and only if some ordering of rows $3..n$, together with some choice of the empty column placed last, makes $A$ a bad array. `KM-1_x.js` enumerates exactly this set.
   - `KM-1.py` and `scripts/conj53_small.py` use the equivalent subset form: there exist an empty column $c$, a set $K$ of rows and a set $T\subseteq\bigcap_{r\in K}E_r\setminus D_c$ with $\lvert K\rvert+\lvert T\rvert\ge n-1$.
   - The bounds $k\le b$, $i\le b$ and $i\ge j$ in Def. 5.1 are automatic once $T\ne\varnothing$. A symbol occurs in at most $b$ of the sets $E_r$, and $\lvert E_r\rvert=b$. Then $k\le b$ and $k\ge b+j-i$ give $i\ge j$.
3. **Def. 5.1 (bad array)**: the relation signs are missing in the text layer: "b + 2 n 2b + 1", "j i b", "b + j − i k b", "i + k + 2 b + j + 2" and "n 2b+2". The clauses write "X" for the array called $A$; "X" is the paper's generic name for an array from Section 2 on (p. 187; again on p. 197 after Conjecture 5.3), so it means $A$ (`KM1_PROOF.md` R1). $k$ is not quantified explicitly. The reading used is $b+2\le n\le 2b+1$, $j\le i\le b$, $b+j-i\le k\le b$, "$i+k+2\ge b+j+2$ symbols are needed" and $n\ge 2b+2$, as in BRIEF §1.
   - **The result does not depend on this reading.** The paper's own argument that members of $\Gamma_b$ cannot be completed needs $i+k+2>n=b+j+1$, that is $k+i\ge n-1$.
   - In $W$ and $V$ no column $c$, row set $K$ and set $T$ disjoint from $D_c$ reach $\lvert K\rvert+\lvert T\rvert\ge n-1$. For $W$ the maximum is 4 against 5 (archived). For $V$ the archived test returns no witness.
   - So $W\notin\Gamma_3$ and $V\notin\Gamma_4$ under every reading of the missing signs for which the paper's Observation (members of $\Gamma_b$ cannot be completed) holds.
4. **Conjecture 5.3** (p. 197), verbatim from the text layer: "Let A ∈ PLS(2, b; n). Then A cannot be completed if and only if A ∈ Γb." The §5 preamble says the bad arrays are conjectured to "characterize all incompletable arrays of PLS(2, b; n) for b [≥] 2". **The symbol is Γ_b.** An earlier transcription in the working notes wrote $\Phi_b$, which is an error.
5. **Sanity against the paper's examples.** `KM-1_x.js` finds the two arrays of Example 5.2 (orders 5 and 9) and the arrays $Y$, $Z$ of §4 (for which the paper says $\Gamma_2$ consists of their isotopes) all in $\Gamma_b$ and not completable. The example of order 5 is itself a bad array with no isotopism needed.

**Audit verdict: no definitional mismatch.** The scripts' $\Gamma_b$ test matches Def. 5.1 up to isotopy exactly. The relation signs are confirmed at glyph level (see above), and the result also holds under every reading compatible with the paper's own argument.

**Script audit findings** (minor):

- (a) The working notes said "three independent enumerations agree". `scripts/conj53_small.py` has one enumeration and three solvers. The counts are now reproduced by two genuinely different enumerations (row 2 first in `KM-1.py`, columns first in `KM-1_x.js`).
- (b) `conj53_small.py`'s `bad_array` does not enforce $b+2\le n\le 2b+1$, $k\le b$, $j\le i\le b$. This is harmless: at $(3,5)$ and $(3,6)$ the order is in range, and the other bounds are implied (item 2 above).
- (c) The (4,7) case was stated only in rectangle form (`leads_small.log`, 12 of 99). It is now certified for the explicit square $V$. The count "12 of 99" was **not** re-certified.

## Files and runs

| File | Role |
| --- | --- |
| `KM-1.py` | primary certificate (standard library only) |
| `KM-1_x.js` | independent cross-check (Node core only; written separately, different algorithms) |
| `km1_lean_gen.py` | generates `lean/Pipeline/KuhlMcGinn/Main.lean` (do not edit the generated file) |
| `run_cert.sh` | clones the repo at HEAD into a temp dir, runs both scripts there and writes `KM-1.out`, `KM-1_x.out`; with `--lean` also runs `scripts/lean_check.sh KuhlMcGinn` in the working tree and writes `KM-1_lean.out` |
| `KM-1.out`, `KM-1_x.out`, `KM-1_lean.out` | archived outputs (never edited by hand) |

Reproduce (in the original working repository): `run_cert.sh --lean`, run from the repository root (Git Bash). In this standalone copy, use [`REPRODUCE.md`](../REPRODUCE.md), sections 1–3, instead.

- Current archive (`KM-1.out`, `KM-1_x.out`), **run of record**: clean rerun, 2026-11-27T15:53Z. A fresh clone of the working repository was made with `core.autocrlf=false` and checked out at commit `70779de2d39ef315946e1282375d7046800aaa5a` (which contains the fixes from review round 1); `run_cert.sh` (without `--lean`) was run from that clone's root, so the script's own fresh clone is also at `70779de`. Header line 2 of both outputs reads `KM-1.py=committed; KM-1_x.js=committed;`. The printed script hashes, `740f4158…2537` (`KM-1.py`) and `f01cb978…469b` (`KM-1_x.js`), equal the sha256 of the committed blobs (`git ls-tree 70779de`: `863c12b3…`, `4f4a2088…`). Both outputs end in `PASS`, exit code 0; wall times 4 s and 67 s. Against the previous archive, every line is identical except the header lines 1–3, the `date`, `commit` and (cross-check) `command` lines, and timings. The first line names the outer clean clone as the source repository, because `run_cert.sh` clones the checkout it is run from.
- Previous archive (not kept as separate files; recoverable from git history at `70779de`): re-run 2026-11-27T15:45Z after the round-1 fixes, from a fresh clone at commit `606c9e6` made with `core.autocrlf=false`. `KM-1_x.js` was the committed file; `KM-1.py`, with the corrected label on line 264, was copied in from the working tree because the fix was not yet committed (same sha256 `740f4158…2537` as the committed file now). The archive before that (clone at `0d46701`, scripts copied in) differs only in that label and in timings.
- `../.gitattributes` pins LF line ends for `cert/` and `prover/`, so the self-printed script hashes do not depend on the host's `core.autocrlf`. The same rule for `lean/Pipeline/KuhlMcGinn/` is now in place: the rule `lean/Pipeline/KuhlMcGinn/** text eol=lf` was added to the repository-root `.gitattributes` in the commit after `70779de`. Before that, a checkout or `git archive` on a `core.autocrlf=true` host gave `Main.lean` with CRLF line ends and sha256 `57c1bf2d4e0af6388ced646f1e698fee3a493032e540b6ac7e4990f5494acd24` instead of `15adbddb…6e6c`; the committed blob was always the LF file, so neither the blob nor `KM-1_lean.out` changes and no re-run is needed.
- The Lean check ran in the working tree, because a fresh clone has no Mathlib build. `KM-1_lean.out` is from HEAD `81fc68d`; it was not re-run after the round-1 fixes, since `Main.lean` (sha256 `15adbddb…6e6c`) and `km1_lean_gen.py` are unchanged.

Runtimes (this machine, 2026-11-27, clean rerun at `70779de`):

- primary: 4 s (5 s at the re-run after the round-1 fixes; 52 s in the first run, on a loaded machine);
- cross-check: 67 s (32 s at the re-run after the round-1 fixes; 309 s in the first run), mostly the literal $\Gamma$ test re-run on 17,713 squares; the spread is machine load;
- Lean check: 283 s, at working-tree HEAD `81fc68d`. This is `lake build` of the whole `Pipeline` library, almost all of it cached; `Main.lean` alone elaborates in about 7 s.

## Notes for the Formaliser

- Already formalized: $W$ and $V$ are in shape, are partial Latin, and are not completable (kernel search, standard axioms).
- Feasible next: "$W\notin\Gamma_3$".
  - Part 1, by `decide`: for every empty column $c$, every $K\subseteq\{3..6\}$ and every $T\subseteq\bigcap E_K\setminus D_c$, $\lvert K\rvert+\lvert T\rvert\le 4$. This is a finite statement over `Finset (Fin 6)`.
  - Part 2, by a short proof: being a bad array is invariant under the shape-preserving isotopisms, and any isotopism between two members of $PLS(2,b;n)$ preserves the shape.
  - The relation signs of Def. 5.1 must be fixed in the Lean definition. Use the reading above (confirmed at glyph level) and the readings R1–R2 of `KM1_PROOF.md` §1.3.
- The counts (501,888 squares) are possible with `native_decide` only, which adds a non-standard axiom. That would make them `certified`, not `formalized`.
