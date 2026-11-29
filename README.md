# Kuhl–McGinn Conjecture 5.3 fails: two non-completable partial Latin squares that are not isotopic to bad arrays

> **In one line:** Kuhl and McGinn conjectured in 2017 that a partial Latin square with two full rows and $b$ full columns cannot be completed exactly when it is isotopic to one of their "bad arrays". Two explicit squares, of orders 6 and 7, cannot be completed and are not isotopic to any bad array, so the "only if" half of that conjecture fails as stated. **The weaker statement that such squares are always completable once $`n\ge 2b+2`$ is not refuted.**
>
> **Paper (Zenodo):** [doi:10.5281/zenodo.24614953](https://doi.org/10.5281/zenodo.24614953), author Sukhraj Sachdeva. The PDF is also in this repository, with the wording of its abstract and introduction revised on 2026-11-29 ([`paper.pdf`](paper.pdf); source [`paper.tex`](paper.tex)).
>
> **Expert verification required.** Verified so far with: Lean 4 + Mathlib (membership in the class and non-completability of both squares); two independent exact computer certificates (Python and Node.js), rerun from a clean copy of the code; three rounds of AI review (Claude Opus, Claude Fable and Claude Sonnet), ending with two acceptances with zero issues and no major issue.
>
> Disclosure: Human researcher assisted by AI systems during search, proof drafting, and verification. Internally audited and computationally verified, externally unrefereed.

## Summary

A *partial Latin square* of order $n$ is an $`n\times n`$ array in which every cell is empty or holds one symbol from $`\lbrace 1,\dots,n\rbrace`$, with no symbol twice in a row or a column. It is *completable* if its empty cells can be filled to give a Latin square (every row and column contains each symbol once). Write $`\mathrm{PLS}(2,b;n)`$ for the partial Latin squares of order $n$ whose first two rows and first $b$ columns are full and whose other cells are empty. Two arrays are *isotopic* if one comes from the other by permuting rows, permuting columns and renaming symbols; isotopic arrays are completable or not together. Kuhl and McGinn defined a family of non-completable squares in $`\mathrm{PLS}(2,b;n)`$, the *bad arrays*: a set $T$ of symbols lies in each of the last $k$ rows, the last column avoids $T$, and $`\lvert T\rvert`$ and $k$ are so large that the last column cannot be filled. They write $`\Gamma_b`$ for the set of squares isotopic to a bad array; it is empty unless $`b+2\le n\le 2b+1`$. The paper ([`paper.pdf`](paper.pdf), Definition 2.4) and [`PROOF.md`](PROOF.md) (Sections 1–2) give the exact definitions.

**The conjecture.** J. Kuhl and D. McGinn, *On completing partial Latin squares with two filled rows and at least two filled columns*, [Australas. J. Combin. 68(2) (2017) 186–201](https://ajc.maths.uq.edu.au/pdf/68/ajc_v68_p186.pdf), Conjecture 5.3 (p. 197). For $A$ in $`\mathrm{PLS}(2,b;n)`$: "Then A cannot be completed if and only if A ∈ Γ_b."

**Theorem.** Let

```
W  (b = 3, n = 6)        V  (b = 4, n = 7)

1 2 3 4 5 6              1 2 3 4 5 6 7
6 5 4 2 3 1              5 3 6 7 2 4 1
4 1 5 . . .              6 4 5 1 . . .
2 3 1 . . .              4 1 2 3 . . .
5 6 2 . . .              7 5 1 2 . . .
3 4 6 . . .              3 6 7 5 . . .
                         2 7 4 6 . . .
```

(a dot is an empty cell). Then:

1. $`W\in\mathrm{PLS}(2,3;6)`$ and $`V\in\mathrm{PLS}(2,4;7)`$;
2. neither $W$ nor $V$ can be completed;
3. $`W\notin\Gamma_3`$ and $`V\notin\Gamma_4`$: no isotopism maps a bad array to $W$ or to $V$.

So the "only if" half of Conjecture 5.3 (a non-completable square of this shape is isotopic to a bad array) is false at $(b,n)=(3,6)$ and $(4,7)$.

**What is not claimed.** Bad arrays exist only for $`b+2\le n\le 2b+1`$, so the conjecture implies the *weak form*:

```math
\text{every member of } \mathrm{PLS}(2,b;n) \text{ is completable when } n\ge 2b+2 .
```

- **The weak form is not refuted.** It is what Kuhl's own 2017 talk, Casselgren–Göransson ([arXiv:2005.08214](https://arxiv.org/abs/2005.08214), Conjecture 1.1 for $b=3$, $`n\ge8`$; journal version J. Comb. 14(1) (2023) 139–153, [doi:10.4310/joc.2023.v14.n1.a6](https://doi.org/10.4310/joc.2023.v14.n1.a6)) and Göransson's thesis state. $W$ and $V$ have orders 6 and 7, below its range ($`n\ge8`$ for $b=3$, $`n\ge10`$ for $b=4$).
- The "if" half of Conjecture 5.3 is true (the source's own observation), and so is the case $b=2$.

**Credits.**
- The conjecture, the bad arrays and the proof that bad arrays cannot be completed are due to **J. Kuhl and D. McGinn** (2017).
- For $b=2$, **M. Buchanan**'s PhD thesis (2007) and **P. Adams, D. Bryant and M. Buchanan** ([Electron. J. Combin. 15 (2008) #R56](https://doi.org/10.37236/780)) established that every such square of order at least 6 is completable; Kuhl and McGinn later gave the full classification (their Theorem 4.1), including the non-completable cases of orders 4 and 5, with a shorter proof that uses no computer search.
- For $b=3$, **C. J. Casselgren and H. Göransson** prove the weak form when the $`2\times3`$ corner holds three distinct symbols, check all of $`\mathrm{PLS}(2,3;8)`$ by computer, and reduce the remaining cases to eight families.
- A literature search on 2026-11-27 found no source that reports a counterexample to Conjecture 5.3 or corrects the bad-array family ([`LITERATURE_CHECK.md`](LITERATURE_CHECK.md)).
- The two squares, the proof and the certificates in this repository: the author, with AI assistance (see the disclosure above).

**Method.**
1. In a completion, each of the rows $`3,\dots,n`$ must put its missing symbols into the empty columns while avoiding the two symbols already in each empty column. For $W$ and $V$ this leaves two or three possible fillings per row.
2. A two-case analysis then shows that every choice of fillings repeats a symbol in some column. So neither square can be completed.
3. An isotopism between two squares of this shape maps the set of the two full rows onto itself and the set of the $b$ full columns onto itself (it may permute within each set; it need not fix them). So it permutes rows $`3,\dots,n`$ and the empty columns, and maps their symbol sets to each other by one renaming of symbols. Membership in $`\Gamma_b`$ is then decided exactly by the row symbol sets together with the symbol pair of one empty column (paper, Lemma 3.3).
4. Dropping the column condition gives an obstruction that uses the row sets alone: a square isotopic to a bad array has some rows whose number, plus the number of symbols they all share, is at least $n-1$ (paper, Corollary 3.4). For $W$ this quantity is at most 4 (any two of its row sets share exactly one symbol), and for $V$ at most 5. Both are below $n-1$.

**Side facts.**
- Among the members of $`\mathrm{PLS}(2,3;n)`$ with first row $`1,2,\dots,n`$, the counts are (squares / not completable / isotopic to a bad array / not completable and not isotopic to a bad array): $n=5$: 1,680 / 432 / 432 / 0; $n=6$: 501,888 / 12,672 / 10,368 / 2,304. So $W$ is one of many exceptions at order 6. *Certified by two programs; the column "isotopic to a bad array" also rests on the hand-proved reduction of step 3.*
- Consequently, the conjecture holds at $(b,n)=(3,5)$.
- Every empty column of $W$ and of $V$ can be filled on its own; the obstruction comes from several columns together, unlike in a bad array. *Single-program check.*
- Admitting conjugates (permuting the roles of rows, columns and symbols) would not rescue the conjecture for $W$ or $V$. *Single-program check.*

## Verification

- **By hand:** every step is proved in writing ([`paper.pdf`](paper.pdf), [`PROOF.md`](PROOF.md)).
- **By computer:** every computational statement used in the proof is checked by two independently written exact programs, in Python and in Node.js, with archived outputs ([`cert/`](cert/)). The run of record was made on 2026-11-27 from a fresh clone; both end in `PASS`. Membership in the bad-array family quantifies over all isotopisms; each program reduces it to a finite search with a lemma proved by hand, never with the statement it checks.
- **In Lean:** that $W$ and $V$ belong to the class and cannot be completed is formalized in Lean 4 with Mathlib, by an exhaustive kernel check (`decide +kernel`), with no `sorry` and only the standard axioms ([`LEAN.md`](LEAN.md)). That they are not isotopic to bad arrays is **not** formalized.
- **AI review:** three rounds on the full package ([`REVIEWS.md`](REVIEWS.md)). Round 1: Claude Opus minor (5 issues), Claude Fable minor (4). Round 2: Claude Sonnet accept (0), Opus minor (3), Fable minor (1). Round 3: Sonnet accept (0), Fable accept (0), Opus minor (1, a status label). No major issue; every issue was addressed, and no mathematical step changed.

**Status** (2026-11-27):

| Part | Status |
| --- | --- |
| $`W\in\mathrm{PLS}(2,3;6)`$, $`V\in\mathrm{PLS}(2,4;7)`$ | proved; certified; formalized |
| $W$ and $V$ cannot be completed | proved; certified (Python primary and independent Node.js cross-check agree); formalized (Lean check PASS, `decide +kernel`, standard axioms) |
| $`W\notin\Gamma_3`$, $`V\notin\Gamma_4`$ | proved; the finite check certified (both programs agree), the reduction to it proved by hand; not formalized |
| $`\mu(W)=4`$, $`\mu(V)=5`$, the tables of admissible fillings | proved by hand; single-program check |
| Counts at $n=5$: 1,680 / 432 / 432 / 0; $n=6$: 501,888 / 12,672 / 10,368 / 2,304 | certified (the column "isotopic to a bad array" also rests on the hand-proved reduction) |
| The whole theorem | proved (passed three rounds of AI review); all computational content certified; parts 1–2 formalized |

Here $`\mu(A)`$ is the largest value, over nonempty sets $K$ of rows among $`3,\dots,n`$, of the number of rows in $K$ plus the number of symbols common to all of them (paper, Corollary 3.4).

To rerun the checks, see [`REPRODUCE.md`](REPRODUCE.md).

## How it was made

The work was done on 2026-11-27 with AI agents (Claude models by Anthropic), run by one person on one Windows 11 machine. It began as an attempt on the weak form for $b=3$. An exhaustive enumeration of all 501,888 members of $`\mathrm{PLS}(2,3;6)`$ with first row $`1,\dots,6`$ turned up 2,304 non-completable squares outside $`\Gamma_3`$ as a side result ([`scripts/conj53_small.py`](scripts/conj53_small.py), [`scripts/out/conj53_small.log`](scripts/out/conj53_small.log); single program). $W$ was chosen from these, and $V$ was found by a random search at $(b,n)=(4,7)$. Then came, in order: two independent certificates, the Lean formalization, a second priority search aimed at the refutation, the written proof with a status label on every step, a glyph-level reading of the relation signs of the source PDF, and three rounds of AI review.

## Files

| Path | Contents |
| --- | --- |
| [`paper.pdf`](paper.pdf), [`paper.tex`](paper.tex) | The paper (amsart; compiles with pdfLaTeX or Tectonic) |
| [`PROOF.md`](PROOF.md) | The complete proof, every step with its status label |
| [`cert/KM-1.py`](cert/KM-1.py), [`cert/KM-1.out`](cert/KM-1.out) | Primary certificate (Python) and its archived output |
| [`cert/KM-1_x.js`](cert/KM-1_x.js), [`cert/KM-1_x.out`](cert/KM-1_x.out) | Independent certificate (Node.js) and its archived output |
| [`cert/KM-1_lean.out`](cert/KM-1_lean.out) | Archived Lean check |
| [`cert/CERT.md`](cert/CERT.md) | The certification notes and definitions audit (a working document; it uses some labels of the working notes) |
| [`cert/km1_lean_gen.py`](cert/km1_lean_gen.py), [`cert/run_cert.sh`](cert/run_cert.sh) | Generator of the Lean file; the original runner (works only in the original repository layout) |
| [`lean/`](lean/) | Standalone Lean project: `Pipeline.lean` imports only `Pipeline/KuhlMcGinn/Main.lean` |
| [`prover/`](prover/) | Replay script for the hand proof and the glyph-level reader of the source PDF, with archived outputs |
| [`scripts/`](scripts/) | The exploration script that found $W$, its helper library and log, and the Lean check script |
| [`LITERATURE_CHECK.md`](LITERATURE_CHECK.md), [`REVIEWS.md`](REVIEWS.md), [`LEAN.md`](LEAN.md), [`REPRODUCE.md`](REPRODUCE.md), [`REDACTIONS.md`](REDACTIONS.md) | Priority search, review history, Lean scope, reproduction guide, redactions in archived outputs |
