# Reproducing the checks

Everything here is exact: integers and finite sets only. Commands are given for Git Bash on Windows, and work unchanged in a Linux or macOS shell. All paths are relative to the root of this repository.

## Versions used for the archived runs (2026-11-27)

| Tool | Version | Used for |
| --- | --- | --- |
| Python | 3.12.10, standard library only | primary certificate, replay scripts, Lean generator |
| Node.js | v24.20.0, core modules only | independent certificate |
| Lean 4 (via `elan`) | `leanprover/lean4:v4.37.0-rc1` (from [`lean/lean-toolchain`](lean/lean-toolchain)) | formal check |
| Mathlib | revision `8ec7bd8e5f837ab7e335374928e18341c4e9f385` (pinned in [`lean/lake-manifest.json`](lean/lake-manifest.json)) | formal check |
| OS | Windows 11 (MSYS2 / Git Bash shell) | all runs |

No other package is needed for the certificates.

## 1. Primary certificate (Python)

```bash
cd cert
python KM-1.py > ../KM-1.rerun.txt
```

- **Archived output:** [`cert/KM-1.out`](cert/KM-1.out), the run of record of 2026-11-27 15:53 UTC, made from a fresh clone in which the script was committed. **Archived runtime:** 4 s.
- **Expected:** 19 lines starting with `ok`, then `failed checks: 0` and `PASS`. The key lines are:

```
  ok    W has the shape of PLS(2,3;6)
  ok    W is a partial Latin square over [6]
  ok    all 1296 candidate fillings (every ordering of each row's 3 missing symbols) checked: 0 are Latin
  ok    row-wise DFS count of completions of W = 0
  ok    max over nonempty row sets K of |K| + |common symbols of K| = 4 (< n-1 = 5)
  ok    W is not in Gamma_3 (no column c, rows K, symbols T as in Def. 5.1)
  ok    V has the shape of PLS(2,4;7)
  ok    V is a partial Latin square over [7]
  ok    row-wise DFS count of completions of V = 0 (all 6^5 = 7776 orderings covered)
  ok    V is not in Gamma_4
  ok    n=5 counts equal (1680, 432, 432, 0)
  ok    n=6 counts equal (501888, 12672, 10368, 2304)
failed checks: 0
PASS
```

- An earlier archived run printed the wrong range label "24^5 orderings" on the line for $V$. The label was corrected in the script (the search itself was always over the $6^5=7776$ orderings) and the certificates were rerun; the file here is that rerun.
- **Compare with the archive** (only the header lines with date, commit, command and versions should differ). From the repository root:

```bash
diff <(sed -n '/^A\. /,$p' KM-1.rerun.txt) <(sed -n '/^A\. /,/^PASS$/p' cert/KM-1.out) && echo SAME
```

- The script prints its own sha256 in its header. It must be `740f415875f0284f5594a3d637b217b10a2422ee180261e079b9893760f82537`.
- *Writer's check (not archived):* on 2026-11-28 this command was run from a copy of the `cert/` folder of this repository. The output matched the archived file line for line apart from the header, in 22 s.

## 2. Independent certificate (Node.js)

```bash
cd cert
node KM-1_x.js > ../KM-1_x.rerun.txt
```

- **Archived output:** [`cert/KM-1_x.out`](cert/KM-1_x.out). **Archived runtime:** 67 s (mostly a repeated direct test of the bad-array definition on 17,713 squares).
- **Expected:** 25 lines starting with `ok`, then `failed checks: 0` and `PASS`. The key lines are:

```
  ok    Example 5.2 (b=3,n=5): in Gamma_3 (literal Def. 5.1 up to isotopy)
  ok    Example 5.2 (b=4,n=9): in Gamma_4 (literal Def. 5.1 up to isotopy)
  ok    W is in PLS(2,3;6)
  ok    number of completions of W (column matchings, exhaustive) = 0
  ok    W is not in Gamma_3 (all 24 row orders x 3 last columns x all (i,k,T))
  ok    V is in PLS(2,4;7)
  ok    number of completions of V = 0
  ok    V is not in Gamma_4 (all 120 row orders x 3 last columns x all (i,k,T))
  ok    n=5 counts equal [1680,432,432,0]
  ok    n=6 counts equal [501888,12672,10368,2304]
failed checks: 0
PASS
```

- **Compare with the archive:** as in section 1, starting from the line `0. sanity: the paper's own examples`. Besides the header, the two count lines for $n=5$ and $n=6$ end with a timing in seconds, which differs from run to run.
- The script prints its own sha256. It must be `f01cb9788d1cdf3d4d776f0d9b5d5388018c90049bd888a931e55707efe3469b`.
- *Writer's check (not archived):* on 2026-11-28 a run from a copy of the `cert/` folder matched the archived file apart from the header and timings, in 130 s.

## 3. Lean

Install [`elan`](https://github.com/leanprover/elan); it reads [`lean/lean-toolchain`](lean/lean-toolchain) and fetches Lean v4.37.0-rc1 by itself. Then:

```bash
cd lean
lake exe cache get                              # download prebuilt Mathlib at the pinned revision (network)
lake build                                      # builds Pipeline.lean -> Pipeline/KuhlMcGinn/Main.lean
lake env lean Pipeline/KuhlMcGinn/Main.lean     # prints the 7 axiom lines
```

Or, from the repository root, run the full check (build, `sorry` scan, axiom check):

```bash
bash scripts/lean_check.sh KuhlMcGinn
```

- **Expected:** `Build completed successfully`, no `sorry`, the seven axiom lines of [`lean/Pipeline/KuhlMcGinn/axioms.log`](lean/Pipeline/KuhlMcGinn/axioms.log) (only `propext`, `Classical.choice`, `Quot.sound`), and the final line

```
PASS lean_check KuhlMcGinn (Lean (version 4.37.0-rc1, ...))
```

- `scripts/lean_check.sh` overwrites `lean/Pipeline/KuhlMcGinn/build.log` and `axioms.log` with the new run. Use `git diff` to compare with the archived copies, or `git checkout` to restore them.
- **Archived run:** [`cert/KM-1_lean.out`](cert/KM-1_lean.out), 283 s. That run was made in the author's original working repository, where `lake build` builds a shared library with other modules, almost all of it cached. `Main.lean` alone elaborates in about 7 s on the same machine.
- **Why this folder builds on its own.** In the original repository, `Pipeline.lean` imports the Lean files of several results. Here [`lean/Pipeline.lean`](lean/Pipeline.lean) is a new root module that imports only `Pipeline.KuhlMcGinn.Main`, and `Main.lean` imports only `Mathlib.Data.Fintype.Basic`. [`lean/lakefile.toml`](lean/lakefile.toml), [`lean/lake-manifest.json`](lean/lake-manifest.json) and [`lean/lean-toolchain`](lean/lean-toolchain) are unchanged copies of the original project's files, so the toolchain and the Mathlib revision are the same as in the archived run. `Main.lean` is byte-identical to the checked file (sha256 `15adbddbf4775d77c6d76a8053fd12f3f6ed6ce32f73895e694d0e4c8e826e6c`).
- **Not yet done:** this standalone layout has not itself been built (that needs the Mathlib download). The archived PASS is for the same `Main.lean`, toolchain and Mathlib revision inside the original project.
- **Regenerating the Lean file:** `python cert/km1_lean_gen.py <path>` writes the file; its sha256 must equal the one above. *Writer's check (not archived):* on 2026-11-27 the regenerated file had exactly this sha256.

## 4. Replay scripts (single implementation, not certificates)

```bash
cd prover
python km1_hand.py > ../km1_hand.rerun.txt
```

- **Archived output:** [`prover/km1_hand.out`](prover/km1_hand.out): 11 sections, 72 lines starting with `ok`, `failed checks: 0`, `PASS`. The archived output does not record a wall time; the author of the proof reported about 3 minutes.
- It re-derives Tables 1 and 2 and both case analyses, $\mu(W)=4$ and $\mu(V)=5$, Lemma 1 for $3\le n\le6$, the direct test of the bad-array definition on all 518,400 row and column permutations of $W$, the case $b=2$ at orders 4–6, Remarks 12 and 13, and a third enumeration for Proposition 14 (numbering of [`PROOF.md`](PROOF.md)).

```bash
python -I prover/km_pdf_glyphs.py <local copy of the journal PDF>
```

- The PDF is not stored here. Download it yourself from [the journal](https://ajc.maths.uq.edu.au/pdf/68/ajc_v68_p186.pdf); the script checks that its sha256 is `bd3b9722a9089612aa0910418a24c683e398c811dc53004a9fecb8846275d257`. Use `-I`, because the PDF is downloaded data.
- **Archived output:** [`prover/km_pdf_glyphs.out`](prover/km_pdf_glyphs.out): 19 lines starting with `ok`, `failed checks: 0`, `PASS`.
- The option `--lines` prints a glyph-level transcript of the relevant lines of the paper. It is meant for reading on your own machine and is not archived.

## 5. Discovery script (how $W$ was found; numerical, not a certificate)

```bash
cd scripts
python conj53_small.py
```

- **Archived output:** [`scripts/out/conj53_small.log`](scripts/out/conj53_small.log). It enumerates all members of $PLS(2,3;n)$ with first row $1,\dots,n$ for $n=5,6$ and prints the same four counts as Proposition 14 of [`PROOF.md`](PROOF.md) (n = 6 took 7 s in the archived run). It imports [`scripts/pls.py`](scripts/pls.py).
- This was the exploration tool. It is a single implementation, and its bad-array test does not enforce all bounds of the definition (harmless at these orders). The certified numbers are those of sections 1 and 2.

## 6. The original runner

[`cert/run_cert.sh`](cert/run_cert.sh) is the script that made the archived runs. It clones the author's original working repository, runs both certificates in the clone, and writes the three `.out` files. It assumes the folder layout of that repository (the certificate files in a project subfolder, and `scripts/lean_check.sh` at the root), so it does **not** work in this standalone layout. It is kept for the record; use sections 1–3 instead.

## 7. File checksums (sha256)

| File | sha256 |
| --- | --- |
| `cert/KM-1.py` | `740f415875f0284f5594a3d637b217b10a2422ee180261e079b9893760f82537` |
| `cert/KM-1.out` | `ef973927e11fc68b48932e611bfacfd0c4c216875cb1acdf456d8b4af08654bb` |
| `cert/KM-1_x.js` | `f01cb9788d1cdf3d4d776f0d9b5d5388018c90049bd888a931e55707efe3469b` |
| `cert/KM-1_x.out` | `c887536b28dc420c630c42b3c36e7473061e6be54b6475f01db2b1f8c91486a2` |
| `cert/KM-1_lean.out` | `f91cdf01a255ac321ded60d48608ad8272d5eb8b4fe657d5f5f20507400ba093` |
| `cert/km1_lean_gen.py` | `d64f7f7fcc4eed70ed8913f6be748c2841514a49a7bc4e2345bb9a404a4bbfae` |
| `lean/Pipeline/KuhlMcGinn/Main.lean` | `15adbddbf4775d77c6d76a8053fd12f3f6ed6ce32f73895e694d0e4c8e826e6c` |
| `prover/km1_hand.py` | `6ff459f9a32880e136eb03202522917d5471446463bd5be0fe57e4ee92a5987c` |
| `prover/km1_hand.out` | `b991c57068c3f36467a0c669458bc70eff1928b5bdf2b7eb9fa7108d30ca2f1f` |
| `prover/km_pdf_glyphs.py` | `9fa8d8cb2b1609b17cf81edb7adff6a6ce1a4f2e0a697d3733545bfd4381c437` |
| `prover/km_pdf_glyphs.out` | `13c1dae430903cd82f008f6c66fec4f6071e0e9b43b5de7e421505eabdd40159` |

All files in `cert/`, `prover/`, `scripts/` and `lean/Pipeline/KuhlMcGinn/` are unedited copies of the originals, except that the three `.out` files in `cert/` have the local user and machine names replaced in their header lines ([`REDACTIONS.md`](REDACTIONS.md)); the hashes above are those of the files in this repository.
