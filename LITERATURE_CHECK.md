# Literature and priority check

- **Date of the search:** 2026-11-27 (13:20–14:10 UTC), after an earlier search on the same day for the wider problem.
- **Question:** has anyone reported that Kuhl–McGinn Conjecture 5.3 fails, corrected the family of bad arrays, or restricted the conjecture because of a counterexample?
- **Answer found:** no. Every later source restates only the **weak form** (every member of $PLS(2,b;n)$ is completable when $n\ge 2b+2$), which this work does **not** refute. A repeat search on 2026-12-06 found no earlier report either. To our knowledge W and V are the first published counterexamples to Conjecture 5.3, and we claim priority and credit for them.

## Timeline

| Date | Source | What it states | Relation to this work |
| --- | --- | --- | --- |
| 2017 | J. Kuhl, D. McGinn, *On completing partial Latin squares with two filled rows and at least two filled columns*, [Australas. J. Combin. 68(2) (2017) 186–201](https://ajc.maths.uq.edu.au/pdf/68/ajc_v68_p186.pdf) | Defines bad arrays (Definition 5.1) and $\Gamma_b$; proves members of $\Gamma_b$ cannot be completed; proves the case $b=2$ (Theorem 4.1); states Conjecture 5.3 (the full "if and only if" characterization) and notes the weak form as a consequence; for $b\ge3$ proves only a conditional large-order result (Theorem 5.11). No computer search for $b\ge3$. | The source. This work refutes the "only if" half of Conjecture 5.3 at $(b,n)=(3,6)$ and $(4,7)$. Credit for the conjecture, the bad arrays, the "if" half and $b=2$ is theirs. |
| 2017-07-29 to 2017-08-05 | J. Kuhl, talk at the Fourth Mile High Conference on Nonassociative Mathematics, Denver ([slides](https://www.cs.du.edu/~petr/milehigh/2017/kuhl.pdf)) | Slide 65 states only the weak form ("Conjecture 1": if $n\ge 2b+2$ then $A$ can be completed). Slide 50 states the $b=2$ characterization. No characterization for $b\ge3$. | The author's own restatement drops the characterization **without giving a reason**. This is not evidence that the authors knew of a counterexample. |
| 2020-01 | H. Göransson, Bachelor thesis, Linköping University, LiTH-MAT-EX--2019/12--SE ([DiVA PDF](https://liu.diva-portal.org/smash/get/diva2:1384908/FULLTEXT01.pdf)) | States the weak form for $b=3$ (Conjecture 3.1.9, $n\ge8$). Computer search over all of $PLS(2,3;8)$, all completable. Example 3.1.10 shows non-completable squares of orders 5, 6, 7. | Weak form only. Its small examples all lie in $`\Gamma_3`$ (isotopic to bad arrays). Nothing is enumerated at orders 6 and 7. |
| 2020-05-17 | C. J. Casselgren, H. Göransson, *Completing partial Latin squares with two filled rows and three filled columns*, [arXiv:2005.08214](https://arxiv.org/abs/2005.08214) (v1 only) | Restates the weak form for $b=3$ as Conjecture 1.1 ($n\ge8$). Proves it when the $2\times3$ corner holds three distinct symbols; reduces the rest to order 8 plus eight families. Figure 1 shows non-completable squares of orders 5, 6, 7. | Weak form only; no mention of bad arrays or of the "only if" half. Their Figure 1 squares all lie in $`\Gamma_3`$ (isotopic to bad arrays; checked against Definition 5.1). |
| 2023 | Journal version, J. Comb. 14(1) (2023) 139–153, [doi:10.4310/joc.2023.v14.n1.a6](https://doi.org/10.4310/joc.2023.v14.n1.a6) | Not read: the publisher page serves a Cloudflare challenge, which we did not bypass. Its abstract (via OpenAlex) is identical to the arXiv abstract. | Unknown beyond the abstract. |
| 2026-08-11 | MathDB problem [346524](https://mathdb.com/p/346524) | The weak form for $b=3$, traced to Casselgren–Göransson. 0 solutions, 0 comments, progress field empty (checked 2026-11-27). | Weak form only. |

## Sources searched (2026-11-27)

| Source | What was searched | Finding |
| --- | --- | --- |
| The source paper, all versions | Journal PDF re-read (Section 5, Example 5.2, Conjecture 5.3, Theorem 5.11, references); AJC volume 68 contents; AJC volumes 69–96 scanned for corrigenda | One version only; no erratum or corrigendum for this paper |
| Kuhl's 2017 talk | 83-slide PDF, slides 49–66 | Weak form only (slide 65) |
| Casselgren–Göransson, arXiv and journal | arXiv v1 full text; journal version not reachable | Weak form only; examples lie in $`\Gamma_3`$ |
| Göransson's thesis | Full text | Weak form only; examples lie in $`\Gamma_3`$ |
| Citers | OpenAlex (2 citers of the source: the thesis and Casselgren–Göransson); Semantic Scholar (1 citer: Casselgren–Göransson); Crossref and OpenCitations for Casselgren–Göransson (0) | No other follow-up |
| Later papers of Kuhl and of McGinn (2017–2026) | OpenAlex author records; open-access PDFs grepped | None returns to $PLS(2,b;n)$ |
| arXiv | Searches for "Kuhl McGinn", "bad array", "filled rows", "partial latin" (50 newest, through 2026-11-19); math.CO listing of 2026-11-26 | No follow-up and no report on Conjecture 5.3 |
| Web and GitHub code search | Exact-phrase and counterexample queries; GitHub code and issue search | No report of falsity anywhere |
| MathOverflow, Math.SE, Open Problem Garden, Wikipedia, formal-conjectures (Google DeepMind) | Site searches | Nothing on this conjecture |
| Public repositories and catalogs of AI research groups | Issues, comments and branches of [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures); issues of [PerAlexandersson/RealRooted](https://github.com/PerAlexandersson/RealRooted); [the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing); other GitHub repositories of AI groups; Zenodo; MathDB | Nothing on $PLS(2,b;n)$ or Conjecture 5.3 |

## Adjacent activity (not a collision)

A Linköping Bachelor project supervised by Casselgren ([NSC project 7830](https://nim.nsc.liu.se/projects/7830/), [NSC project 8137](https://nim.nsc.liu.se/projects/8137/); compute allocations to 2027-01-01) studies partial Latin squares with two filled rows, **one** filled column and one distinguished symbol. Its pages mention neither Kuhl, McGinn, bad arrays nor $PLS(2,b;n)$ for $b\ge3$.

## Not completed in the search

- the full text of the 2023 journal version of Casselgren–Göransson (Cloudflare challenge);
- Google Scholar "cited by" (bot detection; not attempted);
- UnsolvedMath (security checkpoint; not bypassed);
- a DiVA full-text search for a later Linköping thesis (JavaScript-rendered);
- page-by-page checks of the Hexagon and eulersolve catalogs (numeric page ids, so titles could not be searched);
- full-text search inside the formalpedia repository (too large to clone).

## Points of comparison with the source

- **The name of the set.** The source names the set of isotopes of bad arrays $\Gamma_b$. An earlier transcription in our own working notes wrote $\Phi_b$; a glyph-level reading of the PDF confirms $\Gamma_b$, and no font in the PDF contains a Phi glyph ([`prover/km_pdf_glyphs.out`](prover/km_pdf_glyphs.out)). This write-up uses $\Gamma_b$.
- **Isotopes, not conjugates.** The source's $\Gamma_b$ is closed under isotopisms only. "Not isotopic to a bad array" is therefore exactly the source's notion; Remark 13 of [`PROOF.md`](PROOF.md) shows that conjugates would not change the result.
- **An unrelated discrepancy.** The cycle-length bound in Theorem 5.11 of the source reads $(n+5)/2$, while slide 65 of the 2017 talk has $(n+3)/2$. This has no bearing on this work.

## Conclusion

- Kuhl and McGinn posed Conjecture 5.3 in 2017. Every later source we found, including Kuhl's own 2017 talk, restates only the weak form.
- No source exhibits a non-completable member of $PLS(2,b;n)$ outside $\Gamma_b$ for any $b$. The only printed non-completable examples for $b\ge3$ (Example 5.2 of the source; Figure 1 of Casselgren–Göransson, which is Example 3.1.10 of the thesis) are bad arrays.
- **The weak form remains open** as far as this work is concerned, and this work must not be described as refuting it.
- The counterexamples have orders 6 and 7 and are easy to find by computer. Someone may have noticed them without publishing; our priority claim is for the first published counterexamples and their proof.
