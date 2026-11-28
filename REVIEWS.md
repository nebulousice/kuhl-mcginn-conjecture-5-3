# Review history

**Status (2026-11-28):** the proof passed three rounds of AI review on 2026-11-27. **Expert verification required.** Verified so far with: Lean 4 + Mathlib (membership in the class and non-completability of both squares); two independent exact computer certificates (Python and Node.js), rerun from a clean copy of the code; three rounds of AI review (Claude Opus, Claude Fable and Claude Sonnet), ending with two acceptances with zero issues and no major issue.

What is machine-checked does not depend on the review:

- the computational statements are certified by two independent exact programs, Python and Node.js, with outputs archived in [`cert/`](cert/);
- that $W$ and $V$ belong to the class and cannot be completed is formalized in Lean 4 with Mathlib ([`LEAN.md`](LEAN.md)).

A formalized step counts as verified, but it does not replace the review vote for the whole proof.

## The review rule

- **Round 1.** Two AI referees on different models review the same version of the full package (proof, scripts, archived outputs, Lean file and the source paper): a line-by-line referee (Claude Opus) and an adversarial referee (Claude Fable), who assumes the proof is wrong and hunts for the gap. Each is blind to the other and to the working notes of the proof's author. If both accept with zero issues, the proof passes.
- **Later rounds.** Otherwise every issue is fixed or rebutted in a new version. Then three referees review it: the two from round 1 and a third on a third model (Claude Sonnet), fresh and blind. The proof passes when at least two of the three accept with zero issues and no referee has an unresolved major issue.
- A major issue from any referee always blocks, whatever the vote.

## Rounds (all 2026-11-27)

| Round | Claude Opus (line by line) | Claude Fable (adversarial) | Claude Sonnet (third referee) | Outcome |
| --- | --- | --- | --- | --- |
| 1 | minor, 5 issues | minor, 4 issues | not used | no major issue; 9 issues (8 distinct: one was raised by both), all fixed |
| 2 | minor, 3 issues | minor, 1 issue | accept, 0 issues | no major issue; all issues fixed |
| 3 | minor, 1 issue | accept, 0 issues | accept, 0 issues | **pass** (two acceptances with zero issues, no major issue) |

Both referees of round 1 stated that the refutation stands. No definition, array, lemma statement, case or proof step changed between rounds.

## What the issues were

- **Round 1.**
  - A wrong range label in the primary certificate's output: the search for $V$ was labelled "24^5 orderings" instead of $6^5=7776$. The search was always correct; the label was fixed in the script and both certificates were rerun.
  - Reproducibility: the runs were made from a commit without the scripts, and line-end conversion could change the self-printed hashes. Line ends were pinned and the certificates were rerun from a fresh clone in which both scripts were committed.
  - Status labels: $\mu(W)=4$, $\mu(V)=5$, Table 2 and the $b=2$ counts are printed by one program only; they are now labelled as single-program checks.
  - Wording: what the fast bad-array test of the independent program does; a remark after the $\mu(W)$ lemma; the paragraph on which parts of the bad-array definition the proof uses; the support in the source for reading the array named $X$ as $A$.
- **Round 2.** All issues concerned status labels, wording, and a missing line-end rule for the Lean file. Table 1 and the forced chains for $W$ relabelled as single-program checks; part 3 described as "finite check certified, reduction proved by hand" rather than "certified directly"; a line-end rule added for the Lean file; two wording remarks.
- **Round 3.** The remaining minor issue: the "in $\Gamma_3$" column of the counts also rests on the hand-proved reduction, as part 3 does. The paper and [`README.md`](README.md) say so.

## Points the author asked referees to attack first

1. The reading choices for the source's definition: the array named $X$, the quantifiers on $i$ and $k$, and isotopes only (no conjugates).
2. Whether the two programs' reductions of "isotopic to a bad array" to a finite search are correct.
3. Whether the Lean statement `not_completable` says what the paper says ([`LEAN.md`](LEAN.md)).
