# Two non-completable partial Latin squares that are not isotopic to bad arrays

*Full proof, 2026-11-27. This file is self-contained: it defines every term it uses, proves every step it needs, and says for each step how it is supported. It reorganizes the reviewed proof package of 2026-11-27 for outside readers; no argument was changed. Updated 2026-11-28 with the review outcome.*

**Status of this work.** The hand proofs below passed three rounds of AI review on 2026-11-27 ([`REVIEWS.md`](REVIEWS.md)). **Expert verification required.** Verified so far with: Lean 4 + Mathlib (membership in the class and non-completability of both squares); two independent exact computer certificates (Python and Node.js), rerun from a clean copy of the code; three rounds of AI review (Claude Opus, Claude Fable and Claude Sonnet), ending with two acceptances with zero issues and no major issue.

Disclosure: Human researcher assisted by AI systems during search, proof drafting, and verification. Internally audited and computationally verified, externally unrefereed.

## 0. How to read the status labels

Each step carries one or more of these labels.

| Label | Meaning |
| --- | --- |
| **cited** | A statement of the source paper, restated here. It is not a claim of ours. (This label is not one of our status words.) |
| **proved** | A complete argument written here that passed three rounds of AI review. |
| **certified** | An exact computation (integers and finite sets only), carried out by two independently written programs (Python and Node.js) that agree, with both outputs archived in [`cert/`](cert/). |
| **numerical** | An exact finite check made by one program only, for example the author's own replay scripts in [`prover/`](prover/). |
| **formalized** | Checked by Lean 4 with Mathlib: the build passes, there is no `sorry`, and only the standard axioms are used. See [`LEAN.md`](LEAN.md). |

No floating-point number occurs anywhere in this work.

## 1. Definitions

Throughout, $n$ is a positive integer and $[n]$ is the set of integers from 1 to $n$. Rows and columns are numbered from the top and from the left, starting at 1. All definitions in this section follow the source, J. Kuhl and D. McGinn, *On completing partial Latin squares with two filled rows and at least two filled columns*, [Australas. J. Combin. 68(2) (2017) 186–201](https://ajc.maths.uq.edu.au/pdf/68/ajc_v68_p186.pdf). Page numbers refer to that paper. They are restated in our own words (**cited**).

- **Partial Latin square (p. 186).** A partial Latin square of order $n$ is an $n\times n$ array in which every cell is either empty or holds one symbol from $[n]$, and no symbol occurs twice in any row or in any column. We identify it with its set of triples (row, column, symbol).
- **Latin square (p. 186).** A partial Latin square with no empty cell. Then every row and every column contains each symbol of $[n]$ exactly once.
- **The class $PLS(a,b;n)$ (p. 186).** The set of partial Latin squares of order $n$ in which every cell of the first $a$ rows and every cell of the first $b$ columns is filled, and every other cell is empty. This write-up uses only $a=2$: the first two rows and the first $b$ columns are full, and the remaining $(n-2)\times(n-b)$ block is empty.
- **Completable (p. 187).** A partial Latin square $P$ is completable if some Latin square $L$ of the same order agrees with $P$ on every filled cell of $P$. Such an $L$ is a completion of $P$.
- **Isotopism (p. 187).** Let $\alpha,\beta,\gamma$ be permutations of $[n]$ and $\theta=(\alpha,\beta,\gamma)$. Then $\theta(P)$ is the array obtained from $P$ by moving row $r$ to row $\alpha(r)$, column $c$ to column $\beta(c)$, and replacing each symbol $s$ by $\gamma(s)$. In terms of triples, $(r,c,s)$ becomes $(\alpha(r),\beta(c),\gamma(s))$. The map $\theta$ is an isotopism, and $P$ and $\theta(P)$ are called isotopic. An isotopism maps partial Latin squares to partial Latin squares and Latin squares to Latin squares, so $P$ is completable exactly when $\theta(P)$ is. (If the source means the inverse permutations, the set of arrays isotopic to $P$ is the same, and nothing below changes.)
- **Conjugate (p. 187).** A conjugate of $P$ is obtained by applying one fixed permutation of the three coordinates (row, column, symbol) to every triple of $P$. The source defines conjugates separately from isotopisms.

Two pieces of notation of our own. For $A\in PLS(2,b;n)$:

- for a row $r\ge3$, let $E_r(A)$ be the set of symbols in row $r$. Row $r$ is filled exactly in columns $1,\dots,b$, so $E_r(A)$ has $b$ elements. We call it the **row set** of row $r$;
- for a column $c\ge b+1$, let $D_c(A)$ be the set of symbols in column $c$. Column $c$ is filled exactly in rows 1 and 2, so $D_c(A)$ has 2 elements. We call it the **column pair** of column $c$.

## 2. The source's family of bad arrays, and its conjecture

### 2.1 Bad arrays (Definition 5.1, pp. 196–197; cited)

Let $A\in PLS(2,b;n)$ with $b+2\le n\le 2b+1$, and put $j=n-b-1$, so that $n=b+1+j$ and $1\le j\le b$. The source calls $A$ a **bad array** when, for integers $i$ and $k$ with

```math
j\le i\le b,\qquad b+j-i\le k\le b,
```

both of the following hold:

- (i) there is a set $T\subset[n]$ of $i$ symbols such that each of the last $k$ rows of the array contains every symbol of $T$;
- (ii) the last column of the array (column $n$) contains two symbols, both outside $T$.

The source writes $\Gamma_b$ for the set of all arrays in $PLS(2,b;n)$ that are isotopic to a bad array (p. 197). We call the members of $\Gamma_b$ the **isotopes of bad arrays**.

The source observes (p. 197) that members of $\Gamma_b$ cannot be completed: in a completion, the last $k$ cells of the last column need $k$ different symbols outside $T$ and outside the column pair, and there are too few such symbols. Section 9 below gives this argument in full.

Bad arrays exist only when $b+2\le n\le 2b+1$. For $b=2$, the source proves (Theorem 4.1, p. 193) that a member of $PLS(2,2;m)$ is completable if and only if it is not isotopic to one of two explicit arrays, of orders 4 and 5.

### 2.2 The conjecture (Conjecture 5.3, p. 197; cited)

The hypothesis of Conjecture 5.3 takes any $A\in PLS(2,b;n)$, with no condition on $b$ or $n$. Its assertion reads, verbatim:

> "Then A cannot be completed if and only if A ∈ Γ_b."

It is the conjunction of two implications for $A\in PLS(2,b;n)$:

- **the "if" half:** if $A\in\Gamma_b$, then $A$ cannot be completed. This is the source's observation of Section 2.1;
- **the "only if" half:** if $A$ cannot be completed, then $A\in\Gamma_b$. In words, the isotopes of bad arrays are the *only* non-completable squares of this shape.

Because bad arrays exist only for $n\le 2b+1$, the conjecture implies the following **weak form**, which the source notes right after the conjecture:

```math
\text{every member of } PLS(2,b;n) \text{ is completable when } n\ge 2b+2 .
```

**This work refutes the "only if" half at two small orders. It does not refute the weak form** (Section 12).

### 2.3 How the source was read

- **The copy used.** The journal PDF with sha256 `bd3b9722a9089612aa0910418a24c683e398c811dc53004a9fecb8846275d257`. It is not stored in this repository. Only one version of the paper exists (no arXiv version, no erratum; see [`LITERATURE_CHECK.md`](LITERATURE_CHECK.md)).
- **The relation signs.** The text layer of the PDF drops every sign $\le$ and $\ge$. The script [`prover/km_pdf_glyphs.py`](prover/km_pdf_glyphs.py) reads the page content streams and maps each character code to its glyph name through the encodings stored in the embedded fonts. Its output [`prover/km_pdf_glyphs.out`](prover/km_pdf_glyphs.out) (19 checks, all pass) confirms every inequality of Section 2.1, and the inequality $n\ge 2b+2$ of the weak form, at glyph level (**numerical**).
- **The name of the set.** The capital Greek letter in the name of the set of isotopes of bad arrays is the glyph `Gamma`. No font in the PDF contains a glyph named `Phi` (same output, lines 12–13 and 29).

### 2.4 Reading choices

Four points of the definition need a decision. Each is stated so that a reader can disagree with it explicitly.

1. **Which array.** Clauses (i) and (ii) of Definition 5.1 speak of an array named $X$, while the definition is about $A$. We read $X=A$. The source's observation after the definition speaks of the cells of the last column of $A$, which supports this reading.
2. **Quantifiers.** The integer $j$ is fixed by $n$ and $b$. We read "bad" as: *there exist* integers $i$, $k$ in the stated ranges and a set $T$ of $i$ symbols such that (i) and (ii) hold.
3. **Isotopes only.** $\Gamma_b$ contains the arrays $\theta(B)$ with $B$ a bad array and $\theta$ an isotopism; conjugates are not included, because the source defines them separately and names isotopisms only. Remark 13 shows that admitting conjugates would change nothing for the two squares of this work.
4. **Range.** Conjecture 5.3 is read for every $b\ge2$ and every $n$, as printed.

**What the proof needs from the definition.** The proof that our squares are not isotopes of bad arrays (Corollary 4, Lemmas 9 and 10) uses only clause (i) and the inequalities $i\le b$ and $b+j-i\le k\le b$. It does not use clause (ii) or the inequality $j\le i$. All these inequalities were read at glyph level.

### 2.5 The reading reproduces the source's own examples

| Statement of the source | Reproduced? | Evidence and label |
| --- | --- | --- |
| The order-5 array of Example 5.2 is a bad array | Yes, exactly as printed ($i=3$, $k=1$) | [`cert/KM-1_x.out`](cert/KM-1_x.out) lines 16–18, 28 and [`prover/km1_hand.out`](prover/km1_hand.out) S8 (**numerical**, two separately written checks) |
| The order-9 array of Example 5.2 (in $PLS(2,4;9)$) is an isotope of a bad array | Yes: it becomes a bad array after columns 5 and 9 are exchanged | [`cert/KM-1_x.out`](cert/KM-1_x.out) lines 19–21 and [`prover/km1_hand.out`](prover/km1_hand.out) S8 (**numerical**) |
| For $b=2$, the non-completable squares are exactly the isotopes of the two arrays of orders 4 and 5 | Yes, at orders 4, 5 and 6: of the 26, 924 and 81,624 squares with first row $1,2,\dots,n$, exactly 4, 36 and 0 are not completable, and these are exactly the isotopes of bad arrays | [`prover/km1_hand.out`](prover/km1_hand.out) S7 (**numerical**); the two arrays also in [`cert/KM-1_x.out`](cert/KM-1_x.out) lines 22–27 |

## 3. The theorem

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

A dot is an empty cell.

**Theorem.** With the definitions of Sections 1 and 2, read as in Section 2.4:

1. $W\in PLS(2,3;6)$ and $V\in PLS(2,4;7)$.
2. Neither $W$ nor $V$ is completable.
3. $W\notin\Gamma_3$ and $V\notin\Gamma_4$: no isotopism maps a bad array to $W$ or to $V$.

Consequently the "only if" half of Kuhl–McGinn Conjecture 5.3 is false for $(b,n)=(3,6)$ and for $(b,n)=(4,7)$.

The proof is assembled in Section 8. Part 1 is Lemma 5, part 2 is Lemmas 7 and 8, and part 3 is Lemmas 9 and 10. Sections 4–7 prove these lemmas in an order in which each step uses only earlier ones.

**Status.** Hand proof: **proved**. Every computational statement: **certified**. Parts 1 and 2: **formalized**. Part 3: the finite check is **certified** and the reduction to it (Lemmas 1–3) is **proved** by hand; not formalized.

## 4. Isotopisms between squares of this shape

This section shows that an isotopism between two members of $PLS(2,b;n)$ cannot move the full rows or the full columns, so it carries row sets to row sets and column pairs to column pairs. This turns "isotopic to a bad array" into a condition on the row sets and column pairs alone (Lemma 3), and gives a simple numerical test (Corollary 4).

Throughout this section $n\ge3$ and $1\le b\le n-1$. All statements in this section are **proved**.

**Lemma 1 (the shape is rigid).** Let $B\in PLS(2,b;n)$ and let $\theta=(\alpha,\beta,\gamma)$ be an isotopism with $\theta(B)\in PLS(2,b;n)$. Then $\alpha$ maps the set {1, 2} onto itself and $\beta$ maps $[b]$ onto itself. Hence $\alpha$ permutes the rows $3,\dots,n$ and $\beta$ permutes the columns $b+1,\dots,n$.

*Proof.* The proof counts filled cells. Every member of $PLS(2,b;n)$ has the same set $F$ of filled cells: the cells $(r,c)$ with $r\le2$ or $c\le b$. In $F$, rows 1 and 2 have $n$ cells and every other row has $b<n$ cells. The filled cells of $\theta(B)$ are the cells $(\alpha(r),\beta(c))$ with $(r,c)\in F$, so row $\alpha(r)$ of $\theta(B)$ has as many filled cells as row $r$ of $B$. Since $\theta(B)$ also has filled-cell set $F$, the permutation $\alpha$ maps the two rows with $n$ filled cells onto the two rows with $n$ filled cells. In the same way, columns $1,\dots,b$ of $F$ have $n$ cells and every other column has $2<n$ cells, so $\beta$ maps $[b]$ onto $[b]$. ∎

*Check.* For every $(b,n)$ with $3\le n\le6$ and $1\le b\le n-1$, a brute-force run over all pairs $(\alpha,\beta)$ finds that the pairs keeping $F$ are exactly those of the stated form; for $(b,n)=(3,6)$ these are 1,728 of the 518,400 pairs ([`prover/km1_hand.out`](prover/km1_hand.out) S5, lines 61–76; **numerical**).

**Lemma 2 (row sets and column pairs are carried along).** In the situation of Lemma 1, write $A=\theta(B)$. Then for every row $r\ge3$ and every column $c\ge b+1$:

```math
E_{\alpha(r)}(A)=\gamma\bigl(E_r(B)\bigr),\qquad D_{\beta(c)}(A)=\gamma\bigl(D_c(B)\bigr).
```

*Proof.* By Lemma 1, $\alpha(r)\ge3$ and $\beta(c)\ge b+1$, so both sides are defined. The triples of $A$ in row $\alpha(r)$ are the triples $(\alpha(r),\beta(c'),\gamma(s))$ with $(r,c',s)\in B$, so their symbols are the $\gamma(s)$ with $s$ in row $r$ of $B$. The statement for columns is the same with rows and columns exchanged. ∎

**Lemma 3 (when a square is an isotope of a bad array).** Let $b+2\le n\le 2b+1$, $j=n-b-1$ and $A\in PLS(2,b;n)$. Then $A\in\Gamma_b$ if and only if there are a column $c\ge b+1$, a set $K$ of rows of $A$, all at least 3, and a set $T$ of symbols such that

```math
T\subseteq E_r(A)\ \text{ for all } r\in K,\qquad T\cap D_c(A)=\emptyset,\qquad j\le\lvert T\rvert\le b,\qquad b+j-\lvert T\rvert\le\lvert K\rvert\le b .
```

*Proof.* We first restate badness, then transport it along an isotopism with Lemmas 1 and 2. Under reading choices 1 and 2, an array $B\in PLS(2,b;n)$ is bad if and only if there are integers $i,k$ and a set $T_B$ with $j\le i\le b$, $b+j-i\le k\le b$, $\lvert T_B\rvert=i$, $T_B\subseteq E_r(B)$ for $r=n-k+1,\dots,n$, and $T_B\cap D_n(B)=\emptyset$. Here the rows $n-k+1,\dots,n$ are at least 3, because $k\le b\le n-2$, so clause (i) for such a row $r$ is exactly the inclusion $T_B\subseteq E_r(B)$.

*Only if.* Let $A=\theta(B)$ with $B$ bad, with data $i,k,T_B$, and $\theta=(\alpha,\beta,\gamma)$. Put $K=\alpha(\lbrace n-k+1,\dots,n\rbrace)$, $T=\gamma(T_B)$ and $c=\beta(n)$. By Lemma 1, $K$ consists of rows at least 3, and $c\ge b+1$. By Lemma 2, $T\subseteq E_r(A)$ for every $r\in K$, and $T\cap D_c(A)=\gamma\bigl(T_B\cap D_n(B)\bigr)=\emptyset$. Finally $\lvert T\rvert=i$ and $\lvert K\rvert=k$.

*If.* Given $c,K,T$, let $\alpha$ fix 1 and 2 and map $K$ onto the last $\lvert K\rvert$ rows; this is possible because $\lvert K\rvert\le b\le n-2$. Let $\beta$ exchange the columns $c$ and $n$ (the identity if $c=n$) and let $\gamma$ be the identity. Put $B=\theta(A)$. Isotopisms keep rows and columns Latin, and $\alpha$, $\beta$ keep the set $F$ of Lemma 1, so $B\in PLS(2,b;n)$. By Lemma 2 each of the last $\lvert K\rvert$ rows of $B$ contains $T$, and $D_n(B)=D_c(A)$ is disjoint from $T$. So $B$ is bad with $i=\lvert T\rvert$ and $k=\lvert K\rvert$, and $A=\theta^{-1}(B)\in\Gamma_b$. ∎

Only the "only if" direction of Lemma 3 is used for the theorem. The "if" direction is used by the primary certificate for the counts of Section 11.

**Corollary 4 (a necessary condition).** For $A\in PLS(2,b;n)$ define

```math
\mu(A)=\max_{\emptyset\ne K\subseteq\{3,\dots,n\}}\Bigl(\lvert K\rvert+\Bigl\lvert\bigcap_{r\in K}E_r(A)\Bigr\rvert\Bigr),
```

the largest value of "number of chosen rows plus number of symbols common to all of them", over all nonempty sets $K$ of rows among $3,\dots,n$. If $b+2\le n\le 2b+1$ and $A\in\Gamma_b$, then $\mu(A)\ge n-1$.

*Proof.* We use the "only if" direction of Lemma 3. Take $c,K,T$ from it. The set $K$ is nonempty, because $\lvert K\rvert\ge b+j-\lvert T\rvert\ge j\ge1$ (using $\lvert T\rvert\le b$). The set $T$ is contained in the intersection of the $E_r(A)$ with $r\in K$. Hence $\mu(A)\ge\lvert K\rvert+\lvert T\rvert\ge b+j=n-1$. ∎

*Checks.* (a) In exhaustive runs at $(b,n)=(2,4),(2,5),(3,5),(3,6)$, every square that meets the criterion of Lemma 3 has $\mu\ge n-1$ ([`prover/km1_hand.out`](prover/km1_hand.out) S7 and S11; **numerical**). (b) The primary certificate decides membership in $\Gamma_3$ through Lemma 3, and the independent certificate applies Definition 5.1 directly to the rearranged arrays (Section 7). The two agree on the number of members of $\Gamma_3$ among all 1,680 and all 501,888 squares of Section 11 (**certified**). (c) For $W$, Definition 5.1 was applied directly to $\theta(W)$ for all 518,400 pairs $(\alpha,\beta)$ of a row and a column permutation: 1,728 of them give an array in $PLS(2,3;6)$, as Lemma 1 predicts, and none is a bad array ([`prover/km1_hand.out`](prover/km1_hand.out) S6, line 79; **numerical**).

## 5. The two squares belong to the class

The row sets and column pairs, read off the two arrays (also printed in [`cert/KM-1.out`](cert/KM-1.out) lines 24 and 67):

| | $E_3$ | $E_4$ | $E_5$ | $E_6$ | $E_7$ | column pairs |
| --- | --- | --- | --- | --- | --- | --- |
| $W$ | {1, 4, 5} | {1, 2, 3} | {2, 5, 6} | {3, 4, 6} | — | $D_4$ = {2, 4}, $D_5$ = {3, 5}, $D_6$ = {1, 6} |
| $V$ | {1, 4, 5, 6} | {1, 2, 3, 4} | {1, 2, 5, 7} | {3, 5, 6, 7} | {2, 4, 6, 7} | $D_5$ = {2, 5}, $D_6$ = {4, 6}, $D_7$ = {1, 7} |

**Lemma 5.** $W\in PLS(2,3;6)$ and $V\in PLS(2,4;7)$.

*Proof (inspection).* *Shape.* In $W$ the filled cells are exactly those in rows 1–2 or columns 1–3, and in $V$ exactly those in rows 1–2 or columns 1–4. All entries lie in $[6]$, respectively $[7]$.

*Latin property of $W$.* Rows 1 and 2 are the permutations 123456 and 654231 of $[6]$. Columns 1, 2, 3 read 1,6,4,2,5,3; 2,5,1,3,6,4; 3,4,5,1,2,6, and each is a permutation of $[6]$. Columns 4, 5, 6 hold the pairs 4,2; 5,3; 6,1 of distinct symbols. Rows 3–6 hold 4,1,5; 2,3,1; 5,6,2; 3,4,6, three distinct symbols each.

*Latin property of $V$.* Rows 1 and 2 are the permutations 1234567 and 5367241 of $[7]$. Columns 1–4 read 1,5,6,4,7,3,2; 2,3,4,1,5,6,7; 3,6,5,2,1,7,4; 4,7,1,3,2,5,6, and each is a permutation of $[7]$. Columns 5, 6, 7 hold the pairs 5,2; 6,4; 7,1. Rows 3–7 hold 6,4,5,1; 4,1,2,3; 7,5,1,2; 3,6,7,5; 2,7,4,6, four distinct symbols each. ∎

**Status.** Proved (inspection). Certified: [`cert/KM-1.out`](cert/KM-1.out) lines 22–23 and 65–66; [`cert/KM-1_x.out`](cert/KM-1_x.out) lines 37 and 49. Formalized: `KuhlMcGinn.W.shape`, `KuhlMcGinn.W.partial_latin`, `KuhlMcGinn.V.shape`, `KuhlMcGinn.V.partial_latin`.

## 6. Neither square can be completed

The idea is simple. In a completion, each of the rows $3,\dots,n$ must place its missing symbols in the empty columns while avoiding the column pairs. For $W$ and $V$ this leaves only two or three ways per row, and a short case analysis shows that no choice of these keeps every column Latin.

**Lemma 6 (admissible fillings).** Let $A\in PLS(2,b;n)$ and suppose $L$ is a completion of $A$. Fix a row $r\ge3$. Then the entries of row $r$ of $L$ in columns $b+1,\dots,n$ are an ordering of the $n-b$ symbols of $[n]\setminus E_r(A)$, and the entry in each column $c$ is not in $D_c(A)$.

*Proof.* Row $r$ of $L$ contains every symbol of $[n]$ exactly once. Its cells in columns $1,\dots,b$ hold $E_r(A)$, so its cells in columns $b+1,\dots,n$ hold the symbols of $[n]\setminus E_r(A)$, each exactly once. Column $c$ of $L$ already holds the two symbols of $D_c(A)$ in rows 1 and 2, so the cell $(r,c)$ holds neither. ∎ (**proved**)

We call such an ordering an **admissible filling** of row $r$, and write it as a word: for example 362 means 3, 6, 2 in the three empty columns from left to right.

**Lemma 7.** $W$ is not completable.

*Proof.* Suppose $L$ is a completion of $W$. Table 1 lists, for each of the rows 3–6, the six orderings of the three missing symbols. An ordering is struck out by the first empty column (4, 5 or 6) whose column pair, $D_4$ = {2, 4}, $D_5$ = {3, 5} or $D_6$ = {1, 6}, contains its entry there.

**Table 1.**

| Row | Missing symbols | Excluded orderings (reason) | Admissible fillings |
| --- | --- | --- | --- |
| 3 | 2, 3, 6 | 236, 263 (2 in column 4); 326 (6 in column 6); 632 (3 in column 5) | 362, 623 |
| 4 | 4, 5, 6 | 456, 465 (4 in column 4); 546 (6 in column 6); 654 (5 in column 5) | 564, 645 |
| 5 | 1, 3, 4 | 413, 431 (4 in column 4); 134 (3 in column 5); 341 (1 in column 6) | 143, 314 |
| 6 | 1, 2, 5 | 215, 251 (2 in column 4); 152 (5 in column 5); 521 (1 in column 6) | 125, 512 |

By Lemma 6, each of the rows 3–6 of $L$ carries one of its two admissible fillings. Column 4 of $L$ is Latin, so the first letters of the four chosen fillings are pairwise different.

- *Case 1: row 3 is 362.* Column 4 holds 3 in row 3. So row 5 is not 314; it is 143, and column 4 holds 1 in row 5. So row 6 is not 125; it is 512, and column 4 holds 5 in row 6. So row 4 is not 564; it is 645. Now column 5 holds 4 in row 4 (from 645) and 4 in row 5 (from 143). This contradicts that column 5 of $L$ is Latin.
- *Case 2: row 3 is 623.* Column 4 holds 6 in row 3. So row 4 is not 645; it is 564, and column 4 holds 5 in row 4. So row 6 is not 512; it is 125, and column 4 holds 1 in row 6. So row 5 is not 143; it is 314. Now column 5 holds 2 in row 3 (from 623) and 2 in row 6 (from 125). This contradicts that column 5 of $L$ is Latin.

Both cases are impossible, so $L$ does not exist. ∎

**Status.** Proved (hand proof above). Certified by two different exhaustive methods:

- the primary program tries all $6^4=1296$ combinations of one ordering of the three missing symbols per row, with no pruning, and finds 0 Latin squares; a separate row-by-row search also counts 0 completions; Table 1 and both cases are re-derived, and all 16 combinations of admissible fillings are listed, each with a repeated symbol in some column ([`cert/KM-1.out`](cert/KM-1.out) lines 25–51);
- the independent program lists, for each empty column, every assignment of that column's missing symbols to the rows 3–6 that avoids the row sets, and counts the ways to choose one assignment per column with Latin rows: 0 ([`cert/KM-1_x.out`](cert/KM-1_x.out) line 38).

Formalized: `KuhlMcGinn.W.not_completable` (see [`LEAN.md`](LEAN.md)).

**Lemma 8.** $V$ is not completable.

*Proof.* Suppose $L$ is a completion of $V$. Table 2 lists, for each of the rows 3–7, the six orderings of the three missing symbols, struck out as before with $D_5$ = {2, 5}, $D_6$ = {4, 6} and $D_7$ = {1, 7}.

**Table 2.**

| Row | Missing symbols | Excluded orderings (reason) | Admissible fillings |
| --- | --- | --- | --- |
| 3 | 2, 3, 7 | 237, 273 (2 in column 5); 327 (7 in column 7) | 372, 723, 732 |
| 4 | 5, 6, 7 | 567, 576 (5 in column 5); 765 (6 in column 6); 657 (7 in column 7) | 675, 756 |
| 5 | 3, 4, 6 | 346, 643 (4 in column 6); 364, 463 (6 in column 6) | 436, 634 |
| 6 | 1, 2, 4 | 214, 241 (2 in column 5); 142 (4 in column 6); 421 (1 in column 7) | 124, 412 |
| 7 | 1, 3, 5 | 513, 531 (5 in column 5); 351 (1 in column 7) | 135, 153, 315 |

By Lemma 6, each of the rows 3–7 of $L$ carries one of its admissible fillings.

*Step 1.* Both admissible fillings of row 5 have 3 in column 6. Column 6 of $L$ is Latin, so no other row has 3 in column 6. This excludes 732 for row 3 and 135 for row 7. So row 3 is 372 or 723, and row 7 is 153 or 315.

*Step 2.*

- *Case A: row 3 is 372.* Column 6 holds 7 in row 3. So row 4 is not 675; it is 756, and column 6 holds 5 in row 4. So row 7 is not 153; it is 315. Now column 5 holds 3 in row 3 (from 372) and 3 in row 7 (from 315). This contradicts that column 5 of $L$ is Latin.
- *Case B: row 3 is 723.* Column 6 holds 2 in row 3. So row 6 is not 124; it is 412, and column 6 holds 1 in row 6. So row 7 is not 315; it is 153. Now column 7 holds 3 in row 3 (from 723) and 3 in row 7 (from 153). This contradicts that column 7 of $L$ is Latin.

Both cases are impossible, so $L$ does not exist. ∎

**Status.** Proved (hand proof above; Table 2 and both cases re-derived mechanically in [`prover/km1_hand.out`](prover/km1_hand.out) S2, lines 28–39, **numerical**). Certified by two different exhaustive methods:

- the primary program's row-by-row search over the orderings of the three missing symbols of each of the rows 3–7 counts 0 completions ([`cert/KM-1.out`](cert/KM-1.out) line 68). The search space has $6^5=7776$ leaves. An earlier archived run printed the wrong label "24^5 orderings" there; the label was corrected and the certificates rerun (Section 14, item 1);
- the independent program's column-assignment count is 0 ([`cert/KM-1_x.out`](cert/KM-1_x.out) line 50).

Formalized: `KuhlMcGinn.V.not_completable` (see [`LEAN.md`](LEAN.md)).

## 7. Neither square is an isotope of a bad array

The plan is to compute $\mu(W)$ and $\mu(V)$ from the row sets and compare with Corollary 4.

**Lemma 9.** $\mu(W)=4$. Hence $W\notin\Gamma_3$.

*Proof.* The rows containing each symbol, read off the row sets of $W$ in Section 5:

| Symbol | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- |
| Rows (among 3–6) containing it | 3, 4 | 4, 5 | 4, 6 | 3, 6 | 3, 5 | 5, 6 |

Every symbol lies in exactly two of the four rows, and the six pairs of rows in the table are the six different pairs. So any two row sets share exactly one symbol, and no symbol lies in three of them. For a nonempty set $K$ of rows, the quantity in the definition of $\mu$ is:

- $1+3=4$ when $\lvert K\rvert=1$;
- $2+1=3$ when $\lvert K\rvert=2$;
- $3+0=3$ when $\lvert K\rvert=3$;
- $4+0=4$ when $\lvert K\rvert=4$.

So $\mu(W)=4<5=n-1$. Here $b=3$ and $n=6$ satisfy $b+2\le n\le 2b+1$, so Corollary 4 gives $W\notin\Gamma_3$. ∎

The same conclusion in the terms of Definition 5.1: for $(b,n)=(3,6)$ we have $j=2$, so the allowed pairs are $(i,k)=(2,3),(3,2),(3,3)$. A bad array therefore needs three of its last rows to share two symbols, or two of them to share three. By Lemmas 1 and 2, the row sets of any isotope of $W$ in $PLS(2,3;6)$ are images of those of $W$ under one symbol permutation, so any two of them share exactly one symbol.

**Status.** Proved (hand proof above, using Lemmas 1–3 and Corollary 4). Certified:

- primary: the largest value of $\lvert K\rvert$ plus the number of common symbols is 4; the row sets meet pairwise in one symbol; the criterion of Lemma 3 has no witness ([`cert/KM-1.out`](cert/KM-1.out) lines 52–54);
- independent: Definition 5.1 applied directly to all 24 orderings of the rows 3–6, each of the 3 choices of the empty column placed last, every allowed $(i,k)$ and every $i$-subset $T$ of $[6]$: no bad array ([`cert/KM-1_x.out`](cert/KM-1_x.out) line 39).

Not formalized.

**Lemma 10.** $\mu(V)=5$. Hence $V\notin\Gamma_4$.

*Proof.* The rows containing each symbol, read off the row sets of $V$ in Section 5:

| Symbol | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Rows (among 3–7) containing it | 3, 4, 5 | 4, 5, 7 | 4, 6 | 3, 4, 7 | 3, 5, 6 | 3, 6, 7 | 5, 6, 7 |

Three facts follow from the table.

- (a) No symbol lies in four rows.
- (b) The six symbols that lie in three rows (all but 3) lie in six different triples of rows. So three rows share at most one symbol.
- (c) Two rows share at most two symbols. A symbol shared by two rows is one whose entry in the table lists both rows. Rows 4 and 6 are listed together only under symbol 3. Each of the other nine pairs of rows is listed together under exactly two symbols: rows 3, 4 under 1 and 4; rows 3, 5 under 1 and 5; rows 3, 6 under 5 and 6; rows 3, 7 under 4 and 6; rows 4, 5 under 1 and 2; rows 4, 7 under 2 and 4; rows 5, 6 under 5 and 7; rows 5, 7 under 2 and 7; rows 6, 7 under 6 and 7.

For a nonempty set $K$ of rows, the quantity in the definition of $\mu$ is:

- $1+4=5$ when $\lvert K\rvert=1$;
- at most $2+2=4$ when $\lvert K\rvert=2$, by (c);
- at most $3+1=4$ when $\lvert K\rvert=3$, by (b);
- $\lvert K\rvert+0\le5$ when $\lvert K\rvert$ is 4 or 5, by (a).

So $\mu(V)=5<6=n-1$. Here $b=4$ and $n=7$ satisfy $b+2\le n\le 2b+1$, so Corollary 4 gives $V\notin\Gamma_4$. ∎

**Status.** Proved (hand proof above, using Lemmas 1–3 and Corollary 4; the table, facts (a)–(c) and $\mu(V)=5$ re-derived in [`prover/km1_hand.out`](prover/km1_hand.out) S4, lines 54–59, **numerical**). The value $\mu(V)=5$ itself is not printed by the certificates. The statement $V\notin\Gamma_4$ is certified:

- primary: the criterion of Lemma 3 has no witness for $V$ ([`cert/KM-1.out`](cert/KM-1.out) line 69);
- independent: Definition 5.1 applied directly to all 120 orderings of the rows 3–7, each of the 3 choices of the empty column placed last, every allowed $(i,k)$ and every $i$-subset $T$ of $[7]$: no bad array ([`cert/KM-1_x.out`](cert/KM-1_x.out) line 51).

Not formalized.

**Why the computer checks of Lemmas 9 and 10 are not circular.** "Isotopic to a bad array" quantifies over all $(n!)^3$ isotopisms. Each program reduces this to a finite search by a lemma proved by hand above, and neither uses the theorem it helps to prove. The primary program uses the criterion of Lemma 3. The independent program uses Lemma 1 and the fact that badness depends only on the row sets of the last rows and the column pair of the last column; so it suffices to try every ordering of the rows $3,\dots,n$ and every choice of the empty column placed last. The replay script of Section 4, check (c), uses even less: it tries all row and column permutations of $W$ and relies only on the fact that a permutation of the symbols does not change whether an array is bad (the set $T$ is existentially quantified).

## 8. Proof of the theorem

*Proof.* Part 1 is Lemma 5. Part 2 is Lemmas 7 and 8, which use Lemma 6. Part 3 is Lemmas 9 and 10, which use Corollary 4 and, through it, Lemmas 1–3. For the last sentence, take $A=W$ with $(b,n)=(3,6)$, and $A=V$ with $(b,n)=(4,7)$: each is a member of $PLS(2,b;n)$ that cannot be completed and is not in $\Gamma_b$. ∎

## 9. The "if" half of the conjecture holds

This section is not needed for the theorem. It confirms, in our notation, that the source's observation is right, so that the conjecture fails only in the direction stated.

**Proposition 11 (source, p. 197).** Members of $\Gamma_b$ cannot be completed.

*Proof.* By the invariance of completability under isotopisms (Section 1), it suffices to treat a bad array $A$, with data $i,k,T$. Suppose $L$ is a completion. The rows $r=n-k+1,\dots,n$ are at least 3, because $k\le b\le n-2$. The cells $(r,n)$ of $L$ in these rows hold $k$ different symbols. None is in $T$, because row $r$ already contains $T$ in its first $b$ cells. None is in $D_n(A)$, because column $n$ already contains it in rows 1 and 2. Since $T$ and $D_n(A)$ are disjoint, at most $n-i-2$ symbols remain, so $k\le n-i-2$. This contradicts $k\ge b+j-i=n-1-i$. ∎

**Status.** Cited (the source's argument), with this re-proof (**proved**). Consistent with the certified counts of Section 11, which show that every member of $\Gamma_3$ with first row $1,2,\dots,n$ is non-completable for $n=5,6$ (at $n=6$: $12{,}672-2{,}304=10{,}368$, the number of members of $\Gamma_3$).

## 10. Remarks

These remarks are not needed for the theorem.

**Remark 12 (what kind of obstruction $W$ and $V$ are).** In a bad array the obstruction sits in one column: the last cells of the last column cannot be filled (Proposition 11). In $W$ and $V$ every empty column can be filled on its own, respecting all row sets. For example, in $W$ the rows 3, 4, 5, 6 can receive 3, 6, 1, 5 in column 4, or 2, 6, 4, 1 in column 5, or 2, 4, 3, 5 in column 6; in $V$ the rows 3–7 can receive 3, 7, 6, 4, 1 in column 5, or 2, 7, 3, 1, 5 in column 6, or 2, 5, 6, 4, 3 in column 7. So the obstruction in $W$ and $V$ comes from the interaction of several columns: columns 4 and 5 in Lemma 7, and column 6 with column 5 or 7 in Lemma 8. (**Proved**, direct check against the table of Section 5; **numerical**: [`prover/km1_hand.out`](prover/km1_hand.out) S10, and [`cert/KM-1.out`](cert/KM-1.out) lines 55 and 70, primary program only.)

**Remark 13 (conjugates would not help).** Suppose $W$ were an isotope of a conjugate of a bad array $B\in PLS(2,3;6)$. Conjugating an isotope gives an isotope of the conjugate, with the three permutations reordered. So some conjugate of $W$ would be an isotope of $B$, and would have the numbers of filled cells per row and per column of a member of $PLS(2,3;6)$: two rows with 6 and four rows with 3, three columns with 6 and three columns with 2. Among the six conjugates of $W$, only $W$ itself has this profile:

| Conjugate (new row, new column) | Filled cells per row | Filled cells per column |
| --- | --- | --- |
| (row, column): $W$ itself | 6, 6, 3, 3, 3, 3 | 6, 6, 6, 2, 2, 2 |
| (column, row) | 6, 6, 6, 2, 2, 2 | 6, 6, 3, 3, 3, 3 |
| (symbol, column) | 4 in every row | 6, 6, 6, 2, 2, 2 |
| (row, symbol) | 6, 6, 3, 3, 3, 3 | 4 in every column |
| (column, symbol) | 6, 6, 6, 2, 2, 2 | 4 in every column |
| (symbol, row) | 4 in every row | 6, 6, 3, 3, 3, 3 |

The entries "4" hold because every symbol of $W$ occurs in rows 1 and 2 and in exactly two of the rows 3–6 (Lemma 9). The same computation for $V$ shows that only $V$ itself has the profile of $PLS(2,4;7)$. (**Proved**; **numerical** for both arrays: [`prover/km1_hand.out`](prover/km1_hand.out) S9, lines 100–114.)

## 11. Counts at orders 5 and 6

**Proposition 14.** Among the members of $PLS(2,3;n)$ whose first row is $1,2,\dots,n$:

| $n$ | squares | not completable | in $\Gamma_3$ | not completable and not in $\Gamma_3$ |
| --- | --- | --- | --- | --- |
| 5 | 1,680 | 432 | 432 | 0 |
| 6 | 501,888 | 12,672 | 10,368 | 2,304 |

**Status.** Certified. Two independent exact enumerations agree:

- primary ([`cert/KM-1.out`](cert/KM-1.out) lines 75–78): row 2 first, then the columns; results cached by the row sets and column pairs; $\Gamma_3$ decided by the criterion of Lemma 3;
- independent ([`cert/KM-1_x.out`](cert/KM-1_x.out) lines 54–61): columns first, then row 2; no caching; $\Gamma_3$ decided by Definition 5.1 applied directly.

A third enumeration in [`prover/km1_hand.out`](prover/km1_hand.out) S11 (lines 126–131) gives the same eight numbers (**numerical**).

Proposition 14 is not used in the proof of the theorem. It adds two facts.

- **At $(b,n)=(3,5)$ the conjecture holds** (**proved**, from the certified counts). Every member of $PLS(2,3;5)$ becomes one with first row $1,\dots,5$ after a permutation of the symbols, and neither completability nor membership in $\Gamma_3$ changes under a permutation of the symbols, because both are invariant under isotopisms.
- **At $(b,n)=(3,6)$ the square $W$ is not an isolated exception:** 2,304 of the 12,672 non-completable squares with first row $1,\dots,6$ lie outside $\Gamma_3$ (**certified**).

## 12. Scope: what is refuted and what is not

**What is established.** The "only if" half of Conjecture 5.3 is false at $(b,n)=(3,6)$ and $(4,7)$. These orders are $n=2b$ and $n=2b-1$. Both lie in the range $b+2\le n\le 2b+1$ in which bad arrays exist. What fails is the claim that the isotopes of bad arrays are the *only* non-completable squares at these small orders.

**What is not established, and not claimed.**

1. **The weak form is not refuted.** The statement "every member of $PLS(2,b;n)$ is completable when $n\ge 2b+2$" concerns $n\ge8$ for $b=3$ and $n\ge10$ for $b=4$. $W$ has order 6 and $V$ has order 7. The weak form is the statement that all later sources carry: Conjecture 1.1 of Casselgren and Göransson ([arXiv:2005.08214](https://arxiv.org/abs/2005.08214): $b=3$, $n\ge8$), MathDB problem [346524](https://mathdb.com/p/346524), and the conjecture on slide 65 of Kuhl's 2017 talk ([slides](https://www.cs.du.edu/~petr/milehigh/2017/kuhl.pdf)). **This work must not be described as refuting any of these.** It is open as far as this work is concerned.
2. **The "if" half is not affected.** It is the source's observation (Proposition 11).
3. **The case $b=2$ is not affected.** It is Theorem 4.1 of the source.
4. **Nothing is claimed for other pairs $(b,n)$**, in particular not for $(3,7)$, $(4,6)$, $(4,8)$, $(4,9)$ or any $b\ge5$. No corrected list of non-completable squares is proposed.
5. **Nothing is claimed about what the authors knew or intended.** Kuhl's 2017 talk states only the weak form and gives no reason for dropping the characterization.

## 13. Table of steps

| Step | Statement | Label | Evidence |
| --- | --- | --- | --- |
| Section 1, 2.1–2.2 | Definitions, bad arrays, $\Gamma_b$, Conjecture 5.3 | cited | source pp. 186–187, 193, 196–197; [`prover/km_pdf_glyphs.out`](prover/km_pdf_glyphs.out) |
| Section 2.4 | Reading choices | proved | Section 2.5 |
| Lemma 1 | An isotopism between members of $PLS(2,b;n)$ keeps rows 1, 2 and columns $1,\dots,b$ | proved; numerical for $n\le6$ | [`prover/km1_hand.out`](prover/km1_hand.out) S5 |
| Lemma 2 | Row sets and column pairs are carried along | proved | — |
| Lemma 3 | Criterion for membership in $\Gamma_b$ | proved; numerical at $b=2$ and for $W$, $V$; certified agreement with Definition 5.1 at $b=3$, $n=5,6$ | [`prover/km1_hand.out`](prover/km1_hand.out) S6–S8; [`cert/KM-1.out`](cert/KM-1.out) 75–78 with [`cert/KM-1_x.out`](cert/KM-1_x.out) 54–61 |
| Corollary 4 | $A\in\Gamma_b$ implies $\mu(A)\ge n-1$ | proved | — |
| Lemma 5 | $W\in PLS(2,3;6)$, $V\in PLS(2,4;7)$ | proved; certified; formalized | [`cert/KM-1.out`](cert/KM-1.out) 22–23, 65–66; [`cert/KM-1_x.out`](cert/KM-1_x.out) 37, 49; Lean |
| Lemma 6 | Admissible fillings | proved | — |
| Lemma 7 | $W$ is not completable | proved; certified; formalized; Table 1 numerical | [`cert/KM-1.out`](cert/KM-1.out) 25–26 (certified), 27–51 (primary only); [`cert/KM-1_x.out`](cert/KM-1_x.out) 38; Lean `W.not_completable` |
| Lemma 8 | $V$ is not completable | proved; certified; formalized | [`cert/KM-1.out`](cert/KM-1.out) 68; [`cert/KM-1_x.out`](cert/KM-1_x.out) 50; Lean `V.not_completable` |
| Lemma 9 | $\mu(W)=4$, so $W\notin\Gamma_3$ | proved; the finite check for $W\notin\Gamma_3$ certified; $\mu(W)=4$ numerical; not formalized | [`cert/KM-1.out`](cert/KM-1.out) 52–54; [`cert/KM-1_x.out`](cert/KM-1_x.out) 39 |
| Lemma 10 | $\mu(V)=5$, so $V\notin\Gamma_4$ | proved; $V\notin\Gamma_4$ certified; $\mu(V)=5$ numerical; not formalized | [`cert/KM-1.out`](cert/KM-1.out) 69; [`cert/KM-1_x.out`](cert/KM-1_x.out) 51; [`prover/km1_hand.out`](prover/km1_hand.out) S4 |
| Theorem | Parts 1–3 and the failure of the "only if" half at (3, 6) and (4, 7) | proved; all computational content certified; parts 1–2 formalized | Sections 3–8 |
| Proposition 11 | Members of $\Gamma_b$ cannot be completed | cited; re-proof proved | Section 9 |
| Remark 12 | Every empty column of $W$, $V$ can be filled alone | proved; numerical | [`prover/km1_hand.out`](prover/km1_hand.out) S10 |
| Remark 13 | No other conjugate of $W$, $V$ has the shape | proved; numerical | [`prover/km1_hand.out`](prover/km1_hand.out) S9 |
| Proposition 14 | Counts at $b=3$, $n=5,6$ | certified (the column "in $\Gamma_3$" also rests on Lemma 1 or Lemma 3, proved by hand) | [`cert/KM-1.out`](cert/KM-1.out) 75–78; [`cert/KM-1_x.out`](cert/KM-1_x.out) 54–61 |

## 14. Known issues

1. **A wrong label, now corrected.** An earlier archived run of the primary certificate said on line 68 that the search for $V$ covers "24^5 orderings". Each of the rows 3–7 of $V$ misses 3 symbols, so there are $6^5=7776$ orderings, and the code always enumerated exactly these; its result 0 is confirmed by the independent program ([`cert/KM-1_x.out`](cert/KM-1_x.out) line 50), by Lean, and by an unpruned run over all 7,776 fillings ([`prover/km1_hand.out`](prover/km1_hand.out) line 45). After review round 1 the label in the script was corrected and both certificates were rerun from a clean clone; the archived [`cert/KM-1.out`](cert/KM-1.out) is that rerun.
2. **$\mu(V)=5$ and Table 2 are not printed by the certificates**, only their consequences ($V$ not completable, $V\notin\Gamma_4$). They are proved by hand here and re-derived by the replay script ([`prover/km1_hand.out`](prover/km1_hand.out) S2 and S4).
3. **Quotation.** Only the assertion of Conjecture 5.3 is quoted. The definitions are restated in our own words with page numbers; a reader should compare Section 2.1 with pp. 196–197 of the source.
4. **What a hostile reader should attack first:** the reading choices 1 (the array named $X$), 2 (the quantifiers on $i$ and $k$) and 3 (isotopes only). Section 2.4 says what Corollary 4 needs from the definition. The values $\mu(W)=4$ and $\mu(V)=5$ are properties of the two arrays and do not depend on the reading. Remark 13 covers reading choice 3.
