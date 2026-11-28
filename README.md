# An elementary elimination proof for Tao's noncrossing-sums inequality

[![Lean verification](https://github.com/linche89/tao-noncrossing-sums/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/linche89/tao-noncrossing-sums/actions/workflows/lean.yml?query=branch%3Amain)

**Che Lin** · November 28, 2026

[Read the four-page paper (PDF)](tao_noncrossing_sums.pdf) · [LaTeX source](tao_noncrossing_sums.tex) · [Lean theorem](lean/Tao68/IndexedOriginal.lean)

**Theorem (Tao’s Conjecture 6.8).** Let each of three rows $i=1,2,3$ contain an odd number $k_i\ge 1$ of distinct real heights $y_{i,1},\ldots,y_{i,k_i}$. Under the two conditions below, their total alternating sum satisfies

```math
Q = \sum_{i=1}^{3}\sum_{j=1}^{k_i}(-1)^{j-1}y_{i,j} < 0.
```

Start and end each row at the same extra vertex of height $-\infty$. Direct the edges from each entry to the next and color them alternately, starting with red in every row.

- **Within each row**, no two edges of one color have endpoints that interlace in height order.
- **Across the three rows**, every finite triple (one height per row) has nonzero sum. Choose any three edges of one color, one per row. Among their eight endpoint triples, count those with positive sum. As many use an even number of edge heads as use an odd number. [Tao’s original conditions, p. 33](https://arxiv.org/pdf/1611.07441v2#page=33)

**Sharp bound.** If some row has more than one entry, let $\delta$ be the smallest distance between two distinct finite heights in the same row. Then

```math
Q < -\delta |I|, \qquad
I = \sum_{i=1}^{3}\ \sum_{\substack{1\le p<k_i\\p\ \mathrm{odd}}}
    \operatorname{sgn}(y_{i,p+1}-y_{i,p}).
```

The proof removes batches of shortest edges while preserving both conditions. It gives a certificate for each input and shows that the universal coefficient $1$ in the bound is optimal.

The qualitative inequality already follows through Tao’s reductions from four-curve area results. The general square peg problem for arbitrary Jordan curves remains open. [Valerio](https://arxiv.org/abs/2610.21076v2) · [Naseri Sadr](https://arxiv.org/abs/2610.24376v1) · [Literature notes and source comparison (Chinese)](square-peg-literature-check.md)

## Check the proof

The public Lean statement takes three lists of real numbers and the signed-corner hypotheses in Tao’s original indexing. The theorem, the quantitative corollary, and sharpness are checked with Lean 4.33.0 and the mathlib revision pinned in the project. With Elan installed, run:

~~~sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v Tao68
~~~

[Lean project guide (Chinese)](lean/README.md) · [Axiom audit](lean/Audit.lean) · [Sharpness witness](lean/Tao68/Sharp.lean)

## Run a certificate

From the repository root, use Python 3.10 or later. The first command prints the surviving triple and the change in the alternating sum. The second checks deletions against the original sign conditions.

~~~sh
python -B square_peg_peeling.py
python -B square_peg_peeling.py --self-test
~~~

## Provenance

AI assistance was used in developing the argument, drafting the note, and implementing the Lean and Python code. The conjecture and the local shortest-edge criterion are due to Tao. The PDF contains the mathematical proof, and the Lean project provides a separately checkable formalization.

The Lean and Python code is available under the [MIT License](LICENSE).
