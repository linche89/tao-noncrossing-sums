# An elementary elimination proof for Tao's noncrossing-sums inequality

**Che Lin** · November 28, 2026

[Read the four-page paper (PDF)](tao_noncrossing_sums.pdf) · [LaTeX source](tao_noncrossing_sums.tex) · [Lean theorem](lean/Tao68/IndexedOriginal.lean)

This research note gives a direct combinatorial proof of Conjecture 6.8 in Terence Tao’s *An integration approach to the Toeplitz square peg problem*. For three rows of distinct real heights of arbitrary positive odd lengths, Tao’s noncrossing sign conditions force their total alternating sum to be strictly negative. The proof removes a batch of shortest edges while preserving the sign conditions. It also gives a quantitative bound with sharp universal coefficient 1. The general square peg problem for arbitrary Jordan curves remains open. [Tao's statement, p. 33](https://arxiv.org/pdf/1611.07441v2#page=33)

The qualitative inequality already follows through Tao’s reductions from four-curve area results. The contribution here is an elementary proof, a certificate that can be computed from each admissible input, and a sharp gap estimate. [Valerio](https://arxiv.org/abs/2610.21076v2) · [Naseri Sadr](https://arxiv.org/abs/2610.24376v1) · [Literature notes and source comparison (Chinese)](square-peg-literature-check.md)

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
