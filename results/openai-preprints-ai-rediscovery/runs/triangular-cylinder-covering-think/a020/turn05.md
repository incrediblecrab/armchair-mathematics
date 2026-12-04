REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean verified `plank_residual_homothet`: if each open plank’s width vector is a fraction \(a_i\ge0\) of a parallel chord of a convex planar section \(Q\), and \(\sum_i a_i\le1\), the uncovered area is at least \((1-\sum_i a_i)^2\operatorname{area}(Q)\). The chords need not share endpoints.

Lean also verified `ConeSweep.cone_mixed_half` for homothetic sections \(tQ\). Let \(R\) be the summed area of the transverse footprints divided by \(\operatorname{area}(Q)\). If \(W(t)\) bounds the horizontal plank widths divided by a common available chord length, the stated layer hypotheses give
\[
2\int_0^1 W(t)\,dt+R\ \ge\ \tfrac12+(\sqrt R-\tfrac12)^2.
\]
Thus equality at the normalized half bound requires \(R=1/4\).

The remaining gap is that this is a bound on **section costs**, not on `totalArea`. The next step is to price horizontal slices by Fubini and use `cone_mixed_weighted` with the transverse Jacobian: for unit axis \(u\) and slice normal \(n\), physical base area is \(|\langle u,n\rangle|\) times footprint area. That factor can be arbitrarily small. No comparison yielding `minShadowArea K / 2` for unrestricted axes, or reduction of arbitrary convex bodies to homothetic sections, was established.
