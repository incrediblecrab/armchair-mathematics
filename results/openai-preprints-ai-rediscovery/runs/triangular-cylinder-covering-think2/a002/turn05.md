REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean verified `simplex_mixed_box_exact_chord_capacity`: for a simplex density \(1+\sum_k w_k1_{B_k}\) with nonnegative weights summing to at most one, the full chord from \(n\) to \(p\) maximizes weighted parameter length in direction \(p-n\). The exact maximum is \(1+\sum_k w_k\max(r_k(p)+r_k(n)-1,0)\), where \(r_k(v)\) is the largest \(t\in[0,1]\) with \(tv\) inside the coordinate bounds of \(B_k\). Lean also verified that vertex and edge-midpoint distance tests suffice for the central half-box, and that the mixed-box bound has a convex sublevel set in displacement and reciprocal-reach coordinates.

Lean verified a limitation of this approach in `tetra_middle_diagonal_bounded_density_defect`. Under its slice and integrability hypotheses, a fiber density bound \(M=2\) and diagonal chord cap \(q=1/\sqrt2\) force total coordinate mass at most
\[
\tfrac14-(\tfrac34-1/\sqrt2)^2<\tfrac14.
\]
This excludes attaining the target mass under those caps; it does **not** produce a cheaper cylinder cover.

The missing step is a lower bound for actual one-fold covers with unrestricted spanning axes, or an explicit cover violating it. A concrete next target is to show that when area is removed from an opposite-edge matching, the oblique bases needed to cover the points missed by both edge cylinders cost at least the area saved.
