REPORT:
**The four-tableau hypothesis holds for the entire residual class.** The exact integer search returned `unsat` even with the seed-failure conditions omitted and the minimum Horn margin relaxed from \(m=2\) to \(m\ge2\). No upper bound was imposed on \(p\), \(q\), or the partition gaps. This rules out a KTT counterexample in this class, not in general.

The control gave **61 distinct triple-count vectors** from 1,377 chain-labelled hits across the 6,006 maximal chains. Two further boundaries checked against every compatible seed placement gave:

| \(\lambda\) | \((p,q)\) | \(\nu\) | Exact LR coefficient |
|---|---:|---|---:|
| \((27,16,13,9,6,3,2,0)\) | \((1,14)\) | \((29,28,16,14,13,10,6,3)\) | 60 |
| \((13,12,9,7,5,3,2,0)\) | \((2,10)\) | \((23,14,12,10,9,7,5,3)\) | 63 |

**Unbounded exclusion.** Let \(x_{ri}\) count letter \(i\) in row \(r\) of the straight tableau of shape \((p+q,q,q)\). Besides nonnegativity and the prescribed row and letter totals, the exact tableau inequalities were
\[
\sum_{j\le i}x_{r+1,j}\le\sum_{j<i}x_{rj},\qquad
\sum_{s\le r}x_{s,i+1}\le\lambda_i-\lambda_{i+1}+\sum_{s<r}x_{si}.
\]
These enforce column strictness and LR dominance, respectively. Row counts do not fix a maximal chain, so a move can reach a tableau on another chain.

A fiber with at most three tableaux has a lexicographically least anchor with **no feasible decreasing move and at most two feasible increasing moves**. To reproduce the exclusion, take the 80 signed \(2\times2\) rectangle moves on the allowed cells of \(x\), then include their nonzero pairwise sums: 2,390 distinct displacements in total. Each preserves the boundary. Test feasibility by substituting \(x+\Delta\) into the same inequalities. After 322 refinements, just 890 of the 8,499 rigid Horn inequalities at margin at least two, together with 153 decreasing and 236 increasing move tests, already made the least-anchor conditions inconsistent. Horn feasibility and saturation supply an integral anchor, so the inconsistency forces a fourth tableau.
