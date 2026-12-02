REPORT:

**No counterexample in 12,240 parameter choices.** Every tested dual Chow polynomial had degree \(r-1\) and exactly \(r-1\) distinct, strictly negative zeros. The grid covered every rank \(6\le r\le20\), both determinant classes, all three normal classes, and all eight hyperplane masks over
\[
q\in\{3,5,7,9,11,13,17,19,23,25,27,29,31,37,101,1009,65537\}.
\]

I computed \(H^*=B^{-1}D\), with \(B_{st}=(-1)^d(1+x+\cdots+x^d)\) and \(D_{st}=(-x)^d\) at rank distance \(d\). The hyperplane walks included nonflats; only after counting subspace incidences did I filter for subspaces spanned by retained points. At \((r,q)=(6,3)\), direct ungrouped enumeration agreed with the orbit calculation on **both the flat counts by rank and every polynomial coefficient** for all 48 choices. For example, with \(Q=\sum_{i=1}^6 x_i^2\), \(w=(1,1,1,0,0,0)\), and only the nonzero-square class retained inside \(w^\perp\), the flat counts were \((1,126,4515,28280,11011,364,1)\) and the ascending coefficients were \((1708965,16586247,45651612,45651612,16586247,1708965)\).

**Exact root certificate at the priority target:** for all 48 choices at \((14,31)\), \(H^*(-s)\) alternates sign at the same ordered separators
\[
0,\ \tfrac12,\ \tfrac7{10},\ \tfrac{73}{100},\ \tfrac45,\ \tfrac9{10},\
\tfrac{23}{25},\ \tfrac{101}{100},\ \tfrac{11}{10},\ \tfrac65,\
\tfrac{13}{10},\ \tfrac75,\ 2,\ +\infty .
\]
That certifies 13 distinct negative zeros for each degree-13 polynomial. Across the rest of the grid, rational separators were likewise certified by integer sign evaluations; no conclusion relied on floating-point root counts.

**The perturbation looks unpromising at the target.** At \((14,31)\), the minimum ratio of consecutive root magnitudes was in \([1.042014021,1.042014022]\) for the unmodified quadrics, versus \([1.042033647,1.042033648]\) over all noncontrol masks: even the closest perturbed pair was **farther apart**. At rank 14 the perturbation did narrow the gap for \(q=3,5\), but produced no collision. This rules out the tested grid, not the entire family or Conjecture 7.3.
