REPORT:
**The circumference-5 construction gives no counterexample at \((5,8)\).** All 35 sector profiles admit placements with no eight points in a unit arc, but none can avoid a blue ordered \(\mathrm{AP}_8\). This rules out the metric construction, not Conjecture 4.13.

If eight points lie in a unit arc, they form a blue clique, even if the arc crosses the order cut. Otherwise, write the integer-scaled coordinates as \(x_{i+32}=x_i+165\), with blue threshold 33. Every seven-step gap is at least 34. Four such gaps take us from \(i+4\) to \(i+32\), so
\[
x_{i+4}-x_i\le 165-4\cdot34=29<33.
\]
Thus every pair at cyclic index distance at most four is blue. Exact counting found **nine** ordered \(\mathrm{AP}_8\) copies using only these 128 edges. One certificate is the increasing tuple \((1,2,27,28,29,30,31,32)\): its left-first traversal is \((1,32,2,31,27,30,28,29)\), with cyclic index distances \((1,2,3,4,3,2,1)\).

Red \(\mathrm{MC}_5\) avoidance does hold: its five clockwise gaps would each exceed 33 but must sum to 165. The obstruction is the forced blue path.
