REPORT:

**No counterexample.** Independent-set blow-ups of cycles with pendant paths satisfy the stronger inequality \(R\ge\mathrm{rad}\), even when several paths attach at the same cycle vertex. This rules out the proposed family, not a counterexample among general graphs.

**Exact symmetric minimum.** For \(C_{6s}\) with length-\(t\) tails at \(0,2s,4s\), \(t\ge s+2\), the minimum over all bag sizes occurs uniquely at all ones. The radius is \(2s+t\); the edge degree-products \(2,4,6\) have multiplicities \(3,6s+3t-12,9\), respectively. Thus the minimum margin is
\[
R-(\mathrm{rad}-1)=s+\frac t2-5+\frac32(\sqrt2+\sqrt6).
\]
It increases with both parameters. Its smallest value is \(\frac32(\sqrt2+\sqrt6)-\frac52>0\), at \((s,t)=(1,3)\), where all \(32{,}768\) binary bag assignments were checked exactly. Across all \(21{,}844\) periodic words of lengths \(p=1,\ldots,7\) over \(\{1,2,7,64\}\), only the all-one word at each length had repeat cost \(p/2\); every other word cost strictly more.

**Why the trend persists.** For a quotient of maximum degree three, minimize the folded radical sum on the real box from all ones to the proposed bag sizes. If a minimizer has a nonunit bag, choose one minimizing \(D_x/b_x\) and write \(B=b_x\). Comparison with a largest bag gives \(D_x\le3B\), hence \(b_zD_x/D_z\le3B\) for every \(z\). Differentiating in \(b_x\) gives a positive weighted sum over \(y\sim x\) of brackets
\[
B+\sum_{\substack{z\sim y\\z\ne x}}\left(2b_z-b_z\sqrt{D_x/D_z}\right).
\]
Each summand is at least \(2b_z-\sqrt{3Bb_z}\ge-3B/8\). There are at most two, so each bracket is at least \(B/4>0\). Decreasing \(b_x\) contradicts minimality.

For \(a\ge1\) paths at distinct roots, let \(n,r\) be the unit quotient’s order and radius. Counting degree changes on the cycle and tails gives
\[
n-2R=\sum_{uv\in E}(d_u^{-1/2}-d_v^{-1/2})^2
\le aA,\qquad A=2(1/\sqrt2-1/\sqrt3)^2+(1-1/\sqrt3)^2.
\]
Deleting all tips gives \(2(r-1)\le n-a\); cutting a cycle edge not incident to one chosen root gives a branching spanning tree, hence \(2r\le n-1\). Together these yield \(R-r\ge[\max(1,a-2)-aA]/2\ge\sqrt3+\sqrt6-4>0\). A bare unit cycle has \(R=n/2\ge r\).

Repeated roots do not reverse the result. Removing a tip bag of size \(L\) lowers \(R\) by at least \(\sqrt B(\sqrt{S+L}-\sqrt S)>0\), where \(B\) is its parent bag size and \(S\) the parent’s remaining degree. Keep one longest path per root. If this lowers the quotient radius, a pruned center must lie on a kept path whose second-longest sibling extends farther from their root than any vertex outside that root’s paths. The two longest sibling lengths \(u\ge v\ge2\) then certify the original radius \(\lceil(u+v)/2\rceil\) by their tip distance and midpoint. Keep only those two paths. The derivative brackets above are still positive: at least \(B/2\) away from the degree-four root and \(B/4\) there, since all its neighbors have quotient degree at least two. For cycle length \(c\), the unit edge sum is \((c+u+v-6)/2+2\sqrt2\), exceeding the original radius by at least \(2\sqrt2-2\).

Finally, distinct-bag distances are unchanged and same-bag distances are two. The only possible radius increase under blow-up is therefore \(1\to2\). The exact check through order four found none; at order \(N\ge5\), the paper’s bound \(R\ge\sqrt{N-1}\ge2\) covers that exception.
