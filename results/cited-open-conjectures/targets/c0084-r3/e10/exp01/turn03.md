REPORT:

**The statement is false as posed for Kac–Moody Weyl groups.** In affine \(\widetilde A_3\), take \(J=\{s_1,s_2\}\), \(a=2\), and the windows
\[
x=[3,2,1,4],\qquad w=[6,4,-9,9],\qquad z=[3,0,1,6].
\]
Both \(x\) and \(w\) are \(J\)-maximal: their first three entries strictly decrease. The witness \(z\) is obtained from \(x\) by periodically swapping positions \(2\) and \(4+4k=0\), so \(k=-1\). It satisfies \(x\lessdot z\le w\). The top has length \(14\), and **\(d_w(x)=14\), \(d_w(z)=15\), but every eligible neighbor has degree \(14\)**.

The last four rows are the **complete list** of \(J\)-maximal upward reflection neighbors of \(x\) in \(I_w\). The count vector splits the full degree by the residue pair \(12,13,14,23,24,34\) of the right reflection, before any maximality filtering.

| Role | Window \(u\) | \(\ell(u)\) | Reflection counts | \(d_w(u)\) |
|---|---|---:|---|---:|
| Bottom | \([3,2,1,4]\) | 3 | \(2,2,2,3,2,3\) | 14 |
| Witness | \([3,0,1,6]\) | 4 | \(2,2,2,3,3,3\) | 15 |
| Eligible | \([3,2,0,5]\) | 4 | \(2,2,2,3,2,3\) | 14 |
| Eligible | \([4,2,1,3]\) | 4 | \(2,2,2,3,2,3\) | 14 |
| Eligible | \([5,2,-1,4]\) | 6 | \(2,2,2,3,2,3\) | 14 |
| Eligible | \([3,2,-4,9]\) | 10 | \(2,3,1,4,1,3\) | 14 |

**Independent certificate check.** Reduced-word deletion and the affine rank criterion gave the same result. To reproduce the table, for each \(i<j\) replace \((u_i,u_j)\) by \((u_j+4k,u_i-4k)\), giving \(v\). Discard windows with an entry above \(9=\max(w)\), as these fail the rank test at \((p,q)=(4,10)\). For the rest, test \(r_v(p,q)\le r_w(p,q)\) using
\[
r_v(p,q)=\sum_{h=1}^4\max\!\left(0,1+\left\lfloor
\frac{v_h-4\mathbf1_{h>p}-q}{4}\right\rfloor\right),
\qquad 1\le p\le4,\quad -21\le q\le9 .
\]
This range is exhaustive: periodicity handles other \(p\); the window sum \(10\) bounds every retained entry below by \(-17\), so below \(q=-21\) both ranks increase by one per step. At \(x\) there are exactly \(14-3=11\) upward neighbors before filtering. The only two of positive defect are the blocked swaps \(k=-1,0\) on residue pair \(24\); neither is maximal.

Across all nine proposed bottoms and all \(1{,}736\) maximal tops of length at most \(26\), **48** zero-bottom pairs had a positive blocked-string image. Of these, **14** had no positive maximal neighbor, 22 had one, and 12 had two. This counterexample does not concern the affine Grassmannian result, Corollary 1.6: here \(J\) omits two nodes, not one.
