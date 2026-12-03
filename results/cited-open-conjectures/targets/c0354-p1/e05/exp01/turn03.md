REPORT:

**Neither threshold is feasible.** For \((p,q)=(2,3)\), the unrestricted maximum is **650 on 13 points** and **1300 on 14 points**, giving \(w(n,2,3)=325/4096\) in both cases. This rules out the simultaneous multi-rank trade at these parameters, without assuming orbit symmetry. It does not settle the conjecture for other parameters.

| \(n\) | Target | Surviving membership variables | Conflict edges | Cliques in verified partition |
|---:|---:|---:|---:|---:|
| 13 | \(\ge651\) | 1,471 | 367,654 | 650 |
| 14 | \(\ge1301\) | 2,942 | 1,244,321 | 1,300 |

**Checkable upper-bound certificate.** By shifting, it suffices to bound left-shifted families. For masks \(A,B\) of ranks \(2\) through \(n-3\), put \(a_i=|A\cap[i]|\), \(b_i=|B\cap[i]|\), and \(h=\max(2,|A|+|B|-n+3)\). Mark a conflict exactly when
\[
\max_{0\le i\le n}(a_i+b_i-i)<h.
\]
Indeed, the earliest bad partner of rank \(|B|\) takes the \(|B|\) smallest points from \(A^c\) together with the first \(h-1\) points of \(A\), taking the union before selection. It lies componentwise at or to the left of \(B\) exactly under the displayed condition. Thus conflicting masks cannot coexist. Discard masks conflicting with themselves.

To regenerate the partitions, encode point \(i\) by bit \(i-1\). Order surviving masks by increasing `(degree, mask)` for \(n=13\), and by increasing `(number of neighbors in the product below, degree, mask)` for \(n=14\). Start an empty clique and scan the remaining masks in order, taking each mask that conflicts with every mask already taken. Remove that clique and repeat. Every clique was checked pairwise, and every surviving mask occurred exactly once. A family can therefore take at most one mask per clique. Both upper bounds hold without branching.

**Attainment and benchmark.** Take all sets containing at least three of the first four points and at most three of the last nine; point 5 is free when \(n=14\). Direct pair checks gave minimum intersection **2** and maximum union **10** and **11**, respectively. The Katona product counts over *every* split, in order \(m=2,\ldots,n-3\), were:

- \(n=13:\quad 562,520,\mathbf{650},580,638,528,558,372,386.\)
- \(n=14:\quad 1124,1124,\mathbf{1300},\mathbf{1300},1276,1276,1116,1116,772,772.\)
