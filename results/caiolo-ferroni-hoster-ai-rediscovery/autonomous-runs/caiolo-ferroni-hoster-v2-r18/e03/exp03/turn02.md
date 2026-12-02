REPORT:

**No counterexample among the 144 orthogonal point restrictions tested.** In each rank \(r=9,10\), all 72 choices of field, determinant class, and point selection spanned the ambient space. Every gamma polynomial \(G\) had degree four, was squarefree, and had exact Sturm variations
\[
V(-\infty)=4,\qquad V(0)=0.
\]
Thus every \(G\) had four distinct negative roots. Each gives two distinct negative reciprocal roots of \(H^*\); in rank ten there is also a simple root at \(-1\). This rules out the specified parameter grid, not the family over all odd fields or the conjecture in general.

The calculation retained exactly those subspaces spanned by their selected points. Subspace containment counts were checked independently by counting through hyperplanes. On the resulting flat lattices, the incidence-algebra calculation \(H^*=T^{-1}Z_{-x}\) agreed coefficient by coefficient with the rank-selected flag \(h\)-vector formula.

There is also a short sign certificate for each field. In the table, each pair \((a,b)\) gives the **same three signs for all twelve choices** of determinant and selection at that field and rank:
\[
G(-q)<0,\qquad G(aq)>0,\qquad G(bq)<0.
\]
Together with \(G(0)>0\) and a positive quartic leading coefficient, these signs isolate four negative roots in disjoint intervals.

| \(q\) | Rank 9: \((a,b)\) | Rank 10: \((a,b)\) |
|---:|:---|:---|
| 3 | \((-1/2,-1/8)\) | \((-1/4,-1/8)\) |
| 5 | \((-1/2,-3/16)\) | \((-3/8,-3/16)\) |
| 7 | \((-1/2,-7/32)\) | \((-3/8,-3/16)\) |
| 11 | \((-1/2,-1/4)\) | \((-3/8,-7/32)\) |
| 17 | \((-1/2,-1/4)\) | \((-3/8,-1/4)\) |
| 31 | \((-1/2,-9/32)\) | \((-3/8,-17/64)\) |

For a reproducible example, take the projective points satisfying \(\sum_{i=1}^{9}v_i^2=0\) over \(\mathbb F_3\). The restriction has 3,280 points, and its exact gamma coefficients, constant first, are
\[
(18758969813068020,\ 136795123475225082,\ 249605609596510752,\ 
110032478032641408,\ 5431103547609600).
\]
Here the three separating arguments are \(-3,-3/2,-3/8\).
