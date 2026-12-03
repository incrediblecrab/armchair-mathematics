REPORT:

**No counterexample exists in the proposed family.** The exact search certified \(R>\lambda_2+1\) for all 1,056,927 retained parameter tuples with \(p\le q\le48\), and for all 26,565 tuples on the larger grid. A spectral certificate also rules out a violation at *any* parameter size in this family. It does not settle the conjecture for other graphs.

Let \(T=\sum_{i=3}^n\lambda_i^2\). It suffices to prove \(T\ge2\lambda_2+1\), because then
\[
2m=\lambda_1^2+\lambda_2^2+T
\ge\lambda_1^2+(\lambda_2+1)^2
\ge2\lambda_1(\lambda_2+1),
\]
and the paper gives \(R\ge m/\lambda_1\). The sign-support bound gives \(2\lambda_2+1\le 2\lfloor n/2\rfloor-1\le n-1\). All retained graphs are noncomplete, so \(\lambda_2\ge0\) and every negative eigenvalue contributes to \(T\).

- **Repeated rectangles (\(r\ge2\)).** The cross-edge matrix has \(r\) positive eigenvalues. Adding the two rank-one all-ones clique blocks gives \(A+I\), so at least \(n-r-2\) adjacency eigenvalues are at most \(-1\). Among them are \(r-1\) eigenvalues \(-1-\sqrt{ab}\): take the negative mode on each rectangle and combine the modes with coefficients summing to zero, so both clique blocks annihilate the combination. Consequently \(T\ge n-r-2+3(r-1)=n+2r-5\ge n-1\).
- **Single rectangle.** With \(c\) nonempty cells, within-cell differences give \(n-c\) eigenvalues \(-1\). If \(c\le3\), an induced \(P_3\) gives a separate eigenvalue \(\lambda_n\le-\sqrt2\), hence \(T\ge n-3+2=n-1\). If \(c=4\) and \(ab\ge2\), select one vertex from each cell and a second vertex from a marked cell of size at least two. They induce a \(P_4\) with one middle vertex duplicated as an adjacent twin. In path order, with the duplicate third cell, \((1,-2,1,1,-1)\) has adjacency Rayleigh quotient \(-14/8=-7/4\). Thus \(T\ge n-4+49/16=n-1+1/16\).
- **Remaining unequal single bridges** (\(a=b=r=1,\ 2\le p<q\)). The four cells and induced \(P_3\) give \(T\ge n-2\). For \(q=p+1\), this suffices by the odd-order sign-support bound. For \(q\ge p+2\), restrict \(A+I\) to vectors summing to zero on \(K_q\). Writing \(X,Y\) for their norms on the two cliques, the quadratic form is at most \(pX^2+2XY\le(p+\tfrac12)(X^2+Y^2)\); the slack is \((X-2Y)^2/2+(p-\tfrac32)Y^2\). Min–max gives \(\lambda_2+1\le p+\tfrac12\), so \(2\lambda_2+1\le2p\le n-2\).

The near misses have a clear trend. For \(p=q=k\) and fixed \(r,a,b\), expansion of the quartic and the exact edge sum gives
\[
R-\lambda_2-1=\frac{rab}{k}-\frac{5rab(a+b)}{8k^2}+O(k^{-3}).
\]
Sparse fixed cuts therefore approach equality from above. In contrast, with \(r,a\) fixed and \(b/k\to\beta\in(0,1/r]\), the limiting gap is at least \(3ra\beta/8>0\). Making one side of the rectangle proportional to the clique size moves the family away from equality.
