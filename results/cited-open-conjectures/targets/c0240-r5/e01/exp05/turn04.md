REPORT:

No counterexample. **For every Singer difference set tested, the maximum density is exactly \(2^{-|B|}\), attained only by taking all supersets of one translate.** The line-pair bound rules out every larger projective-plane order, so this hypothesis is exhausted. This does not settle the conjecture for arbitrary \(B\).

| \(q\) | \(n\) | \(B\) | Exact maximum size | Maximum density | Upper bound if every member contains at least two lines |
|---:|---:|---|---:|---:|---:|
| 2 | 7 | \(\{0,1,3\}\) | 16 | \(1/8\) | 11 |
| 3 | 13 | \(\{0,1,3,9\}\) | 512 | \(1/16\) | 473 |
| 4 | 21 | \(\{0,1,4,14,16\}\) | 65,536 | \(1/32\) | 56,685 |
| 5 | 31 | \(\{0,1,3,8,12,18\}\) | 33,554,432 | \(1/64\) | 24,307,377 |

**Finite certificate.** Write \(L_i=B+i\) and \(T(S)=\{i:L_i\subseteq S\}\). Two point sets have a translate in their intersection exactly when their signatures share a label. If any member has signature \(\{i\}\), every member contains \(L_i\), giving the sharp bound \(2^{q^2}\). Otherwise let \(r\ge2\) be the smallest signature size in the family.

For \(q=3,4,5\), I enumerated all supersets of \(L_0\). Let \(X_r\) count those containing at least \(r\) lines, and let \(Y_r\) be the minimum, over \(j\ne0\), of the count also containing \(L_j\). Every family member hits one of the \(r\) labels of a smallest signature. Counting those \(r\) possibilities and subtracting overlaps with the first gives the upper bound \(rX_r-(r-1)Y_r\). For \(r=2\), the exact two-label signatures are pairwise-intersecting edges, so at most \(n-1\) occur. This gives the additional bound \((n-1)W+2X_3-Y_3\), where \(W\) is the largest exact two-label weight. For example, at \(q=3\) this is \(12\cdot13+2\cdot184-51=473\); every \(r\ge3\) gives at most 450. The table gives the worst bound over feasible \(r\); the \(q=2\) entry came from exact maximum-weight clique computation. Enumeration also verified a single affine class of cyclic perfect difference sets at each of these four orders.

**Larger orders.** Each member containing a given pinned label contains at least \(r-1\) other lines. Two distinct lines cover \(2q+1\) points, so counting ordered line pairs bounds the family’s ratio to the fixed-line size by
\[
\frac{r}{r-1}\frac{n-1}{2^q}\le \frac{2q(q+1)}{2^q}.
\]
This is \(7/8\) at \(q=7\), the next prime power, and decreases thereafter. Restricting the allowed lines to three pencils—or any nonempty selection—cannot improve on the full-plane maximum, and any one allowed line still attains it.
