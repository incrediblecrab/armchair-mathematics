REPORT:
**No counterexample occurs in this family.** For every \(k,n\ge1\), a base gives both a lattice and the target polynomial \(F_1F_n^k\) **if and only if at most one gap is interior**. Thus exactly
\[
2^k+k(n-1)2^{k-1}
\]
of the \((n+1)^k\) bases on \(z>0\) succeed. The base containing \(z=1,\ x_i=\tfrac12\) always works. In rank three the success fraction is \(4n/(n+1)^2\): it tends to zero without ever vanishing.

**Exact computation.** Among all 441 positive-side bases for \((k,n)=(2,20)\), 80 passed both tests and 361 failed both. For \((5,2)\), the split was 112 and 131. None of the ten tested parameter pairs had a base passing just one test. For a reproducible failure, take \((k,n)=(2,4)\) and \(g=(2,2)\). The rank coefficients were \((1,4,8,8,4,4,8,8,4,1)\), versus the target \((1,3,5,7,9,9,7,5,3,1)\). Number bits from zero in the order \(z,x_1-z,\ldots,x_1-4z,x_2-z,\ldots,x_2-4z\). Masks \(4\) and \(8\) had exactly two minimal common upper bounds, \(127\) and \(415\), so they had no join. This eliminates that base, not the arrangement.

**Why the classification holds.** Every transversal has determinant \(1\) in coordinate order \(z,x_1,\ldots,x_k\). A flat contained in two planes of one pencil is contained in \(z=0\), giving the singleton block; otherwise every pencil it meets in the localization contributes a singleton. The partition is therefore nice.

For gap \(g\), the positive-side distance to gap \(u\) is \(|u-g|\), giving \(A_g=F_g+F_{n-g}-1\). Its antipodal completion is \(A_g(t)+t^{n+1}A_g(t^{-1})=F_1F_n\). Endpoint factors are \(F_n\), so with at most one interior gap the full polynomial is \(F_1F_n^k\). For arbitrary gaps, the two sides have distances distributed as \(S=\sum_i|u_i-g_i|\) and \(kn+1-S\), with independent uniform \(u_i\). Subtracting the single-pencil variance identities gives the exact excess over target:
\[
\frac12\sum_{i<j}\delta_i\delta_j,\qquad
\delta_i=n-2\mathbb E|u_i-g_i|=\frac{2g_i(n-g_i)}{n+1}.
\]
It is positive exactly when two or more gaps are interior. The rank-three maximum is \(2\lfloor n^2/4\rfloor^2/(n+1)^2\sim n^2/8\).

For joins, each local pencil with \(h=\{z=0\}\) has two chains sharing bottom and top; global masks are precisely tuples agreeing on the \(h\) bit. At an endpoint, the \(h\)-absent masks form a chain, and \(\{h\}\) is available. Thus coordinatewise joins agree on \(h\) unless the sole interior pencil forces it on. In that case, joining each endpoint result with \(\{h\}\) gives the least compatible upper bound. Conversely, with two interior pencils, take the two single-step masks going left and right in the first. Every common upper bound requires \(h\), but in the second pencil it can use either of two disjoint private sides, and \(\{h\}\) alone is unavailable there. No least upper bound exists. This confirms the near-failure hypothesis while leaving the general existence question unresolved.
