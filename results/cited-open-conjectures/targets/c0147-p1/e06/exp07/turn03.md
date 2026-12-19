REPORT:

No counterexample was found. All 15 normalized Schur coefficients computed in full had contiguous support, were weakly increasing to the midpoint, and were reciprocal. Across them, **3,597 coefficients of powers of \(q\) were positive; none were negative**. Removing \(q^S\prod_{j=1}^p[k-j]_q\) preserved all three properties in every case.

For \(\lambda=(3^{2r})\), the exact support intervals of \(N=[s_\lambda]J_\mu(x;q,q^k)/(1-q)^{6r}\) were:

| \(r\) | \(\mu=(3r+1,2r,r-1)\), at \(k=r+1,r+2\) | \(\mu=(3r-1,2r+1,r)\), at \(k=r,r+1,r+2\) |
|---|---|---|
| 3 | \([15,140]\), \([15,168]\) | \([13,114]\), \([13,145]\), \([13,176]\) |
| 4 | \([29,246]\), \([29,284]\) | \([25,212]\), \([25,253]\), \([25,294]\) |
| 5 | \([48,381]\), \([48,429]\) | \([43,338]\), \([43,389]\), \([43,440]\) |

Every endpoint coefficient was \(1\), except for \(\mu=(8,7,3)\) at \(k=4,5\), where it was \(2\). The computation used three-variable triangular elimination on \(s_\lambda[(1+\cdots+q^{k-1})Y]\), with the horizontal-strip weights of Eq. (22) of the second paper. Multiplication by \(\prod_{c\in\mu}(1-q^{a(c)+1+k l(c)})\) recovers the integral Schur numerator by Cauchy duality.

**For the second source, the entire range \(d<S+2k\) is nonnegative for every positive \(k\) at each of \(r=3,4,5\).** The first terms of \((G_0,G_1)\) were respectively \((2q^{10},-q^7)\), \((q^{19},-4q^{17})\), and \((q^{33},-q^{29})\). Thus the first-order layer really does subtract. For example, at \((r,k,d)=(3,8,18)\), the constant layer contributes \(84{,}440\), the linear layer contributes \(-1\), and higher layers cannot contribute: the exact normalized coefficient is **\(84{,}439\)**.

For the all-\(k\) check, the two layers were recovered by substituting \(t=q^{1+\sum_c a(c)}\) in the numerator, separating its first two exponent blocks, and dividing out the forced factors modulo \(t^2\). Put \(m=6r-p\) and \(A_i(u)=[q^u]G_i/(1-q)^m\). At stripped degree \(k+j\), \(0\le j<k\), the coefficient is \(A_0(k+j)+A_1(j)\). Since \(G_0\) is nonnegative, \(A_0\) is nondecreasing, so it suffices to take the smallest admissible \(k=\max(r,j+1)\); \(k<r\) gives a forced zero. For \(r=3,4,5\), this lower bound was nonnegative up to \(j=30,66,115\), respectively. From the next index onward it is a polynomial of degree at most \(m-1\), and its forward differences of every order \(0,\ldots,m-1\) at that index were strictly positive.

The forced-root hypothesis therefore **rules out** the proposed first-order window as a source of counterexamples for these three sizes. The evidence favors Haglund’s conjecture but does not settle higher layers for arbitrary \(k\), or the conjecture in general.
