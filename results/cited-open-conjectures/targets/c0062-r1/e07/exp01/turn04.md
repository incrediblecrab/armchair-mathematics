REPORT:

**No counterexample exists for \(|\lambda|\le 10\).** For all 1,581 strictly dominated pairs \(\mu<\lambda\) in that range, the chamber test certified \([t^d]A(\lambda,\mu;k)\ge 0\) for every integer \(k\ge 1\) and \(d\ge 0\), including the boundaries \(d=hk\). The diagonal coefficient is \(\prod_{x\in\lambda}[k\,\mathrm{arm}(x)+\mathrm{leg}(x)+1]_t\), and coefficients outside dominance vanish by triangularity.

I computed the unnormalized numerators \(B(q,t)=\sum b_{ij}q^it^j\) by vertical-strip Pieri recursion. For \(1\le k\le L=\deg_t B\), exact division by \((1-t)^{|\lambda|}\) gave **39,136 polynomials** with 5,315,572 positive coefficients and no negative ones. For \(k>L\), the activated sum
\[
\sum_{ki+j\le d} b_{ij}\binom{|\lambda|-1+d-ki-j}{|\lambda|-1}
\]
is polynomial of total degree at most \(|\lambda|-1\) on each specified chamber. **All 7,253,740 Newton coefficients were nonnegative.** Of the 659,231 chambers, 409,877 had a positive constant Newton coefficient and hence were positive everywhere; the remaining 249,354 were identically zero. The fully activated tail vanished identically for every pair. No subdivision was needed.

For a reproducible boundary certificate, take \(\lambda=(4,3,2,1)\), \(\mu=(3,2,2,2,1)\). Here \(L=26\). For every \(k\ge27\), writing \(w=k-27\),
\[
[t^{5k}]A(\lambda,\mu;k)
=7{,}196{,}277+1{,}015{,}073\binom w1
+103{,}060\binom w2+6{,}705\binom w3+210\binom w4.
\]
At \(k=1009\), direct evaluation of the activated sum gives the same value, \(9{,}192{,}832{,}841{,}873\). The evidence favors Conjecture 1.5: the chamber method settles every parameter and degree in the tested size range, but does not settle larger partitions.
