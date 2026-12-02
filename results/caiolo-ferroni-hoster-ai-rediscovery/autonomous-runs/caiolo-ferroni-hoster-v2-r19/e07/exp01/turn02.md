REPORT:

**No counterexample.** All \(2\cdot17^2=578\) Vámos–spike profiles and all \(17^4=83{,}521\) ordered spike–spike profiles have only simple, strictly negative dual Chow zeros. Concentrating relaxations on one side of the port changes the polynomial, but cannot cause a root collision in either family. This supports Conjecture 7.3 without settling it.

**Exact certificate.** I computed \(H^*=Q^{-1}R\) on the flats, with \(Q_j=(-1)^j(1+x+\cdots+x^j)\) and \(R_j=(-x)^j\), then extracted \(\Gamma\) from \(H^*(x)=(1+x)^{r-1}\Gamma(x/(1+x)^2)\). The table gives common separators and the minimum signed evaluation over the profile corners. At the \(i\)-th cut \(-a/b\), the reported integer is the minimum of \((-1)^i b^{\deg\Gamma}\Gamma(-a/b)\), starting at \(i=1\). The first and last entries are the minimum constant and leading coefficients.

| Family | Cuts, from \(0\) toward \(-\infty\) | Exact signed minima, including endpoints |
|---|---|---|
| Vámos port A, rank 9 | \(-1/16,-1/3,-3\) | \(3882,\ 415280495,\ 17346751,\ 213816081,\ 3839857\) |
| Vámos port C, rank 9 | \(-1/16,-1/3,-3\) | \(3818,\ 413487215,\ 16912801,\ 207935431,\ 3719617\) |
| Two spikes, rank 11 | \(-1/64,-1/31,-1/6,-23/32\) | \(19929,\ 88677612534934,\ 63735143225,\ 291714050,\ 20437245934918,\ 438736022\) |

**Why the corners suffice.** A subset chain meets at most one projected circuit-hyperplane per spike: two distinct odd-shift transversals differ on at least two legs, so their projections after removing the port are incomparable. Flag counts are linear combinations of subset-chain rank tests. Indeed, for prescribed increasing ranks \(s_i\), sum over \(X_i\subseteq Y_i\subseteq X_{i+1}\) with \(r(X_i)=r(Y_i)=s_i\), weighting by \(\prod_i(-1)^{|Y_i-X_i|}\) and taking \(X_{k+1}=E\). Summing out the \(Y_i\) enforces flatness from the top down. Thus each chain term depends on at most one relaxation indicator per spike. Port-preserving symmetry makes the coefficients equal within the containing and avoiding classes, so \(\Gamma\) is affine in each spike’s pair \((u,v)\) separately.

The asymmetry is measurable: the Vámos constant coefficients are \(3882+18u+30v\) at port A and \(3818+17u+30v\) at port C. Nevertheless, every signed minimum above is strictly positive, and corner interpolation preserves those signs. Hence each quartic or quintic has one root in each of four or five disjoint negative intervals, respectively. Each such root lifts to two distinct negative reciprocal zeros of \(H^*\), accounting for its full degree.
