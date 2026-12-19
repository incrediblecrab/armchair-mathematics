REPORT:

The proposed right-tail failure is ruled out. For every integer \(n\ge32\), every \(4\le d\le12\), and every \(1\le r\le4\), the entry \(Q_{r,d}(n)=(L^rP_n)_{n-d}\) is **strictly positive**. This excludes the entire hypothesized family but does not settle Conjecture 1.2.

I computed \(P_{n,n-e}\) for \(0\le e\le16\) by summing squared hook-length dimensions over shapes \((n-e,\mu)\), \(\mu\vdash e\), then applied \(L\) exactly. For each of the 36 target polynomials, with degree bound \(D=2^{r+1}d\), I computed every forward difference \(\Delta^jQ_{r,d}(32)\) for \(0\le j\le D\). **All 4,356 were positive**: 297, 585, 1,161, and 2,313 for \(r=1,2,3,4\), respectively. The smallest was \(\Delta^{16}Q_{1,4}(32)=7{,}264{,}857{,}600\).

No shift of the base was needed. For every integer \(t\ge0\), Newton’s formula gives \(Q_{r,d}(32+t)=\sum_{j=0}^{D}\binom tj\Delta^jQ_{r,d}(32)\). Its constant term is positive and every other summand is nonnegative, so the certificate covers all \(n\ge32\), not just the sampled values.
