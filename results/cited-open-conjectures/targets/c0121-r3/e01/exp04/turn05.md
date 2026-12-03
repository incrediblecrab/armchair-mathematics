REPORT:

**Conjecture 1.1(2) is false for both properties.** In type \(A_7\), take \(M=p_{18}^{19}p_{36}\), so \((r,s,t)=(19,0,1)\). In the proposed seed
\[
(a,b,c,d,e,f,h)=(p_{02},p_{24},p_{04},p_{57},p_{79},p_{59},p_{05}),
\]
its exact \(h\)-slice is
\[
[a^{-10}b^6c^{-7}d^2e^{-19}f^6]M
=157966380\,h^{-10}(120+116h+119h^2).
\]
At \(q=-9\), log-concavity fails because \(116^2=13456<14280=120\cdot119\). The same slice fails unimodality because \(120>116<119\).

**Exact coefficient certificate.** Clear the denominators by setting \(U=hacef\,p_{18}\) and \(V=hbcdf\,p_{36}\). The requested exponent \(e^{-19}\) selects the constant term in \(e\) of the polynomial \(U^{19}V\). Ptolemy’s relation with boundary edges \(1\) gives
\[
U|_{e=0}=(d+f)(acf+a+bh+ch),\qquad
V|_{e=0}=(a+c)cdf+(a+c+bh)(d+fh).
\]
By binomial and multinomial expansion,
\[
[a^9b^7c^{13}d^3f^{26}](U|_{e=0})^{19}(V|_{e=0})
=157966380\,h^{10}(120+116h+119h^2).
\]
Dividing by the cleared \(h^{20}\) gives the displayed Laurent slice.

In the comparison triangulation \(\{13,16,17,18,19,35,36\}\) of the same decagon, **the same \(M\)** is a single monomial. Every nonzero coordinate slice there is a singleton, hence both log-concave and unimodal. This gives a negative answer to Question 8.2.

The exhaustive search found no failure at total power \(N\le12\). The failures are not isolated: among 2,118,480 slices in the restricted \(s=0,t=1\) scan through \(r=64\), 730,629 failed log-concavity and 87,581 had a strict valley.
