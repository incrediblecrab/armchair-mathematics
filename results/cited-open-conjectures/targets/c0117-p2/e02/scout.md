I know of **no pre-paper counterexample**. Three older constructions fit the proposed tests. The fixed-degree asymptotic gives a reason to expect a positive equal-split contribution, but it does not settle the sign of the full coefficient.

1. **Fixed even degree: Gessel’s determinant for the computation, Regev’s strip asymptotic for interpretation.** Write \(u_k(s)=\sum_{i\le k}P_{s,i}\). Gessel’s 1990 identity gives
   \[
   \sum_{s\ge0}u_k(s)\frac{t^{2s}}{(s!)^2}
   =\det[I_{a-b}(2t)]_{a,b=1}^{k}.
   \]
   Difference adjacent \(k\)’s to get the exact columns. The Catalan case \(P_{s,2}=C_s-1\) for \(s\ge1\) is a useful independent check. A CRT modulus product exceeding \(401!\) suffices to reconstruct the **individual counts**; reconstruct them before multiplying, since the same bound need not cover a convolution. Regev’s 1981 strip asymptotic gives \(u_k(s)\sim c_k k^{2s}s^{-(k^2-1)/2}\) for fixed \(k\). In the equal split the exponential factors cancel, while the power-law factors predict a positive relative margin of order \((n-m+1)/(mn)\). The leading asymptotic alone cannot certify a difference that small.

2. **Moving boundary: the hook-length formula gives the whole ray directly.** Set \(H_j(s)=P_{s,s-j}\). For \(s\ge2j\), the RSK shapes contributing to \(H_j(s)\) are exactly \((s-j,\mu)\) with \(\mu\vdash j\). Writing \(\ell=\ell(\mu)\), the Frame–Robinson–Thrall hook formula gives
   \[
   f^{(s-j,\mu)}
   =\frac{f^\mu}{j!}\,s^{\underline{j-\ell}}
     \prod_{a=1}^{\ell}(s-j+a-\mu_a),
   \]
   where the underline denotes a falling factorial. Thus \(H_j(s)=\sum_{\mu\vdash j}(f^{(s-j,\mu)})^2\) is an explicit polynomial of degree \(2j\) on the ray. In particular, the **full** difference at degree \(n+h\) is
   \[
   \sum_i\left(P_{m-1,i}H_{i+1-h}(n+1)-P_{m,i}H_{i-h}(n)\right),
   \]
   with \(H_j=0\) for \(j<0\). Every contributing deficit is at most \(r=m-h\), so for \(n\ge2r\) this supplies the polynomial for the forward-difference test without any later recurrence or interpolation.

3. **Bulk gaps: Young’s branching rule gives an independent exact insertion count.** If \(\lambda^+=(\lambda_1+1,\lambda_2,\ldots)\), then
   \[
   [x^k]E_s(x)=\sum_{\substack{\lambda\vdash s\\\lambda_1=k}}f^\lambda f^{\lambda^+}.
   \]
   Indeed, after inverting the permutation, inserting a new maximum is appending a new final entry of specified rank. Its RSK recording tableau grows by one cell; the LIS rises exactly when that cell is in the first row. There are \(f^\lambda\) recording tableaux before that step and \(f^{\lambda^+}\) choices of final insertion tableau. This gives a check on the **signed** quantity \(F_d-F_{d-1}\) independent of differencing Gessel counts. Baik–Deift–Johansson (1999) supports the choice \(g\asymp m^{2/3}\): the shift \(2\sqrt{m+g}-2\sqrt m\) is then of order \(m^{1/6}\), the LIS fluctuation scale. That limit law does not determine the sign of an individual coefficient.
