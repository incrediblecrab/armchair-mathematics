**I have no counterexample from the pre-paper literature I remember.** One part of the endpoint search can be ruled out exactly: \(k=n-1\) cannot fail at order \(2\) for any \(n\ge4\). For the three hypotheses, I would use these constructions:

1. **Shoulders: Gessel’s determinant and Desnanot–Jacobi condensation.** Gessel’s 1990 determinant counts permutations with LIS **at most** \(k\); subtracting adjacent determinants is essential. For the proposed Toda computation, the basis \(z^m/(m!)^2\) lets you work entirely with integers: multiplication uses convolution weights \(\binom mh^2\), and \(F\mapsto(zF')'\) shifts the coefficient sequence by one. There is also an independent order‑2 check: for \(a_k=P_{n,k}\), condensation gives
   \[
   (L^2a)_k=a_k\det(a_{k+i-j})_{0\le i,j\le2}.
   \]
   Thus a negative contiguous \(3\times3\) Toeplitz minor is an exact certificate using just five counts. The Baik–Deift–Johansson limit theorem (1999) motivates the shoulder window, but convergence of the distribution functions does not control the sign of this lattice minor.

2. **Far right: use exact ratios and a sharper stopping test.** The expected number \(\binom nk/k!\) bounds \(\Pr(\mathrm{LIS}\ge k)\) from above; it gives no curvature bound for \(\Pr(\mathrm{LIS}=k)\). For a positive, strictly log-concave row put \(R_k=a_k^2/(a_{k-1}a_{k+1})\), with endpoint ratios infinite. Direct substitution gives
   \[
   R_k(La)=\frac{(R_k-1)^2}{(1-1/R_{k-1})(1-1/R_{k+1})}\ge (R_k-1)^2.
   \]
   Consequently the proposed whole-row threshold \(3\) can be lowered to \(c=(3+\sqrt5)/2\): since \((c-1)^2=c\), reaching \(R_k\ge c\) everywhere certifies every later order.

3. **Fixed defect: Schensted’s correspondence and the Frame–Robinson–Thrall hook formula.** Interpolation is unnecessary. For \(\mu\vdash j\) of length \(\ell\) and \(n\ge2j\), the hook formula gives the polynomial directly:
   \[
   f^{(n-j,\mu)}
   =\frac{f^\mu}{j!}\,n^{\underline{j-\ell}}
     \prod_{i=1}^{\ell}(n-j-\mu_i+i).
   \]
   Squaring and summing gives \(B_j=P_{n,n-j}\), ready for the proposed Newton-difference or Sturm test. As an exact application, the shapes with defects \(1,2\) give \(B_1=(n-1)^2\) and \(2B_2=(B_1-n)^2+1\). Hence \(B_1^2-2B_2=n(2B_1-n)-1>0\) for \(n\ge4\). Using \(B_{-1}=0,\ B_0=1\) in the paper’s operator now gives
   \[
   (L^2B)_1=B_1^2(B_1^2-2B_2)+B_1B_3>0.
   \]
   This excludes the entire stated defect‑one, order‑two ray, but does not settle higher orders or the conjecture.
