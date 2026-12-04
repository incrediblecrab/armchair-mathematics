**The supplied Lean results establish \(\kappa=0\).** A positive constant is known unconditionally in the literature: Pratt, Robles, Zaharescu and Zeindler report a lower bound exceeding **\(0.4075\) for simple zeros on the critical line**. Their \(5/12\) bound is for zeros on the line without the simplicity requirement. Earlier simple-on-line bounds include more than \(0.40\) by Conrey and more than \(0.405\) by Bui, Conrey and Young. I do not have a Lean proof of any of these positive bounds.

With the definitions unchanged and the supplied verified `density_of_nonpos` lemma, the formal result is:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)
```

**1. Denominator: the single-circle argument works.** The classical benchmark is the Riemann–von Mangoldt formula, with leading term \(T\log T/(2\pi)\); Titchmarsh’s *The Theory of the Riemann Zeta-Function* is a standard source. For the weaker proposed bound, Riemann’s theta-integral representation and the maximum-modulus principle suffice. With \(X(z)=2\xi(1/2+z)\), divide out the finite product of the paired factors \(z^2-a^2\), repeated with multiplicity. The quotient is entire, and \(X(1/2)=1\). Comparing its value there with its maximum on \(|z|=3R\) gives exactly
\[
1\le \max_{|z|=3R}|X(z)|
       \left(\frac{R^2+1/4}{8R^2}\right)^{N(T)}.
\]
There is a useful formalization shortcut: **Stirling’s formula is unnecessary.** In the theta integral over \(x\ge1\), the theta tail is \(O(e^{-\pi x})\), and both Mellin powers are bounded by \(x^{1/4+3R/2}\). Round the exponent up to \(n\), bound the integral by \(\int_0^\infty e^{-x}x^n\,dx=n!\), and use \(n!\le n^n\). The polynomial prefactor in \(\xi\) costs only \(O(\log R)\) after taking logs. This gives the proposed limiting upper coefficient \(3/(2\log 8)<3/4\), but no numerator estimate.

**2. Mollifier: this is Selberg’s quadratic-form diagonalization.** The relevant construction is the change of variables in the Selberg upper-bound sieve. The shifted identity follows from \(\sum_{d\mid g}J_w(d)=g^w\); no Euler product or limiting argument is involved. At zero shifts,
\[
1=x_1=\sum_{d\le H}\mu(d)Y_d(0),\qquad
Q_0=\sum_{d\le H}\varphi(d)Y_d(0)^2 .
\]
Weighted Cauchy–Schwarz gives \(Q_0\ge1/G\). Inverting over multiples gives an explicit equality witness, including the normalization at \(h=1\):
\[
x_h=\frac hG\sum_{\ell\le H/h}
             \frac{\mu(\ell)\mu(h\ell)}{\varphi(h\ell)}.
\]
For the **differentiated** test, one can stay in the same finite basis. Holding this witness fixed, the identity \(\log n=\sum_{m\mid n}\Lambda(m)\) gives
\[
-Y'_d(0)=(\log d)Y_d(0)+\sum_{m\le H/d}\Lambda(m)Y_{dm}(0).
\]
Thus the logarithmic weights can be evaluated on the attaining vector without differentiating an optimizer. What remains is an asymptotic for the resulting sums and their connection to the actual shifted zeta moment; unshifted optimality proves neither.

**3. Off-diagonal: test the paired gamma ratio first.** Relevant precedents are the smoothed approximate functional equation and the short-mollifier twisted second moment; Young’s *A short proof of Levinson’s theorem* is a useful reference for the shifted-moment approach. For \(q>r\), the elementary bound \(\log(q/r)\ge\log(1+1/\sqrt{qr})\) gives the claimed frequency gap. If \(|A|\le M\) throughout the rectangle, shifting in the direction \(\operatorname{sgn}(\log(q/r))\,iH\) bounds the integral by
\[
O\!\left(MH\left[e^{-H|\log(q/r)|}+e^{-T^2/(4H^2)}\right]\right).
\]
The two terms are respectively the shifted horizontal edge and the two vertical edges.

For the usual paired gamma ratios, the key tool is **uniform Stirling in a sector**, retaining the phases before taking absolute values. For \(z_\pm=(O(1)\pm it)/2\), the leading factor in the paired ratio is \(\exp((w/2)(\log z_++\log z_-))\). The sum of the arguments is \(O((H+1)/T)\), so its contribution to the modulus is bounded even for \(|\Im w|\le(\log T)^2\). Bounding the ratios separately loses this cancellation. This checks the mechanism for the paired factor, not for an unspecified full weight: the dual prefactor, truncation tails, and any nonholomorphic height cutoff still need separate treatment. Even a successful off-diagonal estimate must be combined with the shifted diagonal and a **simple-zero** Levinson inequality before the supplied numerical moment margin yields a positive Lean constant.
