REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** I obtained a depth-independent coefficient bound for the cyclic quintic: if \(Q(t)=t+\tfrac98t(1-t^2)^2\), \(H=Q^{\circ k}\), and \(d=5^k\), then every degree-\(d\) Bernstein coefficient of \(H(t/2)\) satisfies
\[
|b_j|\le \sqrt{2\pi}.
\]
The shrinkage occurs **only once**, regardless of depth. The bound also holds for arbitrary mixed compositions of the cyclic quintic and odd majorities. The all-depth polynomial estimate compiled in Lean; the coefficient extraction below is a paper proof. I also found a Boolean quadratic showing exactly why the polynomial estimate cannot be imposed on every gate.

**The all-depth estimate.** For \(z\in\mathbb C\), put
\[
a(z)=\frac{|1+z|+|1-z|}{2},\qquad
\Phi(z)=2a(z)^2-1=|z|^2+|1-z^2|.
\]
The key inequality for the cyclic quintic is
\[
\Phi(Q(z))\le \Phi(z)^5. \tag{1}
\]
To interpret the Lean certificate, write \(z=x+iy\), \(u=a(z)^2-1\), and \(b=(|1+z|-|1-z|)/2\). Subtracting and adding the squared focal distances gives
\[
x=a(z)b,\qquad y^2=u(1-b^2),\qquad |b|\le1.
\]
Thus `bernFits (x,y) u` holds with \(s=b^2\). Conversely, if \(x^2=(1+u)s\), \(y^2=u(1-s)\), \(0\le s\le1\), \(u\ge0\), then \(|1\pm z|=\sqrt{1+u}\pm x/\sqrt{1+u}\), so \(\Phi(z)=1+2u\).

The Turn 5 Lean block proves that \(Q(z)\) fits a parameter \(w\) with \(1+2w\le(1+2u)^5\), which is (1). Its algebraic certificate splits \(s\in[0,1]\) at \(1/2\); after homogenizing each half, `ring_nf` and `positivity` prove the required polynomial inequalities. The dependency-complete Lean text is the Turn 5 block, which exited successfully. Its final compiled lemma was:

```lean
private theorem bern_circle (n : ℕ) {p : ℝ × ℝ} {a b ρ : ℝ}
    (ha : 1 ≤ a^2) (hb : b^2 ≤ 1) (hr : ρ*a = 1)
    (hp : (p.1+1)^2+p.2^2 = (a+b)^2)
    (hm : (p.1-1)^2+p.2^2 = (a-b)^2) :
    let q := bernQPair^[n] (p.1/2,p.2/2)
    (ρ^2)^(5^n) * (q.1^2+q.2^2) ≤ ((1+ρ^2)/2)^(5^n) := by
  have h := bern_envelope n (sub_nonneg.mpr ha) (bern_focal hp hm hb)
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (ρ^2)^(5^n) by positivity)
  have he : ρ^2 * (1+(a^2-1)/2) = (1+ρ^2)/2 := by
    nlinarith only [congrArg (fun t : ℝ => t^2) hr]
  simpa only [← mul_pow, he] using hh
```

There is a useful closure property. Suppose \(G\) has **unshrunk** degree-\(m\) Bernstein coefficients \(c_j\in[-1,1]\). Write \(1\pm G(z)\) in the Bernstein basis with coefficients \(1\pm c_j\). The triangle inequality, followed by addition of the two bounds, gives
\[
a(G(z))\le
\sum_{j=0}^m\binom mj
  \left|\frac{1-z}{2}\right|^j
  \left|\frac{1+z}{2}\right|^{m-j}
=a(z)^m.
\]
With \(u=a(z)^2-1\ge0\), it follows that
\[
\Phi(G(z))\le 2(1+u)^m-1\le(1+2u)^m=\Phi(z)^m
\]
by binomial expansion. Odd majorities have \(c_j\in\{-1,1\}\). Consequently any composition \(H\) of these gates and \(Q\), with product degree \(d\), satisfies \(\Phi(H(z))\le\Phi(z)^d\). For the stated disjoint compositions, \(d\) is the actual Fourier degree: substitution gives the upper bound, and the diagonal polynomial has degree exactly \(d\), giving the lower bound.

**Extracting coefficients without a depth loss.** Let
\[
U(\zeta)=(1+\zeta)^d H\!\left(\frac{1-\zeta}{2(1+\zeta)}\right),
\qquad [\zeta^j]U=\binom dj b_j.
\]
For \(\zeta=re^{i\theta}\), set \(\rho=|1+\zeta|/(1+r)\) and \(z=(1-\zeta)/(1+\zeta)\). Then \(a(z)=1/\rho\). The triangle inequality gives
\[
\Phi(z/2)\le(3+\Phi(z))/4
\]
because \(1-z^2/4=3/4+(1-z^2)/4\). Using \(|w|^2\le\Phi(w)\) and the composition bound therefore gives
\[
\frac{|U(re^{i\theta})|}{(1+r)^d}
\le \left(\frac{1+\rho^2}{2}\right)^{d/2}.
\]
At \(\zeta=-1\) this extends by polynomial continuity.

For \(0<j<d\), choose \(p=j/d\), \(r=p/(1-p)\), and \(v=dp(1-p)\). Since \(\rho^2=1-4p(1-p)\sin^2(\theta/2)\), Cauchy's coefficient formula gives
\[
|b_j|\binom dj p^j(1-p)^{d-j}
 \le \frac1{2\pi}\int_{-\pi}^{\pi} e^{-v\sin^2(\theta/2)}\,d\theta
 \le \frac{\sqrt\pi}{2\sqrt v}.
\]
The last step uses \(\sin(|\theta|/2)\ge|\theta|/\pi\) and extends the Gaussian integral to the real line. Keeping the integral rather than taking the maximum on the circle is what avoids a spurious \(\sqrt d\) loss.

For completeness, the matching binomial lower bound is
\[
\sqrt v\binom dj p^j(1-p)^{d-j}\ge \frac1{2\sqrt2}.
\]
Indeed, call the left side \(L(j,k)\), where \(k=d-j\). Direct cancellation gives
\[
\frac{L(j+1,k)}{L(j,k)}
=\frac{(1+1/j)^{j+1/2}}{(1+1/(j+k))^{j+k+1/2}}\ge1.
\]
Here \((x+1/2)\log(1+1/x)\) decreases: its derivative is nonpositive by the trapezoid upper bound on \(\int_x^{x+1}dt/t\). By symmetry \(L\) increases in either argument, so \(L(j,k)\ge L(1,1)=1/(2\sqrt2)\). Combining the estimates yields \(|b_j|\le\sqrt{2\pi}\). The endpoints are \(H(\pm1/2)\), of magnitude at most one.

**Exact checks and obstruction.** All 39 words of lengths one through three in \(Q,\mathrm{Maj}_3,\mathrm{Maj}_5\) passed \(M=1\) by rational arithmetic. In each case the maximum absolute coefficient was the endpoint value \(H(1/2)\). For \(Q\) the first three coefficients were \(209/256,843/1280,389/1280\); the others were their negatives in reverse order. The \(T_5\) control gave \((1/2,3/2,3/2,-3/2,-3/2,-1/2)\).

The obstruction to generalizing (1) is already present in the Boolean function that is \(+1\) when three signs are all equal and \(-1\) otherwise. Its polynomial is \((x_1x_2+x_2x_3+x_3x_1-1)/2\), so its degree is two and \(G(t)=(3t^2-1)/2\). At \(z=2\),
\[
\Phi(G(2))=119/2>49=\Phi(2)^2.
\]
Yet its **shrunk** coefficients are \((-1/8,-7/8,-1/8)\). Thus the unshrunk estimate (1) is a sufficient certificate that survives composition, but it is **false as a universal Boolean gate law**. This rules out that particular route to \(P\), not the proposed universal shrunk-coefficient bound or \(P\) itself.
