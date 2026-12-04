**The literature supports \(\kappa=0.407\) unconditionally; the supplied Lean results establish \(\kappa=0\).** These are bounds for *simple zeros on the critical line*. Conrey’s 1989 work gives more than \(2/5\) for this count. Bui–Conrey–Young give \(0.4058\) for simple critical zeros, versus \(0.4105\) for all critical-line zeros. I recall the Pratt–Robles–Zaharescu–Zeindler simple-zero bound as about \(0.4075\); I would use \(0.407\) rather than rely on the last digits from memory. Their \(5/12\) bound is for the larger count and cannot be substituted here.

**1. Boundary argument.** The relevant precedent is the Heath-Brown/Selberg observation about simple zeros in Levinson’s method. The most useful reference for the proposed short mollifier is M. P. Young, *A short proof of Levinson’s theorem*. The local identity in the question also has a direct derivation that fixes the important contour sign. If \(F(w)=(w-r)^m g(w)\), then
\[
E(w)=(w-r)^{m-1}
 \bigl[a(w-r)g(w)-ib\{mg(w)+(w-r)g'(w)\}\bigr].
\]
The bracket at \(r\) is \(-ibmg(r)\ne0\). Thus the upper semicircle traversed **left to right** contributes \(-(m-1)\pi\) in the limit. On each real zero-free interval, \(E=aF(1-i(b/a)F'/F)\), so its argument change is exactly the change of \(\theta\). At each root, \(\theta(r^-)=+\pi/2\) and \(\theta(r^+)=-\pi/2\). Summing the intervals and arcs therefore gives
\[
\frac{\Delta\arg E-\theta(V)+\theta(U)}{\pi}
=\sum_{U<r<V}(2-m_r)
\le \#\{r\in(U,V):m_r=1\}.
\]
This needs no assertion about off-line zeros. For the global argument, the upper indentation in the \(t\)-plane maps **left** of the critical line in the \(s\)-plane. The classical bridge to a moment estimate is Littlewood’s rectangle lemma followed by the mean-log inequality. The numerical `AffineMoment.margin` does not supply that bridge.

**2. Shifted diagonal.** The pertinent literature is the twisted second moment of Balasubramanian–Conrey–Heath-Brown and the smoothed, shifted treatment in Young’s proof. For the proposed checkpoint, put \(A=\log u\), \(B=\log v\). The numerator factors as \(e^{-\alpha A-\beta B}(1-e^{-\ell z})\), so its quotient extends to the entire function
\[
D(\alpha,\beta)=\int_0^\ell e^{-\alpha(A+r)-\beta(B+r)}\,dr.
\]
On the **whole hyperplane** \(\beta=-\alpha\) its value is \(\ell e^{-\alpha A+\alpha B}\), not generally \(\ell\). Differentiation on the finite interval gives
\[
[(1+d\partial_\alpha)(1+d\partial_\beta)D]_{(0,0)}
=\int_0^\ell(1-d(A+r))(1-d(B+r))\,dr.
\]
Also \(uv=hk/g^2\le T^{0.998}\), giving the proposed lower bound on \(\ell\). This removes the principal-part singularity pair by pair. A remaining uniformity issue is the **exact dual factor minus its leading approximation**: an \(O(T^{-1})\) estimate before division by \(z\) does not bound the quotient near \(z=0\). Use its vanishing on \(\beta=-\alpha\) and a shift-derivative bound there, or apply Cauchy estimates after analytic continuation.

**3. Weight and tail.** The standard construction is the smoothed approximate functional equation (for example, Iwaniec–Kowalski, *Analytic Number Theory*), combined with the classical digamma and polygamma series. An explicit elementary checkpoint for \(a\ge1/8\) is
\[
\sum_{n\ge0}\frac1{(n+a)^2+y^2}\le \frac{132}{1+|y|}.
\]
For \(|y|\le1\) the sum is at most \(64+\sum_{n\ge1}n^{-2}\le66\). For \(|y|\ge1\), split at \(N=\lceil|y|\rceil\): the first \(N\) terms contribute at most \(2/|y|\), and the rest at most \(N^{-2}+N^{-1}\le2/|y|\). The polygamma series then gives \(|\psi'(a+iy)|\ll |y|^{-1}\) and \(|\psi''(a+iy)|\ll |y|^{-2}\) for \(|y|\ge1\). Apply these to **differences** of logarithmic derivatives of the gamma ratios. Where the Mellin imaginary part approaches \(\pm t\), one gamma argument need not have large imaginary part; that range needs a separate crude bound using Gaussian decay.

The proposed tail exponent is sufficient **after summation**, not just pointwise. With the usual \((hkmn)^{-1/2}\) normalization, bounded mollifier coefficients, a dyadic interval of length \(O(T)\), \(H=T^{0.499}\), and \(X=T^{1.001}\), the claimed weight bound would give
\[
T H T^{4000}\sum_{q>X}d(q)q^{-4000-1/2+o(1)}
\ \ll\ T H T^{4000}X^{1/2-4000+o(1)}
=T^{-2.0005+o(1)}.
\]
Here \(q=mn\), and the \(o(1)\) in the exponent absorbs the small shifts. This calculation checks the cutoff choice; it does not prove the uniform weight bound.

**Lean result.** With the definitions unchanged, the unconditional replacement for the template is the supplied nonpositivity proof specialized to zero:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ := by
  intro ε hε
  apply Filter.Eventually.of_forall
  intro T
  have hmul : (κ - ε) * (zeroCount T : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((le_of_eq hκ).trans hε.le)) (Nat.cast_nonneg _)
  exact hmul.trans (Nat.cast_nonneg _)
```

I have no Lean proof for a positive \(\kappa\). In particular, the strict numerical margin above \(1/3\) is a bound on a candidate moment constant, not yet a bound on `simpleCriticalZeroCount`.
