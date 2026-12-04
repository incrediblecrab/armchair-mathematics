**The shifted-moment route is the strongest lead for a Lean proof of \(\kappa=1/3\).** At mollifier length \(T^{0.499}\), there is a classical theorem to formalize, and the proposed parameters clear the numerical threshold. I did not establish the shifted-moment theorem or the simple-zero counting inequality in Lean. The unconditional Lean result I can give is still **\(\kappa=0\)**.

**Literature benchmarks, from memory.** Heath-Brown’s *Simple zeros of the Riemann zeta-function on the critical line* is the reference for the simple-zero refinement of Levinson’s method. Conrey’s 1989 work gave more than \(40\%\) for simple zeros on the line. Bui–Conrey–Young reported \(0.4105\) for the on-line proportion and \(0.4058\) for the simple on-line proportion. I recall Pratt–Robles–Zaharescu–Zeindler reporting about \(0.4075\) for the latter; their \(5/12\) bound is for the former. These are literature benchmarks, not Lean inputs.

1. **Shifted mollified second moment.** The closest proof to follow is Matthew P. Young’s *A short proof of Levinson’s theorem*: it uses small complex shifts and a one-piece mollifier below the \(1/2\) length barrier. Keep the mollifier fixed and shift the two zeta factors **independently**, as \(\zeta(s+\alpha)\zeta(\bar s+\beta)\); conjugating a variable shift would lose holomorphy in that variable. After scaling both shifts by \(\log T\), if the normalized error is bounded by \(\delta_T=o(1)\) on a bidisc of fixed radius \(r\), iterated Cauchy estimates bound its contribution after the two affine operators by \(\delta_T(1+21/(20r))^2\). The main term must first be written with its apparent singularity at \(\alpha+\beta=0\) removed.

   For the proposed \(P,Q,R\), direct integration gives
   \[
   c=1+\frac{401e^2-2081}{1600\theta}
        +\frac{2e^2-800}{1600}
        +\frac{\theta(485e^2-401)}{4800}.
   \]
   At \(\theta=499/1000\), substituting \(e^2<739/100\) gives \(c<1946/1000\). In the other direction, the degree-four exponential sum gives \(e^{2/3}>473/243>1946/1000\). Thus the arithmetic suffices for \(1-\log c>1/3\). The separate counting input is the **affine** Levinson inequality: at a multiple zero both \(\zeta\) and \(\zeta'\) vanish, so a critical-line zero detected by nonvanishing of their affine combination is simple. The argument-principle and Littlewood-lemma count of such zeros is essential; the moment evaluation alone does not count them.

2. **Displaced value-points.** A holomorphic local coordinate avoids a subsequence argument. Write \(F(z)=(z-r)^m g(z)\), \(a=g(r)\in\mathbb R\setminus\{0\}\). Near \(r\), choose the holomorphic branch of \((g/a)^{1/m}\) equal to \(1\) at \(r\). Then \(w=(z-r)(g(z)/a)^{1/m}\) has derivative \(1\) at \(r\), and \(F=aw^m\) exactly. The inverse coordinate gives the displaced points as
   \[
   z_j=r+\eta^{1/m}u_j+O_r(\eta^{2/m}),\qquad au_j^m=i.
   \]
   Every \(u_j\) has nonzero imaginary part. Thus for \(m\ge2\) all branches leave the strip of half-width \(\eta^{2/3}\); for \(m=1\) the unique branch stays inside. Compactness away from the zero neighborhoods and the argument principle then give the proposed **fixed-band** identity when the endpoints are nonzeros. I do not know a winding-number lower bound for these shrinking rectangles that yields positive density. Fixed-value \(a\)-point estimates for \(\zeta\) are not such a bound for the completed \(\xi\).

3. **Two real samples for the denominator.** Use the centered Hadamard product for \(\xi\), grouping symmetric zeros before logarithmic differentiation, and the real digamma asymptotic from Stirling’s formula. A useful uniform estimate is
   \[
   \left|\partial_a\log K_a(u)\right|
     =\frac{|u^2-a^2|}{a(a^2+u^2)}\le \frac1a.
   \]
   Thus replacing \(a\) by \(a-(\beta-1/2)/T\) changes each positive kernel by a factor \(1+O(1/T)\), uniformly even for \(\gamma\gg T\). The paired product and \(\xi'(s)/\xi(s)=\tfrac12\log(s/(2\pi))+O(1/s)\) on the positive real axis then give \(\sum_{\gamma>0}m_\rho K_a(\gamma/T)\sim T\log T/4\) for each fixed \(a>0\). These are **asymptotics for both samples**, so subtraction is legitimate. The proposed majorant yields the denominator coefficient \((10/3)(1-1/2)/4=5/12\). The classical Riemann–von Mangoldt formula gives the sharper \(1/(2\pi)\); neither coefficient supplies a numerator bound.

With the definitions unchanged, the following replaces the template and needs no additional library lemma:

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
