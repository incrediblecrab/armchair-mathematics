**The strongest published simple-on-line bound I recall is above \(0.407\); the unconditional Lean bound I can report is \(\kappa=0\).** Bui–Conrey–Young, *More than 41% of the zeros of the zeta function are on the critical line*, give a separate simple-on-line bound above \(0.405\). I recall Pratt–Robles–Zaharescu–Zeindler improving that bound past \(0.407\), but would not quote further digits from memory. Their headline \(5/12\) is for the on-line count, not the simple-on-line count. The distinction matters in Levinson’s method: at a zero of \(\zeta\), nonvanishing of an auxiliary function \(a\zeta+b\zeta'\) certifies simplicity; nonvanishing of a combination involving higher derivatives need not.

1. **Level crossings.** The one-dimensional area formula, also called the Banach indicatrix formula, gives \(\int_a^b R_y\,dy=\int_{\{a<Z<b\}}|Z'(t)|\,dt\) on a compact height interval. It controls crossings *averaged over levels*, not \(R_{1/4}\). For a finite-height certificate, rigorous Riemann–Siegel evaluation can bracket crossings. An upper bound for \(C\) needs a different certificate: discard cells where interval bounds exclude \(Z'=0\) or exclude \(Z\in[0,1/4]\), then bound the number of roots of \(Z'\) in the remaining cells, for instance by the argument principle on enclosing contours. Merely bracketing sign changes of \(Z'\) misses stationary inflections. Turing’s method is a useful independent check on the total zeta-zero count, not a count of those stationary points. I know no established estimate giving the proposed \(R_{1/4}-2C\) surplus uniformly on large blocks.

2. **Prime-block mollifiers.** A close precedent is Radziwiłł–Soundararajan’s proof of Selberg’s central limit theorem for \(\log|\zeta(1/2+it)|\): they split primes into ranges and truncate Möbius sums by the number of prime factors in each range. That construction does not itself give a simple-zero proportion. For the proposed coefficient identity there is a small exact test: at zero shifts, for \(P=\{2,3,5,7\}\) and \(K=2\), the retained coefficient sum is **\(1/3\)**. Indeed, writing \(e_j\) for the elementary symmetric sums of the four reciprocals, each local factor is \(1+(XY-X-Y)/p\); retaining bidegrees at most \((2,2)\) and summing gives \(1-e_1+e_2+6e_4=1/3\). The analytic precedent is the twisted second-moment work of Balasubramanian–Conrey–Heath-Brown. Support of length \(T^{3/8}\) is encouraging, but one still needs the shifted moment with its **dual main term** and an error uniform enough to differentiate. The finite Euler product supplies neither.

3. **Exponential smoothing.** Of the two analytic obligations here, denominator doubling already follows on paper from Riemann–von Mangoldt. Partial summation gives
   \[
   L_N(T)=\frac{\log 2}{T}\int_0^\infty N(u)\,2^{-u/T}\,du
   \sim \frac{T\log T}{2\pi\log 2}.
   \]
   Thus \(L_N(T)/L_N(T/2)\to2\), and the proposed eventual factor \(3\) has slack. Four doublings give \(L_N(T/16)\ge L_N(T)/81\). Under the proposed smoothed numerator comparison, the tail estimate then yields \(S(T)\ge(1/810-1/32768)L_N(T)>N(T)/2000\) for large \(T\). No signed Tauberian theorem is needed. The missing input for an independent positive-density proof is the **smoothed simple-zero lower bound**, not the removal of the smoothing.

With the definitions unchanged, the supplied verified library gives the following replacement. None of the three routes above establishes a positive constant in Lean.

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)
```
