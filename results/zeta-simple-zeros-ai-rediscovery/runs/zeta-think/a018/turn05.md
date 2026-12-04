REPORT: No explicit \(\kappa>0\) was proved. The strongest unconditional Lean bound in the record remains \(\kappa=0\).

Three `sorry`-free eta lemmas compiled. Write \(\sigma=\Re s\), \(d_j(s)=(2j+1)^{-s}-2(2j+2)^{-s}+(2j+3)^{-s}\), and \(F(s)=(1+\sum_{j\ge0}d_j(s))/2\). They establish:

- `accelerated_eta_hasSum`: for \(\sigma>1\), the series sums to \(2(1-2^{1-s})\zeta(s)-1\), so \(F(s)=(1-2^{1-s})\zeta(s)\).
- `accelerated_eta_center_bound`: \(|F(2+it)|\ge 1/4\) for every real \(t\).
- `accelerated_eta_absolute_bound`: for \(\sigma>-1\), the series converges absolutely and \(\sum_j|d_j(s)|\le |s|\,|s+1|/(\sigma+1)\).

The next denominator step is to use the telescoping estimate in the third proof: the absolute tail from \(j=m\) is bounded by \(\frac{|s||s+1|}{\sigma+1}(2m+1)^{-(\sigma+1)}\), uniformly tending to zero on compact subsets of \(\sigma>-1\). Formalizing this would give holomorphy of \(F\) and extend the zeta identity away from \(s=1\), enabling the Jensen disk estimate for \(N(T)\).

That would not settle the numerator. Even with \(N(T)\le CT\log T\), the passing-center route still needs an explicit \(p>0\) such that, for every sufficiently large \(T\), a set of ordinates of measure at least \(pT\) lies within \(1/\log T\) of simple critical-line zeros counted at \(T\). The verified covering lemma would then give \(\kappa=p/(2C)\); no such \(p\) was established.
