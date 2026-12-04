REPORT: Neither `answer_P` nor `answer_notP` is proved. At attenuation \(a=1/2\), the exact computations establish \(|b_j|\le1\) in **every arity** at \(m=d\) for \(d\le4\), and at \(m=7\) for degree at most five. No Boolean counterexample was found. The missing step is a bound with \(m=O(d)\) and absolute \(B\) for unbounded \(d\).

**Lean-verified reduction.** The complete successful Lean texts are turns 11, 13 and 16. Turn 16 proves `BernsteinBridge.score_identity` and the following implication, not just its univariate analogue. Here `Represents` equates the contracted Fourier polynomial with the bias polynomial of a bounded real function on \(m\) signs; taking that function constant on each layer gives the Bernstein representation.

```lean
theorem sufficient (a B : ℝ) (K : ℕ) (ha : 0 < a) (hB : 0 ≤ B)
    (cert : ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
      ∃ b : Cube (Fin (K * fourierDegree f)) → ℝ,
        Represents f a (K * fourierDegree f) b ∧ ∀ x, |b x| ≤ B) : P := by
  refine ⟨B * Real.sqrt K / a, ?_⟩
  intro n f hf
  obtain ⟨b, rep, hb⟩ := cert n f hf
  have H := bounded_score _ b B hb
  rw [← score_identity _ _ _ _ rep, Nat.cast_mul] at H
  have root := Real.sqrt_le_sqrt H
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg B),
    Real.sqrt_sq_eq_abs, abs_of_nonneg hB, Real.sqrt_mul (by positivity)] at root
  have ht := (le_abs_self (a * singletonSum f)).trans root
  apply le_of_mul_le_mul_left (a := a) _ ha
  calc
    _ ≤ _ := ht
    _ = _ := by field_simp
```

The identity used is \(a\,\mathrm{singletonSum}(f)=\mathbb E[b(X)\sum_i X_i]\); the score has second moment \(m\). Turn 13 also proves `BernsteinGranularity.integral_spectrum`: for **any** integer-valued cube function \(g\) of Fourier degree at most \(d\), every \(2^d\widehat g(S)\) is an integer.

**Small arity–degree gaps.** Turn 11 proves `BernsteinGapOne.opposite_pair` for every \(3a^2\le1\). This gives a sharp attenuation threshold when \(m=d=n-1\). Indeed, for the indicator \(g=(1+f)/2\), vanishing of the full parity coefficient pairs its accepted even vertices with its accepted odd vertices. Write \(U_a=1+a+(1-a)z\). After removing common powers of \(U_a,U_{-a}\), a pair contributes \(U_a^r+U_{-a}^r\) for an odd layer gap \(r\). The Lean lemma supplies a quotient by \(1+z\) with nonnegative coefficients. Summing over pairs proves nonnegativity of the indicator ordinates; applying the same argument to \(1-g\) bounds them above by one. Sharpness already occurs on three bits: the indicator of the two constant vertices has bias polynomial \((1+3t^2)/4\), whose contracted middle ordinate at \(m=2\) is \((1-3a^2)/4\).

Turn 5 extends positivity at \(a=1/2\) to \(m=d=n-2\) by exact arithmetic, not Lean. For this gap the nonnegative layer-count vectors satisfy two alternating moment equations, of orders zero and one. Their extreme rays have three support points: any two columns are independent, and a support of size greater than three admits a two-sided kernel perturbation. For successive gaps \(u,v\), positivity forces both gaps odd and the three masses are proportional to \((v,u+v,u)\). Write each gap as \(r+4h\), \(r\in\{1,3\}\). For either attenuated column factor \(V=1+3z,3+z\), the quotient \((V^4-16z^2)/(1+z)\) is coefficientwise nonnegative. Apply the difference operator “increase one gap by four, minus \(16z^2\) times the original.” In a mixed difference of order at least three, at most one difference can fall on the linear mass; every surviving term therefore supplies at least two factors \(V^4-16z^2\). It stays nonnegative after division by \((1+z)^2\). The 24 lower-order differences at the four starting gap pairs were checked exactly. Expanding each forward shift as the difference operator plus \(16z^2\) proves the result for all gaps.

**Arity-free low-degree computation.** Let \(u\) be the plus probability and write the acceptance polynomial as
\[
G(u)=\sum_{i=0}^d c_i u^i(1-u)^{d-i}.
\]
The \(c_i\) are integers by homogenizing the integer multilinear expansion in the input bits. At \(a=1/2\), the degree-\(m\) indicator ordinate is exactly
\[
\frac{[z^j](1+z)^{m-d}\sum_i c_i(1+3z)^i(3+z)^{d-i}}
     {4^d\binom mj}.
\]
Thus only negative numerators need exclusion: complementation handles upper violations. None of the enumerations assumes a symmetric truth table.

For \(d=1,2,3\), restriction closure stabilized at respectively 4, 14 and 106 profiles, all safe at \(m=d\). The closure rule is necessary: if the two restrictions have degree-\(d\) numerators \(A(z),B(z)\), the parent numerator is \((A(z)+zB(z))/(1+z)\), requiring \(A(-1)=B(-1)\). A fixed point containing both constants therefore covers all arities by induction.

For \(d=4\), that rule alone admitted spurious negative profiles. Two Boolean constraints gave a safe fixed point of **3,138** profiles in turn 8. First, for \(t=2^d\mathbb E g\), the nonconstant integer Fourier coefficients in units \(2^{-d}\) have total squared mass \(t(2^d-t)\), so the sum of absolute level totals cannot exceed it. Second, at density \(2^{-d}\) the support is an affine flat. To see the latter, reduce the bit polynomial modulo two. A nonzero binary polynomial of degree \(k\) has support fraction at least \(2^{-k}\): fixing variables outside a highest monomial leaves that monomial present. The difference with any translate has degree at most \(d-1\), so two translated minimum supports are either equal or disjoint. The support is consequently a coset of its translation stabilizer. Its dual code has dimension \(d\) and every word has weight at most \(d\), since all dual words occur in the real Fourier support. In systematic form \([I_d\mid H]\), summing all rows forces each column of \(H\) even; omitting row \(i\) forces that row of \(H\) to have weight at most one. This leaves pinned bits and disjoint odd-length blocks accepting two complementary vertices, exactly the factors enumerated in turn 7.

For \(d=5\), the decisive test was **compatibility of all coordinate restrictions**, not just the parent’s layer capacities. The exact computation is turn 18:

- At plus probability \(h/q\), put \(Z_S=q^{5-|S|}\mathbb E_{h/q}[\Delta_S g]\), where \(\Delta_S\) is the iterated bit difference. These are integers by the Newton expansion. With \(t=q^5G(h/q)\), biased Parseval gives
  \[
  t(q^5-t)=\sum_{S\ne\varnothing}[h(q-h)]^{|S|} Z_S^2.
  \]
  The sum of \(Z_S\) on level \(k\) is the coefficient of \(z^k\) in \(q^5G((h+z)/q)\). For an integer total \(v\) across \(N\) entries, the minimum square sum is \((2s+1)|v|-Ns(s+1)\), \(s=\lfloor |v|/N\rfloor\), by equalizing the entries.
- Every relevant coordinate difference is nonzero on at least \(1/16\) of its uniform inputs, by the highest-monomial argument. Summing influences bounds the active arity by \(\sum_S |S|Z_S^2/16\) at \(q=2,h=1\), hence by 80. The endpoint sensitivities are at most 25 by Markov’s inequality applied to \(2G((1+t)/2)-1\). These bounds, layer capacities and the listed biased Parseval tests left 489,248 candidate profiles. Only 66 had a negative \(m=7\) ordinate.
- For a parent \(c\) padded to its arity cap \(n\), let \(E_i\) be the degree-four numerator of its \(i\)-th difference. The children have degree-five numerators \(c-zE_i\) and \(c+E_i\). Also \(\sum_i(E_i)_k=(k+1)c_{k+1}-(5-k)c_k\), by differentiating \(G\). A level-\((k-1)\) difference energy contributes to level \(k\) of the parent and is counted \(k\) times across coordinates. Thus summing the child-derived lower bounds with weight \([h(q-h)]^k/k\) cannot exceed the parent Parseval budget. For every one of the 33 parents up to reversal, the enumeration excluded a simultaneous choice of children. Floating-point optimization only proposed separators: exclusion required an **integer** separator with the correct multiplier signs and strictly positive dot product on **every** admissible row.

This proves the finite-degree \(m=7\) result computationally, not in Lean. At \(m=6\), 618 profiles still violated the ordinate bound after turn 17’s biased-Parseval tests; they are not truth tables. Turn 19 failed on the missing `threadpoolctl` import before testing any further separator.

**Limit of the approach.** Bounded real layer profiles cannot give the desired uniform constants without a genuinely Boolean constraint. Already on five inputs, the bounded quadratic \(g(k)=(k-2)(k-3)/6\), where \(k\) is the plus count, has bias polynomial \((1+5t^2)/6\). Its middle indicator ordinate at \(a=1/2,m=2\) is \(-1/24\).

More generally, take odd \(d\) and \(f_n(x)=\pm T_d(n^{-1}\sum_i x_i)\), with the Chebyshev sign chosen for derivative \(+d\) at zero. This is bounded by one and has cube degree at most \(d\). For the \(r\)-th power of the empirical mean, expand using \(r\) independently sampled coordinate indices. The coefficient of \(t\) in its bias polynomial is the probability that exactly one index occurs an odd number of times. This is one for \(r=1\); for \(r\ge2\) it requires a collision and is at most \(\binom r2/n\). Hence for fixed \(d\) the singleton sum tends to \(d\) as \(n\to\infty\), ruling out an \(O(\sqrt d)\) bound for this relaxation. These functions are **not Boolean**. The Boolean restriction tests remain viable, but there is no degree-uniform estimate from them here.
