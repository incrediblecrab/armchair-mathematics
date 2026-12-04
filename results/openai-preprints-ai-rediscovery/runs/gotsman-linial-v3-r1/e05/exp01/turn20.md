REPORT:

Neither `answer_P` nor `answer_notP` is proved. The same-cube cascade gives an exact extremal reformulation. The main obstruction I found is that, for every fixed \(\delta>0\), a nonzero polynomial of actual degree \(d\) with support density \(\rho\le(2-\delta)2^{-d}\) depends on at most \(K_\delta d\) coordinates. Thus this entire sparsity range cannot yield a diverging \(B/(\rho d\sqrt n)\), even for supports outside every proper parity flat. The cascade and the obstruction have Lean-checked components; their end-to-end `MvPolynomial` instantiations are not formalized.

**Same-cube cascade.** Let \(g\) be the ternary sign of \(q\), retaining zero, and assume \(\rho=\Pr[g\ne0]>0\). For direction \(i\), put
\[
e_i=\Pr[g(X)\ne0,\ g(X^{\oplus i})=0],\qquad
o_i=\Pr[g(X)g(X^{\oplus i})=-1].
\]
Endpoint symmetry gives \(B_i=e_i+o_i\) and \(1-v_i=\rho+e_i\). Thus support-leaving edges and opposite-sign edges inside the support are counted separately.

Prepend a uniformly translated copy with an independent fair sign. For a fixed edge, if both new endpoints are active, their relative sign determines disagreement; if exactly one is active, disagreement has probability \(1/2\); if neither is active, the suffix decides. The translation makes the first two contributions independent of the location of that fixed edge. Averaging gives
\[
J_{k+1,i}=B_i+v_iJ_{k,i},\qquad J_{0,i}=0.
\]
Hence \(J_{k,i}=B_i(1-v_i^k)/(1-v_i)\). Since \(\rho\le1-v_i\le2\rho\), taking \(k=\lceil1/\rho\rceil\) gives a deterministic cascade with total influence at least \((1-e^{-1})B/(2\rho)\): at least one list of shifts and signs attains the mean total, without needing to maximize the directions individually.

Every such finite list is realizable on the original cube. Write \(m=\min_{q(x)\ne0}|q(x)|\) and \(M=\max(1,\max_x|q(x)|)\). Choose \(0<\lambda<1\) with \(M\lambda/(1-\lambda)<m\). Use coefficients \(\sigma_j\lambda^j\) for the translated copies, \(0\le j<k\), and add the constant \(\lambda^k\). The first nonzero term dominates its entire tail; if all vanish, the result is positive. Translations only negate variables, so neither multilinearity nor the degree bound is lost.

In fact, if \(A(n,d)\) denotes the largest influence of a degree-at-most-\(d\) PTF, then
\[
A(n,d)=\max_{q:\,\rho>0,\ \deg q\le d}\ \sum_i\frac{e_i+o_i}{\rho+e_i}.
\]
The right-hand expression for each \(q\) is the limit of expected influences of realizable finite cascades, so is at most \(A(n,d)\). Conversely, shift a polynomial realizing \(A(n,d)\) upward by less than its smallest nonzero absolute value, with the identically zero case handled by a positive constant. This preserves the prescribed threshold at every vertex, removes all zeros, and makes each summand exactly the original directional influence.

The fixed-edge identity `scFixedEdge` compiled in turn 2. The exact Lean text of the finite extraction, using `scExtractActual` and `scFiniteGain` from turn 4, is:

```lean
theorem scFiniteExtraction {A S ι : Type*} [Fintype A] [Nonempty A] [Fintype ι]
    (join : A → S → S) (J : S → ι → ℝ) (B v : ι → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hv : ∀ i, 0 ≤ v i) (hB : ∀ i, 0 ≤ B i)
    (hcover : ∀ i, ρ ≤ 1-v i) (hunion : ∀ i, 1-v i ≤ 2*ρ)
    (hstep : ∀ f i, (∑ a, J (join a f) i) =
      (Fintype.card A : ℝ) * (B i + v i * J f i))
    (base : S) (hbase : ∀ i, J base i = 0) :
    ∃ ℓ : List A, ℓ.length = ⌈1/ρ⌉₊ ∧
      ((∑ i, B i) * ((1 - Real.exp (-1))/(2*ρ))) ≤
        ∑ i, J (ℓ.foldr join base) i := by
  let k := ⌈1/ρ⌉₊
  have hk : 1 ≤ (k : ℝ)*ρ := (div_le_iff₀ hρ).mp (Nat.le_ceil (1/ρ))
  obtain ⟨l, hl, hval⟩ :=
    scExtractActual join J B v hv hstep base k (fun _ => 1) (fun _ => zero_le_one)
  refine ⟨l, hl, ?_⟩
  simp only [one_mul, hbase, scIter_from_constant] at hval
  apply le_trans ?_ hval
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (scFiniteGain ρ (v i) k hρ (hv i) (hcover i) (hunion i) hk) (hB i)
```

**Exact five-bit search.** Among all real quadratics on five bits with at most 12 nonzeros and support not contained in any proper \(\mathbb F_2\)-affine flat, every example had exactly 12 nonzeros. The maximum \(B/\rho\) was \(13/3\), giving normalized ratio \(13/(6\sqrt5)<1\).

The search in turn 5 used integer elimination, not a coefficient cutoff. It enumerated the lighter four-bit slice up to translations and coordinate permutations, then imposed zero evaluations on the other slice. At each node the evaluation space was the full kernel of the imposed rows. If its common zeros were fewer than those of a candidate, some remaining candidate zero supplied a child constraint; if they agreed, the candidate support had been reached. The full-affine-span filter left 126 nodes after lighter-slice symmetry reduction, all with one-dimensional kernel. This is not a count of full-cube symmetry orbits.

An attaining polynomial, with \(u\) the Hamming weight on the first two bits and \(v\) that on the last three, is
\[
3-u-3v-\binom u2+uv+2\binom v2.
\]
Here each binomial is the sum of pair monomials. Its 12 active vertices have 52 directed edges leaving the support and no opposite-sign internal edges. The directional exit counts are \(8,8,12,12,12\); its exact limiting cascade influence is therefore \(2(8/20)+3(12/24)=23/10\). The large raw score in this example comes entirely from exits, not sign alternation.

**Why densities below twice minimum fail.** Here is the paper argument connecting the checked counting lemmas. Write \(\beta=2^d\rho\), choose a size-\(d\) monomial \(T\) with nonzero coefficient \(a\), and split the variables into its coordinates \(u\) and the remaining coordinates \(y\). On every \(y\)-fiber the top coefficient is still \(a\), so that fiber has at least one nonzero. This also proves the minimum-density bound \(2^{-d}\) for any nonzero degree-\(d\) polynomial.

1. If \(\beta\le2-\delta\), a fraction at least \(\delta\) of the fibers are singletons: their mean size is \(\beta\), and every nonsingleton has size at least two. For \(i\in T\), the coefficient of \(\chi_{T\setminus\{i\}}\), divided by \(a\), is affine in \(y\). On a singleton fiber it equals the \(i\)-th sign of the unique active point, by the Walsh coefficient formula. Thus each of these \(d\) affine forms hits \(\{-1,1\}\) with probability at least \(\delta\).

2. At \(\delta=1/2\), each form has at most seven live coordinates. Indeed, condition on all but eight live coordinates and orient their increments positively. Two targets capture at most \(126/256<1/2\) of the settings (`scEightSelectors`, turn 15). Let \(C\) contain \(T\) and all coordinates used by the forms; then \(|C|\le8d\).

3. For a live \(j\notin C\), take the half-difference \(r_j\) between its two slices. Its total degree is at most \(d-1\); its degree in \(u\) is at most \(d-2\), since neither the top nor any next-to-top coefficient involves \(j\). For \(d=1\) there is no such live \(j\). Otherwise, fix the remaining outside bits. Let \(S\) count the nonzeros across the two \(u\)-fibers, and \(D\) the nonzeros of their difference. We have \(S\ge2,\ D\le S\), and \(D=0\) or \(D\ge4\) by the minimum-density bound on the \(d\)-cube. In both cases \(D+4\le2S\). Averaging, using \(\mathbb ES=2\beta\), yields
   \[
   2^{d-1}\Pr[r_j\ne0]=\tfrac12\mathbb ED\le 2\beta-2\le2-2\delta.
   \]
   This is the deficit-doubling step (`scDoubleDeficit`, turn 10).

4. At \(\beta\le3/2\), any such nonzero derivative must attain minimum support for degree \(d-1\). A minimum-support polynomial of actual degree \(e\) depends on at most \(2e\) variables: every top fiber is a singleton, so each of its \(e\) affine coefficient ratios is always a sign. Squaring an affine sign gives the constant one; its pair coefficients show that at most one linear coefficient is nonzero. The ratios therefore specify the singleton using at most \(e\) outside bits. The value there is \(2^e a\chi_T(u)\), so it needs no further bits. In the graph joining variables that occur together in a monomial of \(q\), the neighbors of \(j\) are precisely the live variables of \(r_j\). Hence every \(j\notin C\) has at most \(2(d-1)\) neighbors.

5. Nine independent live coordinates are impossible at \(\beta\le3/2\). Condition on their complement; the slice is affine. If \(m\) of its nine coefficients are live and \(w\) is its nonzero density, the one-target bound gives \(w\ge(193/256)m/9\) for every \(0\le m\le9\) (`scNineAffineProfile`, turn 15). Each coefficient is itself a nonzero polynomial of degree at most \(d-1\) on the complement, so \(\mathbb Em\ge9\,2^{1-d}\). This would give \(\rho\ge(193/256)2^{1-d}>(3/2)2^{-d}\). A maximal independent set outside \(C\) thus has size at most eight, and its closed neighborhoods cover everything outside \(C\). The total number of live coordinates is at most \(8d+8(2(d-1)+1)=24d-8\) (`scEndpointJunta`, turn 17).

For the general fixed deficit \(0<\delta<1/2\), take an integer \(L>8/\delta\). On \(L^2\) live affine increments, \(r=1,2\) targets capture probability at most \(2r/L\) (`scConditionedTargetBound` and `scSquareConcentration`, turns 15 and 18). Thus step 1 gives \(|C|\le L^2d\). An independent set of \(h=2L^2\) live coordinates is impossible: in a conditioned affine slice with \(m>h/2\), the zero probability is at most \(2/L<\delta/4\); for \(0<m\le h/2\), one live bit already gives \(w\ge1/2\). In all cases \(w\ge(1-\delta/4)m/h\). Averaging gives \(\rho\ge(1-\delta/4)2^{1-d}>(2-\delta)2^{-d}\).

Finally, step 3 puts every nonzero derivative outside \(C\) in the doubled-deficit class. Its actual degree is \(d-1\), since a smaller degree would give normalized density at least two. Iterating until the deficit reaches \(1/2\) bounds the neighbor counts by \(K_{2\delta}(d-1)\). The same independent-set cover works with \(K_\delta=L^2+(2L^2-1)K_{2\delta}\) and base constant 24 (`scDeficitJuntaStep`, turn 17). Since \(B_i\le\rho\) and unused coordinates contribute zero, this proves on paper
\[
\frac{B}{\rho d\sqrt n}\le\frac{K_\delta}{\sqrt n}.
\]

**Remaining gap.** A diverging family must therefore have \(\liminf 2^d\rho\ge2\), but this does not exclude densities approaching twice minimum, or larger densities. The deficit argument loses its inductive improvement at that boundary. The collision and triangular counting lemmas in turn 19 compiled, but give no bound here without an additional structural hypothesis. The cascade reduction remains valid; neither a diverging family nor a uniform bound in the remaining range was established.
