REPORT:

**The unconditional Lean bound remains \(\kappa=0\).** The prime-block coefficient identity and the \(T^{3/8}\) support bound compiled. The proposed caps fail the numerical test at shift \(a=b=-1\): even after optimizing the affine slope, the pole-model moment is more than \(2.2663\) times the threshold for a positive bound.

With the original definitions, the verified replacement is:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)
```

This uses only the allowed axioms. The inequality holds at every height: for \(\varepsilon>0\), its left side is \(-\varepsilon N(T)\le 0\), while its right side is a natural-number count.

**Exact block identity.** The following lemma compiled in Turn 5, with its definitions and dependencies. `boxRead K` sums coefficients of bidegrees \(0\le i,j\le K\).

```lean
theorem capped_block (P : Finset ι) (l r c : ι → R) (K : ℕ) :
    boxRead K (generator P l r c) =
      ∑ A ∈ P.powerset, ∑ B ∈ P.powerset,
        if A.card ≤ K ∧ B.card ≤ K then weight P A B l r c else 0 := by
  simp only [polynomial_expansion, boxRead_sum, boxRead_monomial]
```

The induction starts with the empty block, of weight \(1\). Inserting \(p\) gives four disjoint choices: neither subset contains \(p\), only the first does, only the second does, or both do. They multiply the generating polynomial by \(1+\ell_pX+r_pY+c_pXY\), where
\[
\ell_p=-p^{-1-\beta},\qquad r_p=-p^{-1-\alpha},\qquad
c_p=\frac{p^{1+\alpha+\beta}}{p^{1+\beta}p^{1+\alpha}}=\frac1p.
\]
`PrimeBlock.common_weight` proves the last cancellation for complex shifts. The exponents of \(X,Y\) record the two cardinalities, so discarded coefficients can never contribute later. Disjoint blocks have independent choices and hence multiply. For the proposed caps, `capped_log_budget` bounds each supported index \(h\) by using
\[
\log h\le\frac{\log T}{16}\sum_{j<n}\frac{j+2}{2^j}
=\frac{\log T}{16}\left(6-\frac{2(n+3)}{2^n}\right)
\le \frac38\log T.
\]

For \(P=\{2,3,5,7\}\) and \(K=2\), exact arithmetic compared the coefficient recurrence with direct gcd enumeration of all \(11^2=121\) ordered pairs. The value, both first derivatives, and the mixed derivative agreed at both tested shifts:
\[
D(0,0)=\frac13,\qquad D(1,2)=\frac{7965773}{4630500}.
\]
In particular, writing \(l_p=\log p\), the common mixed derivative at zero was
\[
\frac{25l_2l_3+13l_2l_5+9l_2l_7+7l_3l_5+5l_3l_7+3l_5l_7}{105}.
\]

**Why the moment test fails.** This part is an interval computation and an on-paper limit argument, not a Lean theorem about \(\zeta\). Put \(L=\log T\), \(h_j=2^{-j}/16\), \(K_j=j+2\), and \(u=\log 2\). For fixed \(j\), Mertens' theorem and partial summation give
\[
\sum_{p\in P_j}\frac{e^{-s\log p/L}}p\longrightarrow
B_j(s):=\int_{h_j/2}^{h_j}e^{-st}\,\frac{dt}{t}.
\]
Since \(\sum_{p\in P_j}p^{-2}\to0\), taking logarithms of the generating product gives the limit \(\exp(-B_j(b)X-B_j(a)Y+uXY)\), uniformly on bounded sets of \(X,Y,a,b\). Thus its finitely many retained coefficients converge.

The moving tail can also be controlled. Normalize each block by \(E_j=\prod_{p\in P_j}(1-1/p)\). Mertens gives \(\sum_{p\in P_j}1/p=O(1)\) uniformly, so \(E_j\) is bounded away from zero. For \(|a|,|b|\le2\), the full normalized block at \(X=Y=1\) is \(1+O(h_j)\), since each normalized local factor differs from \(1\) by \(O(h_j/(p-1))\). The discarded coefficients cost \(O(2^{-K_j})\): replace local coefficients by their absolute values and evaluate at \((2,1)\) and \((1,2)\). Both products are uniformly bounded, and every discarded monomial gains a factor of at least \(2^{K_j+1}\) in one evaluation. These errors are summable in \(j\). Consequently the normalized products converge uniformly, and \(L\prod_j E_j\to16e^{-\gamma}\) supplies the prefactor for the limiting scaled diagonal \(H(a,b)=\lim L D_T(a/L,b/L)\).

The computation included **both** pole terms:
\[
M(a,b)=\frac{H(a,b)-e^{-a-b}H(-b,-a)}{a+b}.
\]
For the limiting product it enclosed the first 32 blocks; the normalized tail differed from \(1\) by less than \(1.75\times10^{-10}\) on the bidisc, which also bounds its first and mixed derivative errors at \((-1,-1)\) by Cauchy's estimate. There \(M_{ab}>23.1767\), so the affine-slope optimization is a convex quadratic. Completing the square gave
\[
2.26631518
<
\min_{\lambda\in\mathbb R}
\frac{M+\lambda(M_a+M_b)+\lambda^2M_{ab}}{e}
<
2.26631530.
\]

A positive \(1-\log(\text{moment})\) margin requires this normalized value to be **below \(1\)**. Thus changing the affine slope alone cannot rescue these caps at this shift. This does not rule out other caps or shifts, and the finite diagonal identity is not a shifted zeta-moment estimate with a differentiable error. No positive simple-zero density follows here.
