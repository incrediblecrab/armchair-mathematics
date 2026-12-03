REPORT:

Neither `answer_P` nor `answer_notP` was proved. The tail-bound criterion is exact: **the budget can be fixed at \(C=3\)**. What remains unproved is whether, for every operator in the tight regime, there is one choice of weights for which the finite-stage gaps stay bounded away from zero.

More precisely, take the cyclic Hessenberg basis from the question, assume \(T\) and \(T^*\) have no eigenvalues, and fix \(1=w_0\le w_1\le\cdots\to\infty\). Write \(S_w=\{x:\|x\|=1,\ \sum_i w_i|x_i|^2\le3\}\), and use this set in defining \(D(n,m)\). The resulting identity is
\[
\lim_{n\to\infty}\sup_m D(n,m)
=\max_{x\in S_w}\operatorname{dist}\!\left(e_0,\overline{\{p(T)x:p\in\mathbb C[z]\}}\right)^2.
\]

1. **Compactness and coverage.** For \(x\in S_w\), the squared norm beyond the first \(N\) coordinates is at most \(3/w_N\). Thus bounded finite-dimensional prefixes approximate \(S_w\) uniformly, making it totally bounded. It is closed because the energy bound is the intersection of its finite-sum bounds, hence it is compact. Conversely, for any unit \(x\), choose \(N_k\) with \(\sum_{i\ge N_k}|x_i|^2\le2^{-k}\). Set \(w_i=1+\#\{k<i:N_k\le i\}\). These weights start at one, are nondecreasing, and diverge: every fixed finite set of indices \(k\) is eventually counted. Their weighted energy is at most \(1+\sum_{k\ge0}2^{-k}=3\).

2. **Passing from prefixes to \(S_w\).** Let \(U=\sum_{i<N}|x_i|^2\) and \(W=\sum_{i<N}w_i|x_i|^2\). If \(w_N\le3\), then \(W\le3U\) termwise. If \(w_N>3\), the omitted energy is at least \(3(1-U)\), so again \(W\le3U\). Thus whenever \(U>0\), the normalized prefix belongs to the *same* \(S_w\); these prefixes converge to \(x\). For fixed \(n\), the Gram matrix of \(x,\ldots,T^nx\) is invertible: a polynomial dependence would give a nonzero finite-dimensional invariant subspace and hence an eigenvalue. The Gram formula therefore makes \(d_n^2\) continuous on \(S_w\). Density of the normalized prefixes now gives \(\sup_mD(n,m)=\max_{S_w}d_n^2\).

3. **Passing to all degrees.** Let \(L=\inf_n\max_{S_w}d_n^2\). The sets \(\{x\in S_w:d_n(x)^2\ge L\}\) are nonempty, closed, and decreasing, so compactness gives a point in their intersection. At this point \(\inf_n d_n(x)^2\ge L\); the reverse inequality holds for every point by the definition of \(L\). Since the union of the finite Krylov spaces is the polynomial orbit, this proves the displayed identity.

A positive value gives a nontrivial invariant subspace: the closed polynomial orbit contains the unit vector \(x\), is invariant by continuity of \(T\), and omits \(e_0\). Conversely, a proper closed invariant subspace omits the cyclic vector \(e_0\). Any unit vector in that subspace has a positive polynomial-orbit gap and, by step 1, belongs to some \(S_w\).

**Lean record.** The compact subsequence step compiled with the following text in turn 1:
```lean
open Filter Topology

theorem compact_polynomial_gap {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (e : H) (S : Set H) (hS : IsCompact S) (c : ℝ)
    (h : ∀ n : ℕ, ∃ x ∈ S, ∀ p : Polynomial ℂ, p.natDegree ≤ n →
      c ≤ ‖e - (Polynomial.aeval T p) x‖) :
    ∃ x ∈ S, ∀ p : Polynomial ℂ, c ≤ ‖e - (Polynomial.aeval T p) x‖ := by
  choose v hv hgap using h
  obtain ⟨x, hx, φ, hφ, hlim⟩ := hS.tendsto_subseq hv
  refine ⟨x, hx, fun p => ?_⟩
  have hc : IsClosed {z : H | c ≤ ‖e - (Polynomial.aeval T p) z‖} :=
    isClosed_le continuous_const (continuous_const.sub (Polynomial.aeval T p).continuous).norm
  apply hc.mem_of_tendsto hlim
  filter_upwards [eventually_ge_atTop p.natDegree] with k hk
  exact hgap (φ k) p (hk.trans (hφ.id_le k))
```
The other checked proof texts are `weighted_prefix_error` and `weighted_unit_compact` in turn 6; `slow_weight_of_hasSum_one` and `unit_has_slow_weight` in turn 7; and `finite_stage_gap_stable`, `weighted_prefix_mean_le`, and `compact_stage_gaps_give_invariant` in turn 9. The displayed limit identity is a mathematical deduction above, not a separately compiled Lean theorem.

**Where the attack stops.** Compactness converts a persistent gap into a witness; it does not produce the persistent gap. In a counterexample, any sequence of unit vectors with \(d_n(x_n)\ge c>0\) must eventually leave **every** fixed \(S_w\): infinitely many visits would give a convergent subsequence and hence a witness by the checked extraction argument. Choosing weights separately for each \(x_n\) does not prevent this. The compactness part of the attack is complete; deciding the question still requires an operator-dependent reason that escape is impossible, or an operator for which it always occurs.
