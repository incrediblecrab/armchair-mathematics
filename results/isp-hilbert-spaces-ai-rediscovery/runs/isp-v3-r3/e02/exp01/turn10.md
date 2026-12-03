REPORT:
Neither `answer_P` nor `answer_notP` was proved. The linear-seed screen detects exactly the eigenvalues of the adjoint, up to complex conjugation. It can miss **every** invariant subspace of an operator: the example below has a proper closed invariant subspace, yet every linear seed is cyclic, with a uniform quantitative bound on its approximation error.

**Exact screen.** Fix a cyclic unit vector \(u\). Its iterates are linearly independent: a first dependence would make the span of the preceding iterates finite-dimensional and \(T\)-invariant, hence closed and equal to \(H\) by cyclicity. Gram–Schmidt therefore gives orthonormal vectors \(p_j(T)u\), where \(p_0=1\) and \(\deg p_j=j\). For \(x=(T-cI)u\), put
\[
S_n(c)=\sum_{j=0}^{n+1}|p_j(c)|^2,\qquad
d_n(x)=\min_{\deg p\le n}\|u-p(T)x\|.
\]
Then **\(d_n(x)^2=1/S_n(c)\)**. Indeed, \(q=1-(z-c)p\) ranges over exactly the polynomials of degree at most \(n+1\) with \(q(c)=1\), by division by \(z-c\). Writing \(q=\sum_j a_jp_j\), the squared residual norm is \(\sum_j|a_j|^2\), subject to \(\sum_j a_jp_j(c)=1\). Cauchy–Schwarz gives the lower bound \(1/S_n(c)\); the coefficients \(a_j=\overline{p_j(c)}/S_n(c)\) attain it. The denominator is at least one.

If \(S_n(c)\) is unbounded, it tends to infinity by monotonicity. Thus \(u\) belongs to the closed orbit span of \(x\), which by invariance and cyclicity of \(u\) is all of \(H\). If \(S_n(c)\) is bounded by \(C\), polynomial evaluation \(q(T)u\mapsto q(c)\) has norm at most \(\sqrt C\) by the same Cauchy–Schwarz inequality. It extends from the dense polynomial vectors to a continuous linear functional \(f\), with \(f(u)=1\) and \(f(Tv)=cf(v)\) by continuity. In fact,
\[
\overline{\operatorname{span}}\{T^jx:j\ge0\}
=\overline{\operatorname{ran}(T-cI)}
=\ker f.
\]
The first equality follows by applying \(T-cI\) to the dense orbit span of \(u\) and using commutation with \(T\). For the second, \(f\) annihilates the range; conversely, if \(q_k(T)u\to v\in\ker f\), then \(q_k(c)\to0\), and \(q_k(T)u-q_k(c)u\) lies in the range by polynomial division and tends to \(v\). This kernel is a proper hyperplane and is nonzero since \(H\) is infinite-dimensional. By Riesz representation such an \(f\) gives a \(\bar c\)-eigenvector of \(T^*\). Conversely, a \(\bar c\)-eigenvector gives a nonzero eigenfunctional, which cannot vanish at \(u\) since it would then vanish on every iterate. After normalization it annihilates the seed orbit, so that orbit is not dense.

**Why the screen cannot decide \(P\).** Take \(T\) to be multiplication by \(t\) on \(L^2([-2,2],\sqrt{4-t^2}\,dt/(2\pi))\), with \(u=1\). The polynomials are dense by uniform polynomial approximation and density of continuous functions in \(L^2\), so \(u\) is cyclic. Here \(p_0=1,\ p_1=t,\ p_{j+2}=tp_{j+1}-p_j\): substituting \(t=2\cos\theta\) turns the measure into \(2\sin^2\theta\,d\theta/\pi\) and gives \(p_j(2\cos\theta)=\sin((j+1)\theta)/\sin\theta\) by the recurrence. Sine orthogonality thus gives precisely the required orthonormal polynomials.

For **every complex** \(c\), the recurrence preserves \(p_{j+1}(c)^2-p_j(c)p_{j+2}(c)=1\): substitution reduces the expression to the preceding one, and its initial value is \(c^2-(c^2-1)=1\). Taking absolute values and using \(2ab\le a^2+b^2\) gives
\[
2\le |p_j(c)|^2+2|p_{j+1}(c)|^2+|p_{j+2}(c)|^2.
\]
Summing for \(0\le j<N\) gives \(S_N(c)\ge N/2\), hence \(d_N((T-cI)u)^2\le 2/N\) for \(N\ge1\). Nevertheless, the functions supported on \([-2,0]\) form a proper nonzero closed invariant subspace: it is the kernel of multiplication by \(\mathbf 1_{(0,2]}\), and both halves have positive measure. Divergence at every \(c\) is therefore necessary for a counterexample to \(P\), but not sufficient. The obstruction is not slow convergence or insufficient finite computation; it is the restriction to linear seeds.

**Lean results.** The following proof texts compiled in the indicated runs. The finite interpolation lemmas and the bounded-sums criterion were checked separately: `linear_seed_bounded_sums_iff_proper` takes the finite minimum identity as `hmin`, rather than constructing the orthonormal polynomials for an arbitrary `T`. The multiplication-operator realization above is a mathematical argument, not a claimed Lean formalization. The failed runs concerned an underdetermined inner-product scalar, unavailable lemma names, and a real-to-complex nonzero cast; the successful proofs use an explicit complex inner product and `congrArg Complex.re`. No axiom audit of these auxiliary results was reported.

```lean
theorem orbitClosure_linear_seed_eq_closed_range
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (u : H) (hu : orbitClosure T u = ⊤) (c : ℂ) :
    orbitClosure T (T u - c • u) =
      (LinearMap.range (T.toLinearMap - c • LinearMap.id)).topologicalClosure := by
  let A : H →L[ℂ] H := T - c • ContinuousLinearMap.id ℂ H
  have hcomm (v : H) : A (T v) = T (A v) := by
    change T (T v) - c • T v = T (T v - c • v)
    simp
  change orbitClosure T (A u) = (LinearMap.range A.toLinearMap).topologicalClosure
  apply le_antisymm
  · apply orbitClosure_le_of_iterates_mem
    · exact isClosed_closure
    · intro n
      change ((T : H → H)^[n]) (A u) ∈ closure (LinearMap.range A.toLinearMap : Set H)
      apply subset_closure
      change ∃ v : H, A v = ((T : H → H)^[n]) (A u)
      induction n with
      | zero => exact ⟨u, rfl⟩
      | succ n ih =>
        obtain ⟨v, hv⟩ := ih
        exact ⟨T v, by rw [hcomm, hv, Function.iterate_succ_apply']⟩
  · let M := orbitClosure T (A u)
    have hpre : orbitClosure T u ≤ M.comap A.toLinearMap := by
      apply orbitClosure_le_of_invariant
      · exact (orbitClosure_closed T (A u)).preimage A.continuous
      · intro v hv
        change A (T v) ∈ M
        rw [hcomm]
        exact orbitClosure_invariant T (A u) hv
      · exact iterate_mem_orbitClosure T (A u) 0
    rw [hu] at hpre
    change closure (LinearMap.range A.toLinearMap : Set H) ⊆ (M : Set H)
    refine closure_minimal ?_ (orbitClosure_closed T (A u))
    rintro y ⟨v, rfl⟩
    exact hpre (show v ∈ (⊤ : Submodule ℂ H) from trivial)

theorem least_norm_interpolant
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (k : E) (hk : k ≠ 0) :
    IsLeast {r : ℝ | ∃ v : E, inner ℂ k v = 1 ∧ ‖v‖ = r} ‖k‖⁻¹ := by
  have hp : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hkk : inner ℂ k k ≠ 0 := by simpa using hk
  constructor
  · refine ⟨(inner ℂ k k)⁻¹ • k, ?_, ?_⟩
    · rw [inner_smul_right, inv_mul_cancel₀ hkk]
    · rw [norm_smul, norm_inv, inner_self_eq_norm_sq_to_K]
      simp [sq, hp.ne']
  · rintro r ⟨v, hv, rfl⟩
    have h : ‖inner ℂ k v‖ ≤ ‖k‖ * ‖v‖ := norm_inner_le_norm k v
    rw [hv, norm_one] at h
    rw [← one_div, div_le_iff₀ hp]
    simpa [mul_comm] using h

theorem least_norm_onb_interpolant
    {E ι : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (e : OrthonormalBasis ι ℂ E)
    (L : E →L[ℂ] ℂ) (hL : L ≠ 0) :
    IsLeast {r : ℝ | ∃ v : E, L v = 1 ∧ ‖v‖ = r}
      (Real.sqrt (∑ i, ‖L (e i)‖ ^ 2))⁻¹ := by
  let k := (InnerProductSpace.toDual ℂ E).symm L
  have hLk : (InnerProductSpace.toDual ℂ E) k = L :=
    (InnerProductSpace.toDual ℂ E).apply_symm_apply L
  have hrepr (v : E) : inner ℂ k v = L v := by
    change ((InnerProductSpace.toDual ℂ E) k) v = L v
    rw [hLk]
  have hk : k ≠ 0 := by
    intro hz
    exact hL (by simpa [hz] using hLk.symm)
  have hnorm : ‖k‖ = Real.sqrt (∑ i, ‖L (e i)‖ ^ 2) := calc
    ‖k‖ = ‖e.repr k‖ := (e.repr.norm_map k).symm
    _ = _ := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [e.repr_apply_apply, ← hrepr, norm_inner_symm]
  simpa only [hrepr, hnorm] using least_norm_interpolant k hk

theorem consecutive_difference_span_eq_ker
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} (b : Fin (m + 1) → E)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤)
    (c : ℂ) (L : E →ₗ[ℂ] ℂ) (heval : ∀ i, L (b i) = c ^ (i : ℕ)) :
    Submodule.span ℂ (Set.range fun i : Fin m => b i.succ - c • b i.castSucc) =
      LinearMap.ker L := by
  let D := Submodule.span ℂ (Set.range fun i : Fin m => b i.succ - c • b i.castSucc)
  change D = LinearMap.ker L
  have hd (i : Fin m) : b i.succ - c • b i.castSucc ∈ D :=
    Submodule.subset_span ⟨i, rfl⟩
  have ht (i : Fin (m + 1)) : b i - c ^ (i : ℕ) • b 0 ∈ D := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      simpa only [smul_sub, smul_smul, sub_add_sub_cancel, Fin.val_castSucc,
        Fin.val_succ, pow_succ'] using D.add_mem (hd i) (D.smul_mem c ih)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change L (b i.succ - c • b i.castSucc) = 0
    simp [heval, pow_succ']
  · let A : E →ₗ[ℂ] E := LinearMap.id - L.smulRight (b 0)
    have hpre : Submodule.span ℂ (Set.range b) ≤ D.comap A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change b i - L (b i) • b 0 ∈ D
      rw [heval]
      exact ht i
    rw [hspan] at hpre
    intro v hv
    have h := hpre (show v ∈ (⊤ : Submodule ℂ E) from trivial)
    change v - L v • b 0 ∈ D at h
    change L v = 0 at hv
    simpa [hv] using h

theorem finite_residuals_eq_eval_fiber
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} (b : Fin (m + 1) → E)
    (hspan : Submodule.span ℂ (Set.range b) = ⊤)
    (c : ℂ) (L : E →ₗ[ℂ] ℂ) (heval : ∀ i, L (b i) = c ^ (i : ℕ)) :
    (fun w => b 0 - w) ''
        (Submodule.span ℂ (Set.range fun i : Fin m => b i.succ - c • b i.castSucc) : Set E) =
      {v | L v = 1} := by
  rw [consecutive_difference_span_eq_ker b hspan c L heval]
  have h0 : L (b 0) = 1 := by simpa using heval 0
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    change L w = 0 at hw
    change L (b 0 - w) = 1
    rw [map_sub, h0, hw, sub_zero]
  · intro hv
    change L v = 1 at hv
    refine ⟨b 0 - v, ?_, by abel⟩
    change L (b 0 - v) = 0
    rw [map_sub, h0, hv, sub_self]

theorem chebyshev_seed_screen_growth
    (c : ℂ) (p : ℕ → ℂ) (h0 : p 0 = 1) (h1 : p 1 = c)
    (hr : ∀ j, p (j + 2) = c * p (j + 1) - p j) (N : ℕ) :
    (N : ℝ) ≤ 2 * ∑ j ∈ Finset.range (N + 2), ‖p j‖ ^ 2 := by
  have hdet (j : ℕ) : p (j + 1) ^ 2 - p j * p (j + 2) = 1 := by
    induction j with
    | zero =>
      rw [hr 0]
      norm_num [h0, h1] <;> ring
    | succ j ih =>
      calc
        _ = p (j + 1) ^ 2 - p j * p (j + 2) := by
          rw [hr (j + 1), hr j]
          ring
        _ = 1 := ih
  have hlocal (j : ℕ) :
      2 ≤ ‖p j‖ ^ 2 + 2 * ‖p (j + 1)‖ ^ 2 + ‖p (j + 2)‖ ^ 2 := by
    have h := norm_sub_le (p (j + 1) ^ 2) (p j * p (j + 2))
    rw [hdet j, norm_one, norm_pow, norm_mul] at h
    nlinarith [sq_nonneg (‖p j‖ - ‖p (j + 2)‖)]
  have hsum (n : ℕ) :
      2 * (n : ℝ) + ‖p n‖ ^ 2 + 3 * ‖p (n + 1)‖ ^ 2 ≤
        4 * ∑ j ∈ Finset.range (n + 2), ‖p j‖ ^ 2 := by
    induction n with
    | zero =>
      norm_num [Finset.sum_range_succ, h0, h1] <;> nlinarith [sq_nonneg ‖c‖]
    | succ n ih =>
      rw [show n.succ + 2 = (n + 2) + 1 by omega, Finset.sum_range_succ]
      push_cast
      linarith [hlocal n]
  linarith [hsum N, sq_nonneg ‖p N‖, sq_nonneg ‖p (N + 1)‖]

theorem normalized_annihilator_of_notMem
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) (u : H) (hu : u ∉ M) :
    ∃ f : H →L[ℂ] ℂ, f u = 1 ∧ M ≤ LinearMap.ker f.toLinearMap := by
  let _ : IsClosed (M : Set H) := hM
  have hq : M.mkQL u ≠ 0 := fun h => hu ((Submodule.Quotient.mk_eq_zero M).mp h)
  have hn : ‖M.mkQL u‖ ≠ 0 := (norm_pos_iff.mpr hq).ne'
  obtain ⟨g, _, hg⟩ := exists_dual_vector ℂ (M.mkQL u) hn
  have hgu : g (M.mkQL u) ≠ 0 := by
    rw [hg]
    change ((‖M.mkQL u‖ : ℝ) : ℂ) ≠ 0
    exact fun h => hn (congrArg Complex.re h)
  refine ⟨(g (M.mkQL u))⁻¹ • (g.comp M.mkQL), ?_, ?_⟩
  · change (g (M.mkQL u))⁻¹ * g (M.mkQL u) = 1
    exact inv_mul_cancel₀ hgu
  · intro v hv
    have hz : M.mkQL v = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hv
    change (g (M.mkQL u))⁻¹ * g (M.mkQL v) = 0
    rw [hz, map_zero, mul_zero]

theorem linear_seed_eq_eigenfunctional_ker
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (u : H) (hu : orbitClosure T u = ⊤) (c : ℂ)
    (f : H →L[ℂ] ℂ) (hfu : f u = 1) (hf : ∀ v : H, f (T v) = c * f v) :
    orbitClosure T (T u - c • u) = LinearMap.ker f.toLinearMap := by
  let M := orbitClosure T (T u - c • u)
  have hx : T u - c • u ∈ M := iterate_mem_orbitClosure T _ 0
  have hi (v : H) (hv : v ∈ M) : T v ∈ M := orbitClosure_invariant T _ hv
  change M = LinearMap.ker f.toLinearMap
  apply le_antisymm
  · apply orbitClosure_le_of_invariant
    · exact f.isClosed_ker
    · intro v hv
      change f v = 0 at hv
      change f (T v) = 0
      rw [hf, hv, mul_zero]
    · change f (T u - c • u) = 0
      simp [hf]
  · let B : H →L[ℂ] H := ContinuousLinearMap.id ℂ H - f.smulRight u
    have hpre : orbitClosure T u ≤ M.comap B.toLinearMap := by
      apply orbitClosure_le_of_invariant
      · exact (orbitClosure_closed T _).preimage B.continuous
      · intro v hv
        change v - f v • u ∈ M at hv
        change T v - f (T v) • u ∈ M
        simpa [hf, smul_sub, smul_smul, mul_comm (f v) c] using
          M.add_mem (hi _ hv) (M.smul_mem (f v) hx)
      · change u - f u • u ∈ M
        simp [hfu]
    rw [hu] at hpre
    intro v hv
    change f v = 0 at hv
    have h : v - f v • u ∈ M := hpre (show v ∈ (⊤ : Submodule ℂ H) from trivial)
    simpa [hv] using h

theorem proper_linear_seed_iff_normalized_eigenfunctional
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (u : H) (hu : orbitClosure T u = ⊤) (c : ℂ) :
    orbitClosure T (T u - c • u) ≠ ⊤ ↔
      ∃ f : H →L[ℂ] ℂ, f u = 1 ∧ ∀ v : H, f (T v) = c * f v := by
  let M := orbitClosure T (T u - c • u)
  let A : H →L[ℂ] H := T - c • ContinuousLinearMap.id ℂ H
  have hcomm (v : H) : A (T v) = T (A v) := by
    change T (T v) - c • T v = T (T v - c • v)
    simp
  constructor
  · intro hp
    have huM : u ∉ M := by
      intro hx
      have h := orbitClosure_le_of_invariant T u M (orbitClosure_closed T _)
        (fun v hv => orbitClosure_invariant T _ hv) hx
      rw [hu] at h
      exact hp (le_antisymm le_top h)
    obtain ⟨f, hfu, hfM⟩ :=
      normalized_annihilator_of_notMem M (orbitClosure_closed T _) u huM
    have hpre : orbitClosure T u ≤ M.comap A.toLinearMap := by
      apply orbitClosure_le_of_invariant
      · exact (orbitClosure_closed T _).preimage A.continuous
      · intro v hv
        change A (T v) ∈ M
        rw [hcomm]
        exact orbitClosure_invariant T _ hv
      · exact iterate_mem_orbitClosure T (T u - c • u) 0
    rw [hu] at hpre
    refine ⟨f, hfu, fun v => ?_⟩
    have hv : A v ∈ M := hpre (show v ∈ (⊤ : Submodule ℂ H) from trivial)
    have hz : f (T v - c • v) = 0 := hfM hv
    simpa [sub_eq_zero] using hz
  · rintro ⟨f, hfu, hf⟩
    rw [linear_seed_eq_eigenfunctional_ker T u hu c f hfu hf]
    intro heq
    have hv : u ∈ LinearMap.ker f.toLinearMap := by rw [heq]; trivial
    exact one_ne_zero (hfu.symm.trans hv)

theorem linear_seed_bounded_sums_iff_proper
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (u : H) (hu : orbitClosure T u = ⊤) (c : ℂ)
    (S : ℕ → ℝ) (hpos : ∀ n, 0 < S n)
    (hmin : ∀ n : ℕ, IsLeast
      {r : ℝ | ∃ w ∈ Submodule.span ℂ (Set.range fun i : Fin (n + 1) =>
        ((T : H → H)^[i.val]) (T u - c • u)), ‖u - w‖ ^ 2 = r} (S n)⁻¹) :
    (∃ C : ℝ, ∀ n, S n ≤ C) ↔ orbitClosure T (T u - c • u) ≠ ⊤ := by
  let x := T u - c • u
  let K (n : ℕ) := Submodule.span ℂ
    (Set.range fun i : Fin (n + 1) => ((T : H → H)^[i.val]) x)
  change ∀ n : ℕ, IsLeast {r : ℝ | ∃ w ∈ K n, ‖u - w‖ ^ 2 = r} (S n)⁻¹ at hmin
  change _ ↔ orbitClosure T x ≠ ⊤
  have hKs (n : ℕ) : K n ≤ orbitSpan T x := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, rfl⟩
  have hmono : Monotone K := by
    intro n m hnm
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ hnm)⟩, rfl⟩
  let U : Submodule ℂ H :=
    { carrier := {v | ∃ n, v ∈ K n}
      zero_mem' := ⟨0, (K 0).zero_mem⟩
      add_mem' := by
        rintro v w ⟨n, hn⟩ ⟨m, hm⟩
        exact ⟨max n m, (K (max n m)).add_mem
          (hmono (le_max_left n m) hn) (hmono (le_max_right n m) hm)⟩
      smul_mem' := by
        rintro a v ⟨n, hn⟩
        exact ⟨n, (K n).smul_mem a hn⟩ }
  have hsU : orbitSpan T x ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    apply Submodule.subset_span
    exact ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩
  constructor
  · rintro ⟨C, hC⟩ heq
    have hCpos : 0 < C := lt_of_lt_of_le (hpos 0) (hC 0)
    have hs : (orbitSpan T x : Set H) ⊆ {w : H | C⁻¹ ≤ ‖u - w‖ ^ 2} := by
      intro w hw
      obtain ⟨n, hn⟩ : ∃ n, w ∈ K n := hsU hw
      have hlow : (S n)⁻¹ ≤ ‖u - w‖ ^ 2 := (hmin n).2 ⟨w, hn, rfl⟩
      have hinv : C⁻¹ ≤ (S n)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le (hpos n) (hC n)
      exact hinv.trans hlow
    have hc : IsClosed {w : H | C⁻¹ ≤ ‖u - w‖ ^ 2} :=
      isClosed_le continuous_const (by fun_prop)
    have hucl : u ∈ closure (orbitSpan T x : Set H) := by
      change u ∈ orbitClosure T x
      rw [heq]
      trivial
    have hh : C⁻¹ ≤ ‖u - u‖ ^ 2 := closure_minimal hs hc hucl
    exact (not_le_of_gt (inv_pos.mpr hCpos)) (by simpa using hh)
  · intro hp
    have hnot : u ∉ closure (orbitSpan T x : Set H) := by
      intro hm
      have h := orbitClosure_le_of_invariant T u (orbitClosure T x)
        (orbitClosure_closed T x) (fun v hv => orbitClosure_invariant T x hv) hm
      rw [hu] at h
      exact hp (le_antisymm le_top h)
    obtain ⟨ε, hε, hfar⟩ :
        ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ orbitSpan T x, ε ≤ dist u w := by
      by_contra! hn
      apply hnot
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨w, hw, hd⟩ := hn ε hε
      exact ⟨w, hw, by simpa only [dist_comm] using hd⟩
    refine ⟨(ε ^ 2)⁻¹, fun n => ?_⟩
    obtain ⟨w, hw, hr⟩ := (hmin n).1
    have hd : ε ≤ ‖u - w‖ := by
      simpa only [dist_eq_norm] using hfar w (hKs n hw)
    have hsq : ε ^ 2 ≤ (S n)⁻¹ := by
      rw [← hr]
      exact pow_le_pow_left₀ hε.le hd 2
    simpa only [one_div, inv_inv] using
      one_div_le_one_div_of_le (show 0 < ε ^ 2 by positivity) hsq
```
