import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


-- from e01/library/l00
section Orbit

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def orbitSpan (T : H →L[ℂ] H) (x : H) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun n : ℕ => ((T : H → H)^[n]) x)

def orbitClosure (T : H →L[ℂ] H) (x : H) : Submodule ℂ H :=
  (orbitSpan T x).topologicalClosure

theorem orbitClosure_closed (T : H →L[ℂ] H) (x : H) :
    IsClosed (orbitClosure T x : Set H) := by
  change IsClosed (closure (orbitSpan T x : Set H))
  exact isClosed_closure

theorem iterate_mem_orbitClosure (T : H →L[ℂ] H) (x : H) (n : ℕ) :
    ((T : H → H)^[n]) x ∈ orbitClosure T x := by
  change ((T : H → H)^[n]) x ∈ closure (orbitSpan T x : Set H)
  apply subset_closure
  change ((T : H → H)^[n]) x ∈
    Submodule.span ℂ (Set.range fun k : ℕ => ((T : H → H)^[k]) x)
  exact Submodule.subset_span ⟨n, rfl⟩

theorem orbitClosure_le_of_iterates_mem (T : H →L[ℂ] H) (x : H)
    (M : Submodule ℂ H) (hclosed : IsClosed (M : Set H))
    (hm : ∀ n : ℕ, ((T : H → H)^[n]) x ∈ M) : orbitClosure T x ≤ M := by
  have hs : orbitSpan T x ≤ M := by
    apply Submodule.span_le.mpr
    rintro y ⟨n, rfl⟩
    exact hm n
  exact closure_minimal (show (orbitSpan T x : Set H) ⊆ (M : Set H) from hs) hclosed

theorem orbitClosure_invariant (T : H →L[ℂ] H) (x : H) :
    orbitClosure T x ≤ (orbitClosure T x).comap T.toLinearMap := by
  apply orbitClosure_le_of_iterates_mem
  · exact (orbitClosure_closed T x).preimage T.continuous
  · intro n
    change T (((T : H → H)^[n]) x) ∈ orbitClosure T x
    rw [← Function.iterate_succ_apply' (T : H → H) n x]
    exact iterate_mem_orbitClosure T x (n + 1)

theorem orbitClosure_le_of_invariant (T : H →L[ℂ] H) (x : H)
    (M : Submodule ℂ H) (hclosed : IsClosed (M : Set H))
    (hinv : ∀ y ∈ M, T y ∈ M) (hx : x ∈ M) : orbitClosure T x ≤ M := by
  apply orbitClosure_le_of_iterates_mem T x M hclosed
  intro n
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hinv _ ih

theorem exists_invariant_iff_exists_noncyclic (T : H →L[ℂ] H) :
    (∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M) ↔
    ∃ x : H, x ≠ 0 ∧ orbitClosure T x ≠ ⊤ := by
  constructor
  · rintro ⟨M, hclosed, hbot, htop, hinv⟩
    obtain ⟨x, hxM, hx⟩ : ∃ x ∈ M, x ≠ (0 : H) := by
      by_contra! h
      apply hbot
      refine le_antisymm ?_ bot_le
      intro y hy
      simpa using h y hy
    refine ⟨x, hx, ?_⟩
    intro heq
    have hle := orbitClosure_le_of_invariant T x M hclosed hinv hxM
    rw [heq] at hle
    exact htop (le_antisymm le_top hle)
  · rintro ⟨x, hx, hproper⟩
    refine ⟨orbitClosure T x, orbitClosure_closed T x, ?_, hproper, ?_⟩
    · intro heq
      have hm : x ∈ orbitClosure T x := iterate_mem_orbitClosure T x 0
      rw [heq] at hm
      exact hx (by simpa using hm)
    · intro y hy
      exact orbitClosure_invariant T x hy

theorem no_invariant_iff_all_nonzero_cyclic (T : H →L[ℂ] H) :
    (¬ ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M) ↔
    ∀ x : H, x ≠ 0 → orbitClosure T x = ⊤ := by
  rw [exists_invariant_iff_exists_noncyclic T]
  constructor
  · intro hn x hx
    by_contra hp
    exact hn ⟨x, hx, hp⟩
  · rintro hall ⟨x, hx, hp⟩
    exact hp (hall x hx)

end Orbit

theorem P_iff_exists_noncyclic :
    P ↔ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
      ∃ x : H, x ≠ 0 ∧ orbitClosure T x ≠ ⊤ := by
  constructor
  · intro h H _ _ _ _ hdim T
    exact (exists_invariant_iff_exists_noncyclic T).mp (h H hdim T)
  · intro h H _ _ _ _ hdim T
    exact (exists_invariant_iff_exists_noncyclic T).mpr (h H hdim T)

-- from e02/library/l00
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

-- from e02/library/l01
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

-- from e02/library/l02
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

-- from e02/library/l05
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

-- from e02/library/l06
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

-- from e02/library/l07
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

-- from e02/library/l08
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

-- from e02/library/l09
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

-- from e04/library/l00
open Filter in
theorem orbitClosure_le_ker_of_covering_resolvents
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) (f : H →L[ℂ] ℂ)
    (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ z, z ∈ U ∨ z ∈ V) (hfar : U ∈ cocompact ℂ)
    (F : ℂ → H) (G : ℂ → (H →L[ℂ] ℂ))
    (hF : ∀ z ∈ U, DifferentiableAt ℂ F z)
    (hG : ∀ z ∈ V, DifferentiableAt ℂ G z)
    (hsol : ∀ z ∈ U, T (F z) - z • F z = x)
    (hdual : ∀ z ∈ V, ∀ y : H, G z (T y - z • y) = f y)
    (hdec : Tendsto F (cocompact ℂ) (nhds 0)) :
    orbitClosure T x ≤ LinearMap.ker f.toLinearMap := by
  classical
  let s (z : ℂ) := if z ∈ U then f (F z) else G z x
  have hagree (z : ℂ) (hu : z ∈ U) (hv : z ∈ V) : f (F z) = G z x := by
    rw [← hdual z hv (F z), hsol z hu]
  have hs : Differentiable ℂ s := by
    intro z
    by_cases hz : z ∈ U
    · apply (f.differentiableAt.comp z (hF z hz)).congr_of_eventuallyEq
      filter_upwards [hU.eventually_mem hz] with w hw
      simp [s, hw]
    · have hv := (hcover z).resolve_left hz
      apply (((ContinuousLinearMap.apply ℂ ℂ x).differentiableAt).comp z
        (hG z hv)).congr_of_eventuallyEq
      filter_upwards [hV.eventually_mem hv] with w hw
      change s w = G w x
      by_cases hu : w ∈ U
      · simpa [s, hu] using hagree w hu hw
      · simp [s, hu]
  have decay (g : H →L[ℂ] ℂ) :
      Tendsto (fun z => g (F z)) (cocompact ℂ) (nhds 0) := by
    simpa only [Function.comp_def, map_zero] using
      (g.continuous.tendsto (0 : H)).comp hdec
  have hsdec : Tendsto s (cocompact ℂ) (nhds 0) := by
    apply (decay f).congr'
    filter_upwards [hfar] with z hz
    simp [s, hz]
  have hzero (z : ℂ) (hz : z ∈ U) : f (F z) = 0 := by
    simpa [s, hz] using hs.apply_eq_of_tendsto_cocompact z hsdec
  have hstep (g : H →L[ℂ] ℂ) (hg : ∀ z ∈ U, g (F z) = 0)
      (z : ℂ) (hz : z ∈ U) : (g.comp T) (F z) = g x := by
    calc
      (g.comp T) (F z) = g (T (F z) - z • F z) := by simp [hg z hz]
      _ = g x := congrArg g (hsol z hz)
  have anchor (g : H →L[ℂ] ℂ) (hg : ∀ z ∈ U, g (F z) = 0) : g x = 0 := by
    have heq : (fun z => (g.comp T) (F z)) =ᶠ[cocompact ℂ] (fun _ : ℂ => g x) := by
      filter_upwards [hfar] with z hz
      exact hstep g hg z hz
    exact tendsto_nhds_unique tendsto_const_nhds ((decay (g.comp T)).congr' heq)
  have moment (n : ℕ) (g : H →L[ℂ] ℂ) (hg : ∀ z ∈ U, g (F z) = 0) :
      g (((T : H → H)^[n]) x) = 0 := by
    induction n generalizing g with
    | zero => exact anchor g hg
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih (g.comp T) (fun z hz => (hstep g hg z hz).trans (anchor g hg))
  exact orbitClosure_le_of_iterates_mem T x _ f.isClosed_ker (fun n => moment n f hzero)

-- from e04/library/l01
theorem disk_preimages_coherent {E : Type} (A : E → E) (hA : Function.Injective A)
    (x : E) (v : ℕ → E) (hv : ∀ n : ℕ, (A^[n]) (v n) = x) :
    v 0 = x ∧ ∀ n : ℕ, A (v (n + 1)) = v n := by
  refine ⟨hv 0, fun n => (hA.iterate n) ?_⟩
  calc
    (A^[n]) (A (v (n + 1))) = (A^[n + 1]) (v (n + 1)) := by
      rw [Function.iterate_succ_apply]
    _ = x := hv (n + 1)
    _ = (A^[n]) (v n) := (hv n).symm

theorem disk_series_summable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (d : ℂ) (u : ℕ → E) (C b : ℝ) (hb : 0 ≤ b)
    (hd : ‖d‖ * b < 1) (hu : ∀ n, ‖u n‖ ≤ C * b ^ n) :
    Summable (fun n : ℕ => d ^ n • u n) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg (norm_nonneg d) hb) hd).mul_left C)
  intro n
  calc
    ‖d ^ n • u n‖ = ‖d‖ ^ n * ‖u n‖ := by rw [norm_smul, norm_pow]
    _ ≤ ‖d‖ ^ n * (C * b ^ n) :=
      mul_le_mul_of_nonneg_left (hu n) (pow_nonneg (norm_nonneg d) n)
    _ = C * (‖d‖ * b) ^ n := by rw [mul_pow]; ring

theorem disk_preimages_resolve {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (hA : Function.Injective A)
    (x : E) (v : ℕ → E) (hv : ∀ n : ℕ, ((A : E → E)^[n]) (v n) = x)
    (C b : ℝ) (hb : 0 ≤ b) (hn : ∀ n, ‖v n‖ ≤ C * b ^ n)
    (d : ℂ) (hd : ‖d‖ * b < 1) :
    let w := ∑' n : ℕ, d ^ n • v (n + 1)
    A w - d • w = x := by
  obtain ⟨hzero, hstep⟩ := disk_preimages_coherent A hA x v hv
  have hs := disk_series_summable d v C b hb hd hn
  have ht := disk_series_summable d (fun n => v (n + 1)) (C * b) b hb hd (fun n => by
    calc
      ‖v (n + 1)‖ ≤ C * b ^ (n + 1) := hn (n + 1)
      _ = C * b * b ^ n := by rw [pow_succ]; ring)
  let w := ∑' n : ℕ, d ^ n • v (n + 1)
  let B : E →L[ℂ] E := d • ContinuousLinearMap.id ℂ E
  have hscale : d • w = ∑' n : ℕ, d ^ (n + 1) • v (n + 1) := by
    calc
      d • w = B w := rfl
      _ = ∑' n : ℕ, B (d ^ n • v (n + 1)) := B.map_tsum ht
      _ = _ := by
        apply tsum_congr
        intro n
        change d • (d ^ n • v (n + 1)) = _
        rw [smul_smul, pow_succ']
  change A w - d • w = x
  apply sub_eq_iff_eq_add.mpr
  calc
    A w = ∑' n : ℕ, A (d ^ n • v (n + 1)) := A.map_tsum ht
    _ = ∑' n : ℕ, d ^ n • v n := by simp only [map_smul, hstep]
    _ = d ^ 0 • v 0 + ∑' n : ℕ, d ^ (n + 1) • v (n + 1) := hs.tsum_eq_zero_add
    _ = x + d • w := by rw [← hscale, hzero]; simp

-- from e04/library/l02
open Filter Topology

theorem mixed_filter_limit_certificate
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T F : H →L[ℂ] H) (A : ℕ → H →L[ℂ] H)
    (hcomm : ∀ i x, A i (T x) = T (A i x))
    (hlim : ∀ (f : H →L[ℂ] ℂ) (x : H),
      Tendsto (fun i => f (A i x)) atTop (𝓝 (f (F x))))
    (hmix : ∀ (f : H →L[ℂ] ℂ) (x : H) (ε : ℝ), 0 < ε →
      ∀ᶠ i in atTop, ∀ᶠ j in atTop, ‖f (A i (A j x))‖ ≤ ε)
    (g : H →L[ℂ] ℂ) (u : H) (hanchor : g (F u) ≠ 0) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  have sep {a b : H} (hab : ∀ f : H →L[ℂ] ℂ, f a = f b) : a = b := by
    by_contra hn
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    obtain ⟨f, _, hf⟩ := exists_dual_vector ℂ (a - b) hp.ne'
    rw [map_sub, hab f, sub_self] at hf
    exact hp.ne' (by simpa using (congrArg Complex.re hf).symm)
  have hc (x : H) : F (T x) = T (F x) := by
    apply sep
    intro f
    apply tendsto_nhds_unique (hlim f (T x))
    simpa only [hcomm, ContinuousLinearMap.comp_apply] using hlim (f.comp T) x
  have hs (x : H) : F (F x) = 0 := by
    apply sep
    intro f
    rw [map_zero]
    apply norm_eq_zero.mp
    by_contra hn
    have hp : 0 < ‖f (F (F x))‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    let ε := ‖f (F (F x))‖ / 2
    have hle : ‖f (F (F x))‖ ≤ ε := by
      apply le_of_tendsto (hlim f (F x)).norm
      filter_upwards [hmix f x ε (half_pos hp)] with i hi
      exact le_of_tendsto (hlim (f.comp (A i)) x).norm hi
    dsimp [ε] at hle
    linarith
  have hFu : F u ≠ 0 := fun h => hanchor (by rw [h, map_zero])
  refine ⟨LinearMap.ker F.toLinearMap, F.isClosed_ker, ?_, ?_, ?_⟩
  · intro he
    have hm : F u ∈ LinearMap.ker F.toLinearMap := hs u
    rw [he] at hm
    exact hFu (by simpa using hm)
  · intro he
    apply hFu
    have hm : u ∈ LinearMap.ker F.toLinearMap := by rw [he]; trivial
    exact hm
  · intro x hx
    change F x = 0 at hx
    change F (T x) = 0
    rw [hc, hx, map_zero]

-- from e04/library/l03
theorem jordan_power_filter_estimate
    {E : Type} [NormedRing E] [NormedAlgebra ℂ E] [NormOneClass E]
    (U N : E) (hc : Commute U N) (hz : N * N = 0)
    (hu : ∀ k : ℕ, ‖U ^ k‖ ≤ 1) :
    (∀ k : ℕ, (U * (1 + N)) ^ k = U ^ k * (1 + (k : ℂ) • N)) ∧
    ∀ m n : ℕ,
      ‖((m : ℂ)⁻¹ • (U * (1 + N)) ^ m) * ((n : ℂ)⁻¹ • (U * (1 + N)) ^ n)‖ ≤
        (m : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (1 + ((m : ℝ) + n) * ‖N‖)) := by
  have hbin (k : ℕ) : (1 + N) ^ k = 1 + (k : ℂ) • N := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      simp only [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hz,
        smul_zero, add_zero, Nat.cast_succ, add_smul, one_smul] <;> abel
  have hp (k : ℕ) : (U * (1 + N)) ^ k = U ^ k * (1 + (k : ℂ) • N) := by
    rw [((Commute.one_right U).add_right hc).mul_pow, hbin]
  have hb (k : ℕ) : ‖(U * (1 + N)) ^ k‖ ≤ 1 + (k : ℝ) * ‖N‖ := by
    rw [hp]
    calc
      _ ≤ ‖U ^ k‖ * ‖1 + (k : ℂ) • N‖ := norm_mul_le _ _
      _ ≤ 1 * ‖1 + (k : ℂ) • N‖ := mul_le_mul_of_nonneg_right (hu k) (norm_nonneg _)
      _ ≤ _ := by simpa [norm_smul] using norm_add_le (1 : E) ((k : ℂ) • N)
  refine ⟨hp, fun m n => ?_⟩
  rw [smul_mul_assoc, mul_smul_comm, ← pow_add, norm_smul, norm_smul]
  simp only [norm_inv, Complex.norm_natCast]
  gcongr
  simpa only [Nat.cast_add] using hb (m + n)

-- from e04/library/l04
open Filter Topology

theorem contracting_tail_annihilator
    (b : ℕ → ℕ → ℂ) (z : ℕ → ℂ) (q : ℝ) (hq : q < 1)
    (hb : BddAbove (Set.range fun j => ‖z j‖))
    (hrow : ∀ j n, ∑ k ∈ Finset.range n, ‖b j k‖ ≤ q)
    (horth : ∀ j, Tendsto
      (fun n => ∑ k ∈ Finset.range n, b j k * z (j + k + 1))
      atTop (𝓝 (-z j))) :
    ∀ j, z j = 0 := by
  let S := sSup (Set.range fun j => ‖z j‖)
  have hz (j : ℕ) : ‖z j‖ ≤ S := le_csSup hb ⟨j, rfl⟩
  have hS : 0 ≤ S := (norm_nonneg _).trans (hz 0)
  have hstep (j : ℕ) : ‖z j‖ ≤ q * S := by
    have hlim := (horth j).norm
    rw [norm_neg] at hlim
    apply le_of_tendsto hlim
    apply Filter.Eventually.of_forall
    intro n
    calc
      _ ≤ ∑ k ∈ Finset.range n, ‖b j k * z (j + k + 1)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ‖b j k‖ * S := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hz _) (norm_nonneg _)
      _ = (∑ k ∈ Finset.range n, ‖b j k‖) * S := (Finset.sum_mul ..).symm
      _ ≤ q * S := mul_le_mul_of_nonneg_right (hrow j n) hS
  have hcontract : S ≤ q * S := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j, rfl⟩
    exact hstep j
  have hzero : S ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge hcontract) (by simpa using mul_lt_mul_of_pos_right hq h)
  exact fun j => norm_eq_zero.mp (le_antisymm ((hz j).trans hzero) (norm_nonneg _))

-- from e04/library/l05
theorem separator_of_nested_block_gap
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F : ℕ → Submodule ℂ H) (hF : Monotone F) (u : H)
    (δ : ℝ) (hδ : 0 < δ) (hgap : ∀ n, ∀ y ∈ F n, δ ≤ ‖u - y‖) :
    ∃ f : H →L[ℂ] ℂ, f u = 1 ∧ ∀ n, ∀ y ∈ F n, f y = 0 := by
  let U : Submodule ℂ H :=
    { carrier := {y | ∃ n, y ∈ F n}
      zero_mem' := ⟨0, (F 0).zero_mem⟩
      add_mem' := by
        rintro v w ⟨i, hi⟩ ⟨j, hj⟩
        exact ⟨max i j, (F _).add_mem (hF (le_max_left i j) hi)
          (hF (le_max_right i j) hj)⟩
      smul_mem' := by
        rintro a v ⟨i, hi⟩
        exact ⟨i, (F i).smul_mem a hi⟩ }
  have hs : (U : Set H) ⊆ {y : H | δ ≤ ‖u - y‖} := by
    rintro y ⟨i, hi⟩
    exact hgap i y hi
  have hc : IsClosed {y : H | δ ≤ ‖u - y‖} :=
    isClosed_le continuous_const (by fun_prop)
  have hu : u ∉ U.topologicalClosure := by
    intro hm
    have hh : δ ≤ ‖u - u‖ := closure_minimal hs hc hm
    exact hδ.not_ge (by simpa using hh)
  obtain ⟨f, hfu, hf⟩ :=
    normalized_annihilator_of_notMem U.topologicalClosure isClosed_closure u hu
  refine ⟨f, hfu, fun n y hy => ?_⟩
  apply hf
  exact subset_closure (show y ∈ U from ⟨n, hy⟩)

-- from e04/library/l06
theorem invariant_of_common_block_separator
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (x : ℕ → H) (a v : H) (hv : v ≠ 0)
    (δ C : ℝ) (hδ : 0 < δ) (hx : ∀ n, ‖x n‖ ≤ C)
    (ha : ∀ n, δ ≤ ‖inner ℂ a (x n)‖)
    (hblock : ∀ n k : ℕ, k ≤ n → inner ℂ v (((T : H → H)^[k]) (x n)) = 0) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ y ∈ M, T y ∈ M := by
  let S : Submodule ℂ H :=
    { carrier := {y | ∃ N : ℕ, ∀ n ≥ N, inner ℂ y (x n) = 0}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro y z ⟨i, hi⟩ ⟨j, hj⟩
        refine ⟨max i j, fun n hn => ?_⟩
        rw [inner_add_left, hi n ((le_max_left i j).trans hn),
          hj n ((le_max_right i j).trans hn), add_zero]
      smul_mem' := by
        rintro c y ⟨i, hi⟩
        exact ⟨i, fun n hn => by rw [inner_smul_left, hi n hn, mul_zero]⟩ }
  have hpair (k : ℕ) (z : H) :
      inner ℂ (((T.adjoint : H → H)^[k]) v) z =
        inner ℂ v (((T : H → H)^[k]) z) := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' (T.adjoint : H → H), T.adjoint_inner_left,
        ih, Function.iterate_succ_apply]
  have hs : orbitSpan T.adjoint v ≤ S := by
    apply Submodule.span_le.mpr
    rintro y ⟨k, rfl⟩
    exact ⟨k, fun n hn => (hpair k (x n)).trans (hblock n k hn)⟩
  let K := orbitClosure T.adjoint v
  have hclosed : IsClosed (K : Set H) := orbitClosure_closed _ _
  have hfar : (orbitSpan T.adjoint v : Set H) ⊆ {y : H | δ ≤ ‖a - y‖ * C} := by
    intro y hy
    obtain ⟨N, hN⟩ := hs hy
    calc
      δ ≤ ‖inner ℂ a (x N)‖ := ha N
      _ = ‖inner ℂ (a - y) (x N)‖ := by rw [inner_sub_left, hN N le_rfl, sub_zero]
      _ ≤ ‖a - y‖ * ‖x N‖ := norm_inner_le_norm _ _
      _ ≤ ‖a - y‖ * C := mul_le_mul_of_nonneg_left (hx N) (norm_nonneg _)
  have hc : IsClosed {y : H | δ ≤ ‖a - y‖ * C} :=
    isClosed_le continuous_const (by fun_prop)
  have hproper : K ≠ ⊤ := by
    intro h
    have hm : a ∈ K := by rw [h]; trivial
    have hh : δ ≤ ‖a - a‖ * C := closure_minimal hfar hc hm
    exact hδ.not_ge (by simpa using hh)
  haveI : IsClosed (K : Set H) := hclosed
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  refine ⟨Kᗮ, K.isClosed_orthogonal, fun h => hproper (Submodule.orthogonal_eq_bot_iff.mp h),
    ?_, ?_⟩
  · intro h
    have hm : v ∈ K := iterate_mem_orbitClosure T.adjoint v 0
    rw [(K.orthogonal_eq_top_iff).mp h] at hm
    exact hv (by simpa using hm)
  · intro y hy
    apply (K.mem_orthogonal _).mpr
    intro w hw
    rw [← T.adjoint_inner_left]
    exact (K.mem_orthogonal _).mp hy _ (orbitClosure_invariant T.adjoint v hw)

-- from e04/library/l07
theorem finite_constraints_preserve_dense_approximation
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Submodule ℂ E) (hd : ∀ z : E, z ∈ closure (D : Set E))
    (L : List (E →L[ℂ] ℂ)) (x : E) (hx : ∀ f ∈ L, f x = 0) :
    x ∈ closure {z : E | z ∈ D ∧ ∀ f ∈ L, f z = 0} := by
  induction L generalizing x with
  | nil => simpa using hd x
  | cons f L ih =>
    let S : Set E := {z | z ∈ D ∧ ∀ g ∈ L, g z = 0}
    have hkeep : x ∈ closure S := ih x (fun g hg => hx g (by simp [hg]))
    by_cases h : ∃ w ∈ S, f w ≠ 0
    · obtain ⟨w, hw, hfw⟩ := h
      obtain ⟨hwD, hwL⟩ := hw
      let B : E → E := fun z => z - (f z / f w) • w
      have hcont : Continuous B :=
        continuous_id.sub ((f.continuous.div_const _).smul continuous_const)
      have hBx : B x = x := by simp [B, hx f (by simp)]
      let A : Set E := {z | z ∈ D ∧ ∀ g ∈ f :: L, g z = 0}
      have hmaps : S ⊆ B ⁻¹' closure A := by
        intro z hz
        obtain ⟨hzD, hzL⟩ := hz
        apply subset_closure
        refine ⟨D.sub_mem hzD (D.smul_mem _ hwD), ?_⟩
        intro g hg
        rcases List.mem_cons.mp hg with hgf | hg
        · subst g
          simp only [B, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw, sub_self]
        · simp [B, hzL g hg, hwL g hg]
      have hmem : B x ∈ closure A :=
        closure_minimal hmaps (isClosed_closure.preimage hcont) hkeep
      rwa [hBx] at hmem
    · apply closure_mono ?_ hkeep
      intro z hz
      obtain ⟨hzD, hzL⟩ := hz
      refine ⟨hzD, fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with hgf | hg
      · subst g
        by_contra hf
        exact h ⟨z, ⟨hzD, hzL⟩, hf⟩
      · exact hzL g hg

-- from e04/library/l08
theorem finite_block_forces_residual_movement
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (a r : H) (ha : a ∈ orbitClosure T.adjoint r)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ x s : H, ‖x‖ ≤ 1 → δ ≤ ‖inner ℂ a x‖ →
      (∀ k : ℕ, k ≤ N → inner ℂ s (((T : H → H)^[k]) x) = 0) →
      ε ≤ ‖r - s‖ := by
  let good (A : H →L[ℂ] H) (N : ℕ) : Prop :=
    ∀ x s : H, (∀ k : ℕ, k ≤ N → inner ℂ s (((T : H → H)^[k]) x) = 0) →
      inner ℂ (A s) x = 0
  let D : Submodule ℂ H :=
    { carrier := {y | ∃ (N : ℕ) (A : H →L[ℂ] H), A r = y ∧ good A N}
      zero_mem' := ⟨0, 0, rfl, fun x s _ => by simp⟩
      add_mem' := by
        rintro y z ⟨i, A, rfl, hA⟩ ⟨j, B, rfl, hB⟩
        refine ⟨max i j, A + B, rfl, fun x s h => ?_⟩
        change inner ℂ (A s + B s) x = 0
        rw [inner_add_left, hA x s (fun k hk => h k (hk.trans (le_max_left i j))),
          hB x s (fun k hk => h k (hk.trans (le_max_right i j))), add_zero]
      smul_mem' := by
        rintro c y ⟨i, A, rfl, hA⟩
        refine ⟨i, c • A, rfl, fun x s h => ?_⟩
        change inner ℂ (c • A s) x = 0
        rw [inner_smul_left, hA x s h, mul_zero] }
  have powers (k : ℕ) : ∃ A : H →L[ℂ] H,
      (∀ z : H, A z = ((T.adjoint : H → H)^[k]) z) ∧
      ∀ s x : H, inner ℂ (A s) x = inner ℂ s (((T : H → H)^[k]) x) := by
    induction k with
    | zero => exact ⟨ContinuousLinearMap.id ℂ H, fun _ => rfl, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨A, hA, hp⟩ := ih
      refine ⟨T.adjoint.comp A, fun z => ?_, fun s x => ?_⟩
      · change T.adjoint (A z) = _
        rw [hA, Function.iterate_succ_apply']
      · change inner ℂ (T.adjoint (A s)) x = _
        rw [T.adjoint_inner_left, hp, Function.iterate_succ_apply]
  have hD : orbitSpan T.adjoint r ≤ D := by
    apply Submodule.span_le.mpr
    rintro z ⟨k, rfl⟩
    obtain ⟨A, hA, hp⟩ := powers k
    exact ⟨k, A, hA r, fun x s h => (hp s x).trans (h k le_rfl)⟩
  obtain ⟨y, hy, hdy⟩ := Metric.mem_closure_iff.mp
    (show a ∈ closure (orbitSpan T.adjoint r : Set H) from ha) (δ / 2) (half_pos hδ)
  obtain ⟨N, A, hAy, hA⟩ := hD hy
  have herr : ‖a - A r‖ < δ / 2 := by
    rw [hAy, ← dist_eq_norm]
    simpa only [dist_comm] using hdy
  refine ⟨N, (δ / 2) / (‖A‖ + 1), div_pos (half_pos hδ) (by positivity), ?_⟩
  intro x s hx hanc hblock
  have hs : inner ℂ (A s) x = 0 := hA x s hblock
  have hid : inner ℂ a x =
      inner ℂ (a - A r) x + inner ℂ (A (r - s)) x := by
    rw [map_sub, inner_sub_left, inner_sub_left, hs]
    ring
  have hbound : δ ≤ ‖a - A r‖ + ‖A‖ * ‖r - s‖ := calc
    δ ≤ ‖inner ℂ a x‖ := hanc
    _ = ‖inner ℂ (a - A r) x + inner ℂ (A (r - s)) x‖ := congrArg norm hid
    _ ≤ ‖inner ℂ (a - A r) x‖ + ‖inner ℂ (A (r - s)) x‖ := norm_add_le _ _
    _ ≤ ‖a - A r‖ * ‖x‖ + ‖A (r - s)‖ * ‖x‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖a - A r‖ * 1 + ‖A (r - s)‖ * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    _ ≤ _ := by
      simp only [mul_one]
      exact add_le_add le_rfl (A.le_opNorm _)
  apply (div_le_iff₀ (by positivity : 0 < ‖A‖ + 1)).mpr
  nlinarith [norm_nonneg (r - s)]

open Filter Topology MeasureTheory

noncomputable def dyadicCopies (W : ℕ → ℝ) (k : ℕ) : ℕ :=
  ⌈Real.log (W k) / Real.log 2⌉₊ + 3 * k

theorem dyadic_copies_width_and_attenuation
    (W : ℕ → ℝ) (hW : ∀ k, 1 ≤ W k)
    (hs : Summable fun k : ℕ => Real.log (W k) / (2 : ℝ) ^ k) :
    (Summable fun k : ℕ => (dyadicCopies W k : ℝ) / (2 : ℝ) ^ k) ∧
    ∀ k, W k * (1 / 2 : ℝ) ^ dyadicCopies W k ≤ (1 / 2 : ℝ) ^ (3 * k) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq (k : ℕ) : 0 ≤ Real.log (W k) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (hW k)) h2.le
  constructor
  · have hg := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)
    have hkg : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
        (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    have hsum := ((hs.mul_left (Real.log 2)⁻¹).add hg).add (hkg.mul_left 3)
    apply Summable.of_nonneg_of_le (fun k => by positivity) _ hsum
    intro k
    have hh := (Nat.ceil_lt_add_one (hq k)).le
    have hb : (dyadicCopies W k : ℝ) ≤
        Real.log (W k) / Real.log 2 + 1 + 3 * (k : ℝ) := by
      unfold dyadicCopies
      push_cast
      linarith
    calc
      (dyadicCopies W k : ℝ) / (2 : ℝ) ^ k ≤
          (Real.log (W k) / Real.log 2 + 1 + 3 * (k : ℝ)) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right hb (by positivity)
      _ = _ := by
        change _ = (Real.log 2)⁻¹ * (Real.log (W k) / (2 : ℝ) ^ k) +
          (1 / 2 : ℝ) ^ k + 3 * ((k : ℝ) * (1 / 2 : ℝ) ^ k)
        simp only [one_div, div_eq_mul_inv, one_mul, inv_pow]
        ring
  · intro k
    let d := ⌈Real.log (W k) / Real.log 2⌉₊
    have hd : W k ≤ (2 : ℝ) ^ d := by
      apply (Real.log_le_log_iff (lt_of_lt_of_le zero_lt_one (hW k)) (by positivity)).mp
      rw [Real.log_pow]
      exact (div_le_iff₀ h2).mp (Nat.le_ceil _)
    have hcancel : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
    change W k * (1 / 2 : ℝ) ^ (d + 3 * k) ≤ _
    rw [pow_add, ← mul_assoc]
    have hle := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (1 / 2 : ℝ) ^ d)
    rw [hcancel] at hle
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle
      (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (3 * k))

theorem summable_int_of_dyadic_shell_bound (b : ℤ → ℝ) (C : ℝ) (K : ℕ)
    (hC : 0 ≤ C) (hb : ∀ n, 0 ≤ b n)
    (hs : ∀ k ≥ K, ∀ n : ℤ, 2 ^ k ≤ n.natAbs → n.natAbs < 2 ^ (k + 1) →
      b n ≤ C * (1 / 2 : ℝ) ^ (3 * k)) : Summable b := by
  have half (u : ℕ → ℤ) (hu : ∀ n, (u n).natAbs = n) :
      Summable (fun n => b (u n)) := by
    have hg := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (4 * C)
    apply Summable.of_norm_bounded_eventually hg
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (2 ^ K : ℕ)] with n hn
    have hn0 : n ≠ 0 := by
      have hp : 0 < (2 : ℕ) ^ K := by positivity
      omega
    let k := n.log2
    have hl : 2 ^ k ≤ n := Nat.log2_self_le hn0
    have hh : n < 2 ^ (k + 1) := Nat.lt_log2_self
    have hk : K ≤ k := by
      by_contra! h
      have ht : (2 : ℕ) ^ (k + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hcast : (n : ℝ) ≤ (2 : ℝ) ^ k * 2 := by
      have h : n ≤ 2 ^ k * 2 := by simpa only [pow_succ] using hh.le
      exact_mod_cast h
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hrate : (1 / 2 : ℝ) ^ (2 * k) ≤ 4 / (n : ℝ) ^ 2 := by
      have he : (1 / 2 : ℝ) ^ (2 * k) = 1 / ((2 : ℝ) ^ k) ^ 2 := by
        rw [Nat.mul_comm 2 k, pow_mul]
        simp only [one_div, inv_pow]
      rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
      have h := pow_le_pow_left₀ hnpos.le hcast 2
      nlinarith
    have hmon : (1 / 2 : ℝ) ^ (3 * k) ≤ (1 / 2 : ℝ) ^ (2 * k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb _)]
    calc
      b (u n) ≤ C * (1 / 2 : ℝ) ^ (3 * k) :=
        hs k hk (u n) (by rwa [hu]) (by rwa [hu])
      _ ≤ C * (4 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hmon.trans hrate) hC
      _ = _ := by ring
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨half (fun n => (n : ℤ)) (fun _ => rfl),
     half (fun n => -(n : ℤ)) (fun n => by simp)⟩

theorem arcPair_multiplier_one (n : ℤ) (a : ℝ) :
    (2 : ℂ)⁻¹ * (fourier (-n) (a : AddCircle (1 : ℝ)) +
      fourier (-n) (-(a : AddCircle (1 : ℝ)))) =
      (Real.cos (2 * Real.pi * (n : ℝ) * a) : ℂ) := by
  change (2 : ℂ)⁻¹ * (fourier (-n) (a : AddCircle (1 : ℝ)) +
    fourier (-n) ((-a : ℝ) : AddCircle (1 : ℝ))) = _
  rw [fourier_coe_apply, fourier_coe_apply, Complex.ofReal_cos]
  push_cast
  unfold Complex.cos
  ring_nf

theorem dyadic_arcPair_attenuates (k : ℕ) (n : ℤ)
    (hl : 2 ^ k ≤ n.natAbs) (hu : n.natAbs < 2 ^ (k + 1)) :
    let a : ℝ := 1 / (6 * (2 : ℝ) ^ k)
    ‖(2 : ℂ)⁻¹ * (fourier (-n) (a : AddCircle (1 : ℝ)) +
      fourier (-n) (-(a : AddCircle (1 : ℝ))))‖ ≤ 1 / 2 := by
  let a : ℝ := 1 / (6 * (2 : ℝ) ^ k)
  let θ := 2 * Real.pi * (n : ℝ) * a
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have hn : (n.natAbs : ℝ) = |(n : ℝ)| := by
    cases n with
    | ofNat m => simp
    | negSucc m =>
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      simp
      rw [abs_of_nonpos (show -1 + -(m : ℝ) ≤ 0 by linarith)]
      ring
  have he : |θ| = (Real.pi / 3) * (n.natAbs : ℝ) / (2 : ℝ) ^ k := by
    change |(2 * Real.pi * (n : ℝ)) * a| = _
    rw [abs_mul, abs_of_nonneg ha, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), ← hn]
    dsimp [a]
    ring
  have h₁ : Real.pi / 3 ≤ |θ| := by
    rw [he, le_div_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)
  have h₂ : |θ| ≤ Real.pi - Real.pi / 3 := by
    have hu' : n.natAbs ≤ 2 ^ k * 2 := by simpa only [pow_succ] using hu.le
    have hcast : (n.natAbs : ℝ) ≤ (2 : ℝ) ^ k * 2 := by exact_mod_cast hu'
    rw [he, div_le_iff₀ hp]
    calc
      Real.pi / 3 * (n.natAbs : ℝ) ≤ Real.pi / 3 * ((2 : ℝ) ^ k * 2) :=
        mul_le_mul_of_nonneg_left hcast (by positivity)
      _ = _ := by ring
  have hπ : Real.pi - Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hmax := Real.cos_le_cos_of_nonneg_of_le_pi
    (by positivity : 0 ≤ Real.pi / 3) (h₂.trans hπ) h₁
  have hmin := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hπ h₂
  rw [Real.cos_pi_sub, Real.cos_pi_div_three] at hmin
  rw [Real.cos_pi_div_three] at hmax
  change ‖(2 : ℂ)⁻¹ * (fourier (-n) (a : AddCircle (1 : ℝ)) +
    fourier (-n) (-(a : AddCircle (1 : ℝ))))‖ ≤ _
  rw [arcPair_multiplier_one, Complex.norm_real, Real.norm_eq_abs]
  change |Real.cos θ| ≤ 1 / 2
  rw [← Real.cos_abs θ]
  exact abs_le.mpr ⟨hmin, hmax⟩

section PairBlocks

variable {E : Type} [NormedAddCommGroup E] [CompactSpace E]

noncomputable def pairSmooth (a : E) (f : C(E, ℂ)) : C(E, ℂ) :=
  ⟨fun x => (2 : ℂ)⁻¹ * (f (x - a) + f (x + a)), by fun_prop⟩

private theorem avg_ball (u v c : ℂ) (d : ℝ)
    (hu : ‖u - c‖ ≤ d) (hv : ‖v - c‖ ≤ d) :
    ‖(2 : ℂ)⁻¹ * (u + v) - c‖ ≤ d := by
  rw [show (2 : ℂ)⁻¹ * (u + v) - c = (2 : ℂ)⁻¹ * ((u - c) + (v - c)) by ring,
    norm_mul, norm_inv]
  have h := (norm_add_le (u - c) (v - c)).trans (add_le_add hu hv)
  norm_num
  linarith

theorem pairSmooth_local (a : E) (m : ℕ) (f : C(E, ℂ)) (x : E) (c : ℂ) (d : ℝ)
    (h : ∀ y, ‖y - x‖ ≤ (m : ℝ) * ‖a‖ → ‖f y - c‖ ≤ d) :
    ‖((pairSmooth a)^[m] f) x - c‖ ≤ d := by
  induction m generalizing x with
  | zero => simpa using h x (by simp)
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    apply avg_ball
    · apply ih
      intro y hy
      apply h
      calc
        ‖y - x‖ = ‖(y - (x - a)) + (-a)‖ := by congr 1; abel
        _ ≤ ‖y - (x - a)‖ + ‖-a‖ := norm_add_le _ _
        _ ≤ _ := by rw [norm_neg, Nat.cast_succ, add_mul, one_mul]; linarith
    · apply ih
      intro y hy
      apply h
      calc
        ‖y - x‖ = ‖(y - (x + a)) + a‖ := by congr 1; abel
        _ ≤ ‖y - (x + a)‖ + ‖a‖ := norm_add_le _ _
        _ ≤ _ := by rw [Nat.cast_succ, add_mul, one_mul]; linarith

theorem pairSmooth_lipschitz (a : E) (m : ℕ) (f : C(E, ℂ)) (L : ℝ)
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) (x y : E) :
    ‖((pairSmooth a)^[m] f) x - ((pairSmooth a)^[m] f) y‖ ≤ L * ‖x - y‖ := by
  induction m generalizing x y with
  | zero => exact hf x y
  | succ m ih =>
    let g := (pairSmooth a)^[m] f
    rw [Function.iterate_succ_apply']
    change ‖(2 : ℂ)⁻¹ * (g (x - a) + g (x + a)) -
      (2 : ℂ)⁻¹ * (g (y - a) + g (y + a))‖ ≤ _
    have h₁ : ‖g (x - a) - g (y - a)‖ ≤ L * ‖x - y‖ := by
      simpa only [sub_sub_sub_cancel_right] using ih (x - a) (y - a)
    have h₂ : ‖g (x + a) - g (y + a)‖ ≤ L * ‖x - y‖ := by
      simpa only [add_sub_add_right_eq_sub] using ih (x + a) (y + a)
    have h := avg_ball (g (x - a) - g (y - a)) (g (x + a) - g (y + a))
      0 _ (by simpa using h₁) (by simpa using h₂)
    rw [sub_zero] at h
    convert h using 2 <;> ring

noncomputable def pairStages (a : ℕ → E) (m : ℕ → ℕ) (f : C(E, ℂ)) : ℕ → C(E, ℂ)
  | 0 => f
  | n + 1 => (pairSmooth (a n))^[m n] (pairStages a m f n)

theorem localized_pairStages_limit
    (a : ℕ → E) (m : ℕ → ℕ) (f : C(E, ℂ)) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖)
    (hs : Summable fun j => (m j : ℝ) * ‖a j‖) :
    ∃ g : C(E, ℂ), Tendsto (pairStages a m f) atTop (𝓝 g) ∧
      ∀ (x : E) (c : ℂ), (∀ y, ‖y - x‖ ≤ ∑' j, (m j : ℝ) * ‖a j‖ → f y = c) →
        g x = c := by
  let F := pairStages a m f
  let R (j : ℕ) := (m j : ℝ) * ‖a j‖
  have hR (j : ℕ) : 0 ≤ R j := by dsimp [R]; positivity
  have hLip (n : ℕ) (x y : E) : ‖F n x - F n y‖ ≤ L * ‖x - y‖ := by
    induction n generalizing x y with
    | zero => exact hf x y
    | succ n ih => exact pairSmooth_lipschitz _ _ _ _ ih x y
  have hstep (n : ℕ) : dist (F n) (F (n + 1)) ≤ L * R n := by
    rw [dist_comm, dist_eq_norm]
    apply (ContinuousMap.norm_le _ (mul_nonneg hL (hR n))).mpr
    intro x
    apply pairSmooth_local (a n) (m n) (F n) x
    intro y hy
    exact (hLip n y x).trans (mul_le_mul_of_nonneg_left hy hL)
  have hc : CauchySeq F := cauchySeq_of_summable_dist
    (Summable.of_nonneg_of_le (fun _ => dist_nonneg) hstep (hs.mul_left L))
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨g, hg, ?_⟩
  have localStage (n : ℕ) (x : E) (c : ℂ)
      (h : ∀ y, ‖y - x‖ ≤ ∑ j ∈ Finset.range n, R j → f y = c) : F n x = c := by
    induction n generalizing x with
    | zero => exact h x (by simp)
    | succ n ih =>
      have hb : ‖F (n + 1) x - c‖ ≤ 0 := by
        apply pairSmooth_local (a n) (m n) (F n) x
        intro z hz
        have hzc : F n z = c := by
          apply ih
          intro y hy
          apply h
          rw [Finset.sum_range_succ]
          calc
            ‖y - x‖ = ‖(y - z) + (z - x)‖ := by congr 1; abel
            _ ≤ ‖y - z‖ + ‖z - x‖ := norm_add_le _ _
            _ ≤ _ := add_le_add hy hz
        simp [hzc]
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
  intro x c h
  have hval (n : ℕ) : F n x = c :=
    localStage n x c (fun y hy => h y (hy.trans (hs.sum_le_tsum _ (fun j _ => hR j))))
  have hcont : Continuous (fun q : C(E, ℂ) => q x) := by fun_prop
  have hlim : Tendsto (fun n => F n x) atTop (𝓝 (g x)) := (hcont.tendsto g).comp hg
  exact tendsto_nhds_unique hlim (by simpa only [hval] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)))

end PairBlocks

theorem arcCoeff_bound {p : ℝ} [Fact (0 < p)] (n : ℤ) (f : C(AddCircle p, ℂ)) :
    ‖fourierCoeff (⇑f) n‖ ≤ ‖f‖ := by
  let μ : Measure (AddCircle p) := AddCircle.haarAddCircle
  change ‖∫ x, fourier (-n) x * f x ∂μ‖ ≤ ‖f‖
  have hb : ∀ᵐ x ∂μ, ‖fourier (-n) x * f x‖ ≤ ‖f‖ := by
    apply Filter.Eventually.of_forall
    intro x
    have hu : ‖fourier (-n) x‖ = 1 := Circle.norm_coe _
    rw [norm_mul, hu, one_mul]
    exact f.norm_coe_le_norm x
  simpa [μ] using norm_integral_le_of_norm_le_const hb

noncomputable def arcCoeffCLM {p : ℝ} [Fact (0 < p)] (n : ℤ) :
    C(AddCircle p, ℂ) →L[ℂ] ℂ := by
  let μ : Measure (AddCircle p) := AddCircle.haarAddCircle
  let u : C(AddCircle p, ℂ) := fourier (-n)
  have hint (f : C(AddCircle p, ℂ)) : Integrable (fun x => u x * f x) μ :=
    (u.continuous.mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : C(AddCircle p, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, u x * f x ∂μ
      map_add' := by
        intro f g
        change (∫ x, u x * (f x + g x) ∂μ) = _
        simp only [mul_add, integral_add (hint f) (hint g)]
      map_smul' := by
        intro c f
        change (∫ x, u x * (c * f x) ∂μ) = c * ∫ x, u x * f x ∂μ
        simp only [mul_left_comm (u _) c, integral_const_mul] }
  refine L.mkContinuous 1 (fun f => ?_)
  rw [one_mul]
  exact arcCoeff_bound n f

def arcTranslate {p : ℝ} (a : AddCircle p) (f : C(AddCircle p, ℂ)) :
    C(AddCircle p, ℂ) :=
  ⟨fun x => f (x - a), f.continuous.comp (continuous_id.sub continuous_const)⟩

theorem arcTranslate_coeff {p : ℝ} [Fact (0 < p)] (n : ℤ)
    (a : AddCircle p) (f : C(AddCircle p, ℂ)) :
    arcCoeffCLM n (arcTranslate a f) = fourier (-n) a * arcCoeffCLM n f := by
  let μ : Measure (AddCircle p) := AddCircle.haarAddCircle
  have hadd (x y : AddCircle p) :
      fourier (-n) (x + y) = fourier (-n) x * fourier (-n) y := by
    simp only [fourier_apply, smul_add, AddCircle.toCircle_add]
    rfl
  change (∫ x, fourier (-n) x * f (x - a) ∂μ) =
    fourier (-n) a * ∫ x, fourier (-n) x * f x ∂μ
  calc
    _ = ∫ x, fourier (-n) (a + x) * f (a + x - a) ∂μ :=
      (integral_add_left_eq_self (μ := μ) (fun x => fourier (-n) x * f (x - a)) a).symm
    _ = _ := by simp only [hadd, add_sub_cancel_left, mul_assoc, integral_const_mul]

theorem pairSmooth_pow_coeff {p : ℝ} [Fact (0 < p)] (n : ℤ)
    (a : AddCircle p) (f : C(AddCircle p, ℂ)) (m : ℕ) :
    arcCoeffCLM n ((pairSmooth a)^[m] f) =
      ((2 : ℂ)⁻¹ * (fourier (-n) a + fourier (-n) (-a))) ^ m * arcCoeffCLM n f := by
  have he (h : C(AddCircle p, ℂ)) : pairSmooth a h =
      (2 : ℂ)⁻¹ • (arcTranslate a h + arcTranslate (-a) h) := by
    ext x
    change (2 : ℂ)⁻¹ * (h (x - a) + h (x + a)) =
      (2 : ℂ)⁻¹ * (h (x - a) + h (x - -a))
    rw [sub_neg_eq_add]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', he, map_smul, map_add,
      arcTranslate_coeff, arcTranslate_coeff, ih, smul_eq_mul, pow_succ]
    ring

theorem dyadic_shell_bound_of_stage_limit
    {E : Type} [TopologicalSpace E] (F : ℕ → E) (g : E)
    (hg : Tendsto F atTop (𝓝 g)) (A : ℤ → E → ℂ) (hA : ∀ n, Continuous (A n))
    (q : ℤ → ℕ → ℂ) (m : ℕ → ℕ) (C : ℝ)
    (h0 : ∀ n, ‖A n (F 0)‖ ≤ C)
    (hstep : ∀ n j, A n (F (j + 1)) = q n j ^ m j * A n (F j))
    (hcontract : ∀ n j, ‖q n j‖ ≤ 1)
    (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n) (W : ℕ → ℝ) (K : ℕ)
    (hshell : ∀ j n, 2 ^ (K + j) ≤ n.natAbs → n.natAbs < 2 ^ (K + j + 1) →
      ‖q n j‖ ≤ 1 / 2 ∧ w n ≤ W (K + j))
    (hdec : ∀ j, W (K + j) * (1 / 2 : ℝ) ^ m j ≤ (1 / 2 : ℝ) ^ (3 * (K + j))) :
    ∀ k ≥ K, ∀ n : ℤ, 2 ^ k ≤ n.natAbs → n.natAbs < 2 ^ (k + 1) →
      ‖A n g‖ * w n ≤ C * (1 / 2 : ℝ) ^ (3 * k) := by
  intro k hk n hlo hhi
  let j := k - K
  have hj : K + j = k := by dsimp [j]; omega
  obtain ⟨hq, hwk⟩ := hshell j n (by rwa [hj]) (by rwa [hj])
  have hC : 0 ≤ C := (norm_nonneg _).trans (h0 n)
  have hmono : Antitone (fun i => ‖A n (F i)‖) := by
    apply antitone_nat_of_succ_le
    intro i
    change ‖A n (F (i + 1))‖ ≤ ‖A n (F i)‖
    rw [hstep, norm_mul, norm_pow]
    have hpow : ‖q n i‖ ^ m i ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hcontract n i) (m i)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (norm_nonneg (A n (F i)))
  have hlim : ‖A n g‖ ≤ ‖A n (F (j + 1))‖ := by
    apply le_of_tendsto (((hA n).tendsto g).comp hg).norm
    filter_upwards [eventually_ge_atTop (j + 1)] with i hi
    exact hmono hi
  have hjC : ‖A n (F j)‖ ≤ C := (hmono (Nat.zero_le j)).trans (h0 n)
  rw [hstep, norm_mul, norm_pow] at hlim
  have hmul := hlim.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq (m j))
    hjC (norm_nonneg _) (by positivity))
  calc
    ‖A n g‖ * w n ≤ ((1 / 2 : ℝ) ^ m j * C) * W (K + j) :=
      mul_le_mul hmul hwk (hw n) (mul_nonneg (by positivity) hC)
    _ = C * (W (K + j) * (1 / 2 : ℝ) ^ m j) := by ring
    _ ≤ C * (1 / 2 : ℝ) ^ (3 * (K + j)) := mul_le_mul_of_nonneg_left (hdec j) hC
    _ = _ := by rw [hj]

theorem disjoint_plateaus_of_local_smoothing
    {E : Type} [NormedAddCommGroup E] (Q : C(E, ℂ) → Prop)
    (hsmooth : ∀ r : ℝ, 0 < r → ∀ f : C(E, ℂ),
      (∀ u v : E, ‖f u - f v‖ ≤ ‖u - v‖) →
      ∃ g : C(E, ℂ), Q g ∧ ∀ (z : E) (s : ℂ),
        (∀ w, ‖w - z‖ ≤ r → f w = s) → g z = s)
    (x y : E) (hxy : x ≠ y) :
    ∃ f g : C(E, ℂ), Q f ∧ Q g ∧ f x ≠ 0 ∧ g y ≠ 0 ∧ ∀ z, f z * g z = 0 := by
  let r := ‖x - y‖ / 8
  have hr : 0 < r := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (by norm_num)
  let b (c : E) : C(E, ℂ) :=
    ⟨fun z => ((max 0 (2 * r - max r ‖z - c‖) : ℝ) : ℂ), by fun_prop⟩
  have clip (u v : ℝ) :
      |max 0 (2 * r - max r u) - max 0 (2 * r - max r v)| ≤ |u - v| := by
    simp only [max_def, abs_le]
    split_ifs <;> constructor <;> linarith [le_abs_self (u-v), neg_abs_le (u-v)]
  have lip (c u v : E) : ‖b c u - b c v‖ ≤ ‖u - v‖ := by
    change ‖((max 0 (2*r - max r ‖u-c‖) : ℝ) : ℂ) -
      ((max 0 (2*r - max r ‖v-c‖) : ℝ) : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hab := abs_norm_sub_norm_le (u - c) (v - c)
    rw [sub_sub_sub_cancel_right] at hab
    exact (clip _ _).trans hab
  have triangle (u v w : E) : ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖ := by
    simpa only [dist_eq_norm] using dist_triangle u v w
  have make (c : E) : ∃ g : C(E, ℂ), Q g ∧ g c ≠ 0 ∧
      ∀ z, 3*r ≤ ‖z - c‖ → g z = 0 := by
    obtain ⟨g, hg, hlocal⟩ := hsmooth r hr (b c) (lip c)
    have hgc : g c = (r : ℂ) := by
      apply hlocal
      intro w hw
      change ((max 0 (2*r - max r ‖w-c‖) : ℝ) : ℂ) = (r : ℂ)
      rw [max_eq_left hw, show 2*r-r = r by ring, max_eq_right hr.le]
    refine ⟨g, hg, ?_, ?_⟩
    · rw [hgc]
      exact_mod_cast hr.ne'
    · intro z hz
      apply hlocal
      intro w hw
      have ht := triangle z w c
      rw [norm_sub_rev z w] at ht
      have hd : 2*r ≤ ‖w-c‖ := by linarith
      change ((max 0 (2*r - max r ‖w-c‖) : ℝ) : ℂ) = 0
      rw [max_eq_right (show r ≤ ‖w-c‖ by linarith),
        max_eq_left (show 2*r - ‖w-c‖ ≤ 0 by linarith), Complex.ofReal_zero]
  obtain ⟨f, hf, hfx, hsf⟩ := make x
  obtain ⟨g, hg, hgy, hsg⟩ := make y
  refine ⟨f, g, hf, hg, hfx, hgy, fun z => ?_⟩
  by_cases hx : 3*r ≤ ‖z-x‖
  · rw [hsf z hx, zero_mul]
  · have ht := triangle x z y
    rw [norm_sub_rev x z] at ht
    have he : ‖x-y‖ = 8*r := by dsimp [r]; ring
    have hz : 3*r ≤ ‖z-y‖ := by linarith
    rw [hsg z hz, mul_zero]

theorem disjoint_weighted_fourier_witnesses_of_dyadic_log
    (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (W : ℕ → ℝ) (hW : ∀ k, 1 ≤ W k)
    (hs : Summable fun k : ℕ => Real.log (W k) / (2 : ℝ) ^ k)
    (hcover : ∀ (k : ℕ) (n : ℤ), 2 ^ k ≤ n.natAbs → n.natAbs < 2 ^ (k+1) → w n ≤ W k)
    (x y : AddCircle (1 : ℝ)) (hxy : x ≠ y) :
    ∃ f g : C(AddCircle (1 : ℝ), ℂ),
      (Summable fun n : ℤ => ‖fourierCoeff (⇑f) n‖ * w n) ∧
      (Summable fun n : ℤ => ‖fourierCoeff (⇑g) n‖ * w n) ∧
      f x ≠ 0 ∧ g y ≠ 0 ∧ ∀ z, f z * g z = 0 := by
  let Q (f : C(AddCircle (1 : ℝ), ℂ)) := Summable fun n : ℤ => ‖fourierCoeff (⇑f) n‖ * w n
  apply disjoint_plateaus_of_local_smoothing Q _ x y hxy
  intro r hr f hLip
  let v (k : ℕ) : ℝ := (dyadicCopies W k : ℝ) / (2 : ℝ)^k
  obtain ⟨hwidth, hdec⟩ := dyadic_copies_width_and_attenuation W hW hs
  have hv : Summable v := hwidth
  have hev : ∀ᶠ i : ℕ in atTop, (∑' j : ℕ, v (j + i)) < r :=
    (tendsto_sum_nat_add v).eventually (gt_mem_nhds hr)
  obtain ⟨K, hK⟩ := hev.exists
  let d (k : ℕ) : ℝ := 1 / (6 * (2 : ℝ)^k)
  let a (j : ℕ) : AddCircle (1 : ℝ) := ↑(d (K + j))
  let m (j : ℕ) : ℕ := dyadicCopies W (K + j)
  have hsub : Summable (fun j : ℕ => v (j + K)) := by
    first
    | exact (summable_nat_add_iff K).mpr hv
    | exact hv.comp_injective (show Function.Injective (fun j : ℕ => j + K) by
        intro i j h
        exact Nat.add_right_cancel h)
  have hle (j : ℕ) : (m j : ℝ) * ‖a j‖ ≤ v (j + K) := by
    have hnorm : ‖a j‖ ≤ ‖d (K + j)‖ := QuotientAddGroup.norm_mk_le_norm
    have hd : 0 ≤ d (K + j) := by dsimp [d]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hd] at hnorm
    have hsmall : d (K + j) ≤ 1 / (2 : ℝ)^(K + j) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith [show 0 ≤ (2 : ℝ) ^ (K + j) by positivity]
    calc
      (m j : ℝ) * ‖a j‖ ≤ (m j : ℝ) * (1 / (2 : ℝ)^(K + j)) :=
        mul_le_mul_of_nonneg_left (hnorm.trans hsmall) (Nat.cast_nonneg _)
      _ = v (j + K) := by dsimp only [m, v]; rw [Nat.add_comm j K]; ring
  have ha : Summable (fun j => (m j : ℝ) * ‖a j‖) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hle hsub
  have htotal : (∑' j, (m j : ℝ) * ‖a j‖) ≤ ∑' j : ℕ, v (j + K) := by
    apply le_of_tendsto_of_tendsto' ha.hasSum hsub.hasSum
    intro s
    exact Finset.sum_le_sum (fun j _ => hle j)
  obtain ⟨g, hg, hlocal⟩ := localized_pairStages_limit a m f 1 zero_le_one
    (fun u t => by simpa only [one_mul] using hLip u t) ha
  refine ⟨g, ?_, fun z s hz => hlocal z s (fun t ht => hz t ((ht.trans htotal).trans hK.le))⟩
  let q (n : ℤ) (j : ℕ) := (2 : ℂ)⁻¹ * (fourier (-n) (a j) + fourier (-n) (-(a j)))
  have hcontract (n : ℤ) (j : ℕ) : ‖q n j‖ ≤ 1 := by
    dsimp only [q, a]
    rw [arcPair_multiplier_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hbound := dyadic_shell_bound_of_stage_limit (pairStages a m f) g hg
    (fun n h => arcCoeffCLM n h) (fun n => (arcCoeffCLM n).continuous) q m ‖f‖
    (fun n => arcCoeff_bound n f)
    (fun n j => pairSmooth_pow_coeff n (a j) (pairStages a m f j) (m j))
    hcontract w hw W K
    (fun j n hlo hhi => ⟨dyadic_arcPair_attenuates (K + j) n hlo hhi,
      hcover (K + j) n hlo hhi⟩)
    (fun j => hdec (K + j))
  exact summable_int_of_dyadic_shell_bound _ ‖f‖ K (norm_nonneg _)
    (fun n => mul_nonneg (norm_nonneg _) (hw n)) hbound



end Problem
