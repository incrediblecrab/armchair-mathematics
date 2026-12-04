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

abbrev ShiftSeq (E : Type) [NormedAddCommGroup E] := ↥(lp (fun _ : ℕ => E) 2)

theorem shift_mem_iff {E : Type} [NormedAddCommGroup E] (v : ℕ → E) :
    Memℓp v 2 ↔ Summable (fun n => ‖v n‖ ^ 2) := by
  simpa using (memℓp_gen_iff (p := 2) (f := v) (by norm_num))

theorem shift_norm_sq {E : Type} [NormedAddCommGroup E] (v : ShiftSeq E) :
    ‖v‖ ^ 2 = ∑' n : ℕ, ‖v n‖ ^ 2 := by
  simpa using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v)

noncomputable def backwardShift (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ShiftSeq E →L[ℂ] ShiftSeq E := by
  let L : ShiftSeq E →ₗ[ℂ] ShiftSeq E :=
    { toFun := fun v => ⟨fun n => v (n + 1), (shift_mem_iff _).mpr
          (((shift_mem_iff _).mp v.property).comp_injective Nat.succ_injective)⟩
      map_add' := fun _ _ => by apply Subtype.ext; rfl
      map_smul' := fun _ _ => by apply Subtype.ext; rfl }
  apply L.mkContinuous 1
  intro v
  have ha := (shift_mem_iff _).mp v.property
  have h : ‖L v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [shift_norm_sq, shift_norm_sq v, ha.tsum_eq_zero_add]
    change (∑' n : ℕ, ‖v (n + 1)‖ ^ 2) ≤ ‖v 0‖ ^ 2 + _
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [one_mul]
  nlinarith [norm_nonneg (L v), norm_nonneg v]

theorem shift_graph_energy
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : E →L[ℂ] E) (hS : ‖S‖ ≤ 1 / 2) (x : E) :
    let a := fun n : ℕ => ‖(S ^ n) x‖ ^ 2
    Summable a ∧ ‖x‖ ^ 2 ≤ (∑' n : ℕ, a n) ∧
      (∑' n : ℕ, a n) ≤ (4 / 3 : ℝ) * ‖x‖ ^ 2 ∧
      (∑' n : ℕ, a (n + 1)) ≤ (1 / 4 : ℝ) * (∑' n : ℕ, a n) := by
  let a := fun n : ℕ => ‖(S ^ n) x‖ ^ 2
  change Summable a ∧ _ ∧ _ ∧ _
  have hstep (n : ℕ) : a (n + 1) ≤ (1 / 4 : ℝ) * a n := by
    have hn : ‖S ((S ^ n) x)‖ ≤ (1 / 2 : ℝ) * ‖(S ^ n) x‖ :=
      (S.le_opNorm _).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
    dsimp only [a]
    rw [pow_succ' S n]
    change ‖S ((S ^ n) x)‖ ^ 2 ≤ _
    calc
      _ ≤ ((1 / 2 : ℝ) * ‖(S ^ n) x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = _ := by ring
  have hdom (n : ℕ) : a n ≤ (1 / 4 : ℝ) ^ n * ‖x‖ ^ 2 := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      calc
        a (n + 1) ≤ (1 / 4 : ℝ) * a n := hstep n
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ' (1 / 4 : ℝ) n]; ring
  have hg := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
    (by norm_num : (1 / 4 : ℝ) < 1)
  have hmaj : HasSum (fun n : ℕ => (1 / 4 : ℝ) ^ n * ‖x‖ ^ 2)
      ((4 / 3 : ℝ) * ‖x‖ ^ 2) := by
    convert hg.mul_right (‖x‖ ^ 2) using 1 <;> norm_num
  have ha : Summable a :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) hdom hmaj.summable
  have ht : Summable (fun n : ℕ => a (n + 1)) :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) hstep (ha.mul_left (1 / 4 : ℝ))
  refine ⟨ha, ?_, ?_, ?_⟩
  · calc
      ‖x‖ ^ 2 = a 0 := by simp [a]
      _ ≤ a 0 + (∑' n : ℕ, a (n + 1)) :=
        le_add_of_nonneg_right (tsum_nonneg fun n => sq_nonneg _)
      _ = ∑' n : ℕ, a n := ha.tsum_eq_zero_add.symm
  · exact (ha.tsum_le_tsum hdom hmaj.summable).trans_eq hmaj.tsum_eq
  · exact (ht.tsum_le_tsum hstep (ha.mul_left (1 / 4 : ℝ))).trans_eq
      (ha.hasSum.mul_left (1 / 4 : ℝ)).tsum_eq

theorem shift_graph_model
    {H E : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : H ≃ₗᵢ[ℂ] E) (S : H →L[ℂ] H) (hS : ‖S‖ ≤ 1 / 2) :
    ∃ (J : H →L[ℂ] ShiftSeq E) (R : ShiftSeq E →L[ℂ] H),
      (∀ x, R (J x) = x) ∧ (∀ x, backwardShift E (J x) = J (S x)) ∧
      (∀ x, ‖x‖ ^ 2 ≤ ‖J x‖ ^ 2 ∧ ‖J x‖ ^ 2 ≤ (4 / 3 : ℝ) * ‖x‖ ^ 2) ∧
      (∀ x, ‖backwardShift E (J x)‖ ≤ (1 / 2 : ℝ) * ‖J x‖) ∧
      IsClosed (LinearMap.range J.toLinearMap : Set (ShiftSeq E)) := by
  let L : H →ₗ[ℂ] ShiftSeq E :=
    { toFun := fun x => ⟨fun n => e ((S ^ n) x), (shift_mem_iff _).mpr (by
          simpa only [e.norm_map] using (shift_graph_energy S hS x).1)⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext n
        change e ((S ^ n) (x + y)) = e ((S ^ n) x) + e ((S ^ n) y)
        simp
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext n
        change e ((S ^ n) (c • x)) = c • e ((S ^ n) x)
        simp }
  have energy (x : H) : ‖L x‖ ^ 2 = ∑' n : ℕ, ‖(S ^ n) x‖ ^ 2 := by
    rw [shift_norm_sq]
    exact tsum_congr fun n => by change ‖e _‖ ^ 2 = _; rw [e.norm_map]
  have bounds (x : H) :
      ‖x‖ ^ 2 ≤ ‖L x‖ ^ 2 ∧ ‖L x‖ ^ 2 ≤ (4 / 3 : ℝ) * ‖x‖ ^ 2 := by
    rw [energy]
    exact ⟨(shift_graph_energy S hS x).2.1, (shift_graph_energy S hS x).2.2.1⟩
  let J := L.mkContinuous 2 (fun x => by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [(bounds x).2, sq_nonneg ‖x‖])
  let R := e.symm.toLinearIsometry.toContinuousLinearMap.comp
    (lp.evalCLM ℂ (fun _ : ℕ => E) 2 0)
  have left (x : H) : R (J x) = x := by
    change e.symm (e ((S ^ 0) x)) = x
    simp
  refine ⟨J, R, left, ?_, bounds, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    funext n
    change e ((S ^ (n + 1)) x) = e ((S ^ n) (S x))
    rw [pow_succ S n]
    rfl
  · intro x
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have ht : ‖backwardShift E (J x)‖ ^ 2 = ∑' n : ℕ, ‖(S ^ (n + 1)) x‖ ^ 2 := by
      rw [shift_norm_sq]
      exact tsum_congr fun n => by change ‖e _‖ ^ 2 = _; rw [e.norm_map]
    change ‖backwardShift E (J x)‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖L x‖) ^ 2
    rw [ht, mul_pow, energy]
    convert (shift_graph_energy S hS x).2.2.2 using 1 <;> norm_num
  · have hr : (LinearMap.range J.toLinearMap : Set (ShiftSeq E)) =
        {y | J (R y) = y} := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact congrArg J (left x)
      · intro hy
        exact ⟨R y, hy⟩
    rw [hr]
    exact isClosed_eq (J.continuous.comp R.continuous) continuous_id

theorem shift_coefficient_model
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hdim : ¬ FiniteDimensional ℂ H) :
    Nonempty (H ≃ₗᵢ[ℂ] ShiftSeq ℂ) := by
  classical
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have far {i j : w} (h : i ≠ j) : 1 ≤ dist (b i) (b j) := by
    have hs : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ)]
      simp [b.orthonormal.1, b.orthonormal.2 h] <;> norm_num
    nlinarith [dist_nonneg (x := b i) (y := b j)]
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
  have near (i : w) : ∃ n : ℕ, dist (b i) (d n) < 1 / 3 := by
    obtain ⟨n, hn⟩ := (Metric.denseRange_iff.mp hd) (b i) (1 / 3) (by norm_num)
    exact ⟨n, by first | exact hn | simpa only [dist_comm] using hn⟩
  choose k hk using near
  have kinj : Function.Injective k := by
    intro i j heq
    by_contra hij
    have hi := hk i
    rw [heq] at hi
    have hj := hk j
    rw [dist_comm] at hj
    linarith [far hij, dist_triangle (b i) (d (k j)) (b j)]
  haveI : Countable w := kinj.countable
  haveI : Infinite w := by
    rcases finite_or_infinite w with hf | hi
    · letI : Fintype w := Fintype.ofFinite w
      exact False.elim (hdim (Module.Finite.of_basis b.toOrthonormalBasis.toBasis))
    · exact hi
  let q : ℕ ≃ w := Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := w))
  have hr : Set.range (fun n : ℕ => b (q n)) = Set.range b := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨q n, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨q.symm i, congrArg b (q.apply_symm_apply i)⟩
  have ho : Orthonormal ℂ (fun n : ℕ => b (q n)) :=
    b.orthonormal.comp q q.injective
  apply Nonempty.intro
  apply HilbertBasis.repr
  apply HilbertBasis.mk ho
  rw [hr, b.dense_span]

theorem shift_separable
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (ShiftSeq E) := by
  classical
  let F (s : Finset ℕ) (d : ℕ → E) : ShiftSeq E :=
    ∑ i ∈ s, (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => E) 2 i) (d i)
  have hc (s : Finset ℕ) : Continuous (F s) := by
    dsimp only [F]
    fun_prop
  let U := ⋃ s : Finset ℕ, Set.range (F s)
  have hs : TopologicalSpace.IsSeparable U := by
    apply TopologicalSpace.isSeparable_iUnion.mpr
    intro s
    have h := (TopologicalSpace.isSeparable_univ_iff.mpr
      (inferInstance : TopologicalSpace.SeparableSpace (ℕ → E))).image (hc s)
    simpa only [Set.image_univ] using h
  have hall : closure U = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    apply mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) v)
    apply Filter.Eventually.of_forall
    intro s
    exact Set.mem_iUnion.mpr ⟨s, ⟨fun i => v i, rfl⟩⟩
  exact TopologicalSpace.isSeparable_univ_iff.mp (hall ▸ hs.closure)

def ShiftMinimal {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ (∀ x ∈ M, B x ∈ M) ∧
    ∀ N : Submodule ℂ H, N ≤ M → IsClosed (N : Set H) → N ≠ ⊥ →
      (∀ x ∈ N, B x ∈ N) → N = M

def ShiftEigenline {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  ∃ (x : H) (c : ℂ), x ≠ 0 ∧ B x = c • x ∧ M = ℂ ∙ x

theorem shift_minimal_eigenline_of_P
    (hP : P) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (B : H →L[ℂ] H) (M : Submodule ℂ H) (hm : ShiftMinimal B M) :
    ShiftEigenline B M := by
  classical
  obtain ⟨hc, hn, hi, hmin⟩ := hm
  haveI : IsClosed (M : Set H) := hc
  haveI : CompleteSpace M := IsClosed.completeSpace_coe
  haveI : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hn
  let A : M →L[ℂ] M := B.restrict hi
  haveI : FiniteDimensional ℂ M := by
    by_contra hd
    obtain ⟨K, hKc, hKn, hKt, hKi⟩ := hP M hd A
    let N := K.map M.subtype
    have memN (v : M) : (v : H) ∈ N ↔ v ∈ K := by
      constructor
      · rintro ⟨w, hw, hwv⟩
        exact (Subtype.ext hwv : w = v) ▸ hw
      · intro hv
        exact ⟨v, hv, rfl⟩
    have hNc : IsClosed (N : Set H) :=
      hc.isClosedEmbedding_subtypeVal.isClosedMap (K : Set M) hKc
    have hNn : N ≠ ⊥ := by
      intro he
      apply hKn
      refine le_antisymm ?_ bot_le
      intro v hv
      have hh := (memN v).mpr hv
      rw [he] at hh
      exact (Subtype.ext (show (v : H) = 0 from hh) : v = 0)
    have hNi : ∀ x ∈ N, B x ∈ N := by
      rintro x ⟨v, hv, rfl⟩
      exact (memN (A v)).mpr (hKi v hv)
    have he := hmin N (M.map_subtype_le K) hNc hNn hNi
    apply hKt
    apply top_unique
    intro v _
    apply (memN v).mp
    rw [he]
    exact v.property
  obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue A.toLinearMap
  obtain ⟨v, hv⟩ := hc'.exists_hasEigenvector
  have hv0 : (v : H) ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have heig : B (v : H) = c • (v : H) :=
    congrArg (fun y : M => (y : H)) hv.apply_eq_smul
  let L : Submodule ℂ H := ℂ ∙ (v : H)
  have hvL : (v : H) ∈ L := Submodule.subset_span (by simp)
  have hLn : L ≠ ⊥ := by
    intro he
    rw [he] at hvL
    exact hv0 hvL
  have hLM : L ≤ M := by
    apply Submodule.span_le.mpr
    simpa using v.property
  have hLi : ∀ x ∈ L, B x ∈ L := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, heig]
    exact L.smul_mem a (L.smul_mem c hvL)
  exact ⟨v, c, hv0, heig, (hmin L hLM L.isClosed_of_finiteDimensional hLn hLi).symm⟩

theorem shift_rescale {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) :
    ∃ S : H →L[ℂ] H, ‖S‖ ≤ 1 / 2 ∧ ∀ K : Submodule ℂ H,
      (∀ x ∈ K, S x ∈ K) ↔ (∀ x ∈ K, T x ∈ K) := by
  let a : ℝ := (2 * (‖T‖ + 1))⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  refine ⟨(a : ℂ) • T, ?_, fun K => ⟨?_, ?_⟩⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    dsimp [a]
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  · intro hs x hx
    have h := K.smul_mem (a : ℂ)⁻¹ (hs x hx)
    change (a : ℂ)⁻¹ • ((a : ℂ) • T x) ∈ K at h
    rw [← mul_smul, inv_mul_cancel₀ hc, one_smul] at h
    exact h
  · intro ht x hx
    exact K.smul_mem (a : ℂ) (ht x hx)

theorem shift_graph_counterexample
    {H E : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hd : ¬ FiniteDimensional ℂ H) (S : H →L[ℂ] H) (B : E →L[ℂ] E)
    (J : H →L[ℂ] E) (R : E →L[ℂ] H)
    (hleft : ∀ x, R (J x) = x) (hinter : ∀ x, B (J x) = J (S x))
    (hclosed : IsClosed (LinearMap.range J.toLinearMap : Set E))
    (hbound : ∀ x, ‖B (J x)‖ ≤ (1 / 2 : ℝ) * ‖J x‖)
    (hno : ¬ ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧
      ∀ x ∈ K, S x ∈ K) :
    ∃ (M : Submodule ℂ E) (hm : ShiftMinimal B M),
      ‖B.restrict hm.2.2.1‖ ≤ 1 / 2 ∧ ¬ ShiftEigenline B M := by
  let M := LinearMap.range J.toLinearMap
  have noline (v : E) (hle : M ≤ ℂ ∙ v) : False := by
    let L := (ContinuousLinearMap.id ℂ ℂ).smulRight (R v)
    apply hd (FiniteDimensional.of_surjective L.toLinearMap ?_)
    intro x
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hle (show J x ∈ M from ⟨x, rfl⟩))
    refine ⟨a, ?_⟩
    change a • R v = x
    rw [← R.map_smul, ha, hleft]
  have hn : M ≠ ⊥ := fun he => noline 0 (he ▸ bot_le)
  have hi : ∀ y ∈ M, B y ∈ M := by
    rintro y ⟨x, rfl⟩
    exact ⟨S x, (hinter x).symm⟩
  have hm : ShiftMinimal B M := by
    refine ⟨hclosed, hn, hi, ?_⟩
    intro N hNM hNc hNn hNi
    let K := N.comap J.toLinearMap
    have hKc : IsClosed (K : Set H) := hNc.preimage J.continuous
    have hKi : ∀ x ∈ K, S x ∈ K := by
      intro x hx
      change J (S x) ∈ N
      rw [← hinter]
      exact hNi _ hx
    have hKn : K ≠ ⊥ := by
      intro he
      apply hNn
      apply le_antisymm _ bot_le
      intro y hy
      obtain ⟨x, rfl⟩ := hNM hy
      have hx : x ∈ K := hy
      rw [he] at hx
      have hz : x = 0 := hx
      simp [hz]
    have hKt : K = ⊤ := by
      by_contra h
      exact hno ⟨K, hKc, hKn, h, hKi⟩
    apply le_antisymm hNM
    rintro y ⟨x, rfl⟩
    change x ∈ K
    rw [hKt]
    trivial
  refine ⟨M, hm, (B.restrict hm.2.2.1).opNorm_le_bound (by norm_num) ?_, ?_⟩
  · rintro ⟨y, x, rfl⟩
    exact hbound x
  · rintro ⟨v, _, _, _, he⟩
    exact noline v he.le

theorem P_iff_fixed_backward_shift :
    P ↔ ∀ (M : Submodule ℂ (ShiftSeq (ShiftSeq ℂ)))
      (hm : ShiftMinimal (backwardShift (ShiftSeq ℂ)) M),
      ‖(backwardShift (ShiftSeq ℂ)).restrict hm.2.2.1‖ ≤ 1 / 2 →
        ShiftEigenline (backwardShift (ShiftSeq ℂ)) M := by
  constructor
  · intro hP M hm _
    letI : TopologicalSpace.SeparableSpace (ShiftSeq ℂ) := shift_separable ℂ
    letI : TopologicalSpace.SeparableSpace (ShiftSeq (ShiftSeq ℂ)) :=
      shift_separable (ShiftSeq ℂ)
    exact shift_minimal_eigenline_of_P hP _ M hm
  · intro h H _ _ _ _ hd T
    by_contra hn
    obtain ⟨e⟩ := shift_coefficient_model H hd
    obtain ⟨S, hS, hsame⟩ := shift_rescale T
    obtain ⟨J, R, hleft, hinter, _, hbound, hclosed⟩ := shift_graph_model e S hS
    have hno : ¬ ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧
        ∀ x ∈ K, S x ∈ K := by
      rintro ⟨K, hc, hb, ht, hi⟩
      exact hn ⟨K, hc, hb, ht, (hsame K).mp hi⟩
    obtain ⟨M, hm, hnorm, hnot⟩ :=
      shift_graph_counterexample hd S _ J R hleft hinter hclosed hbound hno
    exact hnot (h M hm hnorm)



end Problem
