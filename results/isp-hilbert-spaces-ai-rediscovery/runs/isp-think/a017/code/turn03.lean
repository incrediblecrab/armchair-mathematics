import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M

-- library carried over from isp-v3-r3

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

-- from e08/library/l00
theorem all_nonzero_cyclic_of_polynomial_transfer
    {X H : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : X →L[ℂ] X) (T : H →L[ℂ] H)
    (J : X →L[ℂ] H) (B : H →L[ℂ] X) (p : Polynomial ℂ)
    (hS : ∀ N : Submodule ℂ X, IsClosed (N : Set X) →
      (∀ x ∈ N, S x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hJ : DenseRange J) (hB : Function.Injective B)
    (hinter : ∀ x : X, J (S x) = T (J x))
    (hpoly : ∀ h : H, J (B h) =
      ∑ n ∈ p.support, p.coeff n • ((T : H → H)^[n]) h) :
    ∀ h : H, h ≠ 0 → orbitClosure T h = ⊤ := by
  intro h hh
  let M := orbitClosure T h
  let N := M.comap J.toLinearMap
  have hc : IsClosed (M : Set H) := orbitClosure_closed T h
  have hcN : IsClosed (N : Set X) := hc.preimage J.continuous
  have hiN : ∀ x ∈ N, S x ∈ N := by
    intro x hx
    change J (S x) ∈ M
    rw [hinter]
    exact orbitClosure_invariant T h hx
  have hBh : B h ∈ N := by
    change J (B h) ∈ M
    rw [hpoly]
    exact M.sum_mem fun n _ => M.smul_mem _ (iterate_mem_orbitClosure T h n)
  rcases hS N hcN hiN with hbot | htop
  · rw [hbot] at hBh
    have hz : B h = 0 := by simpa using hBh
    exact (hh (hB (hz.trans (map_zero B).symm))).elim
  · have hr : Set.range J ⊆ (M : Set H) := by
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ N := by rw [htop]; trivial
      exact hx
    exact le_antisymm le_top (fun y _ => closure_minimal hr hc (hJ y))

-- from e08/library/l01
theorem gram_signed_sum_witness
    {X : Type} [AddCommGroup X] (q : X → ℝ)
    (hpar : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b)
    (x : ℕ → X) (n : ℕ) :
    ∃ s : ℕ → Bool, q 0 + ∑ i ∈ Finset.range n, q (x i) ≤
      q (∑ i ∈ Finset.range n, if s i = true then x i else -x i) := by
  classical
  induction n with
  | zero => exact ⟨fun _ => true, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    let a := ∑ i ∈ Finset.range n, if s i = true then x i else -x i
    change q 0 + ∑ i ∈ Finset.range n, q (x i) ≤ q a at hs
    let t (b : Bool) (i : ℕ) := if i = n then b else s i
    have extend (b : Bool) :
        (∑ i ∈ Finset.range (n + 1), if t b i = true then x i else -x i) =
          a + (if b = true then x n else -x n) := by
      have hpre :
          (∑ i ∈ Finset.range n, if t b i = true then x i else -x i) = a := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [t, (Finset.mem_range.mp hi).ne]
      rw [Finset.sum_range_succ, hpre]
      simp [t]
    by_cases h : q a + q (x n) ≤ q (a + x n)
    · refine ⟨t true, ?_⟩
      rw [extend, Finset.sum_range_succ]
      simp only [if_true]
      linarith
    · refine ⟨t false, ?_⟩
      rw [extend, Finset.sum_range_succ]
      simp only [Bool.false_eq_true, if_false, ← sub_eq_add_neg]
      linarith [hpar a (x n)]

theorem gram_finite_cube_obstruction
    {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (A : X → Y) (q : X → ℝ) (hzero : q 0 = 0)
    (hpar : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b)
    (x : ℕ → X) (n : ℕ) (C : ℝ)
    (hlower : ∀ i < n, ‖A (x i)‖ ^ 2 ≤ q (x i))
    (hupper : ∀ s : ℕ → Bool,
      q (∑ i ∈ Finset.range n, if s i = true then x i else -x i) ≤ C ^ 2) :
    ∑ i ∈ Finset.range n, ‖A (x i)‖ ^ 2 ≤ C ^ 2 := by
  obtain ⟨s, hs⟩ := gram_signed_sum_witness q hpar x n
  rw [hzero, zero_add] at hs
  exact (Finset.sum_le_sum fun i hi => hlower i (Finset.mem_range.mp hi)).trans
    (hs.trans (hupper s))

-- from e08/library/l02
def transferGramTest {K X : Type} [Add X] [SMul K X]
    (e : K → ℂ) (S : X → X) (lower : X → ℝ) (L : ℝ)
    (G : X × X → ℂ) (a : K) (x y z : X) : Prop :=
  G (x, y) = star (G (y, x)) ∧
  G (x, a • y + z) = e a * G (x, y) + G (x, z) ∧
  lower x ≤ (G (x, x)).re ∧
  (G (S x, S x)).re ≤ L ^ 2 * (G (x, x)).re

theorem transferGram_finite_to_global
    {K X : Type} [Add X] [SMul K X]
    (e : K → ℂ) (S : X → X) (lower : X → ℝ) (L : ℝ)
    (R : X × X → ℝ)
    (hfin : ∀ d : Finset (K × X × X × X), ∃ G : X × X → ℂ,
      (∀ i, ‖G i‖ ≤ R i) ∧ ∀ t ∈ d,
        transferGramTest e S lower L G t.1 t.2.1 t.2.2.1 t.2.2.2) :
    ∃ G : X × X → ℂ, (∀ i, ‖G i‖ ≤ R i) ∧
      ∀ a x y z, transferGramTest e S lower L G a x y z := by
  classical
  let D (i : X × X) := Metric.closedBall (0 : ℂ) (R i)
  letI (i : X × X) : CompactSpace ↥(D i) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let V := (i : X × X) → ↥(D i)
  let get (g : V) (i : X × X) : ℂ := (g i).val
  have bound (g : V) (i : X × X) : ‖get g i‖ ≤ R i := by
    have h : dist (get g i) (0 : ℂ) ≤ R i := (g i).property
    simpa only [dist_zero_right] using h
  have ev (i : X × X) : Continuous (fun g : V => get g i) :=
    continuous_subtype_val.comp (continuous_apply i)
  let F (t : K × X × X × X) : Set V :=
    {g | transferGramTest e S lower L (get g) t.1 t.2.1 t.2.2.1 t.2.2.2}
  have closedF (t : K × X × X × X) : IsClosed (F t) := by
    rcases t with ⟨a, x, y, z⟩
    change IsClosed
      ({g : V | get g (x, y) = star (get g (y, x))} ∩
       ({g : V | get g (x, a • y + z) = e a * get g (x, y) + get g (x, z)} ∩
        ({g : V | lower x ≤ (get g (x, x)).re} ∩
         {g : V | (get g (S x, S x)).re ≤ L ^ 2 * (get g (x, x)).re})))
    exact (isClosed_eq (ev _) (ev _).star).inter
      ((isClosed_eq (ev _) ((continuous_const.mul (ev _)).add (ev _))).inter
        ((isClosed_le continuous_const (Complex.continuous_re.comp (ev _))).inter
          (isClosed_le (Complex.continuous_re.comp (ev _))
            (continuous_const.mul (Complex.continuous_re.comp (ev _))))))
  by_contra hn
  have cover : Set.univ ⊆ ⋃ t, (F t)ᶜ := by
    intro g _
    by_contra h
    apply hn
    refine ⟨get g, bound g, fun a x y z => ?_⟩
    by_contra htest
    exact h (Set.mem_iUnion.mpr ⟨(a, x, y, z), htest⟩)
  obtain ⟨d, hd⟩ := (isCompact_univ : IsCompact (Set.univ : Set V)).elim_finite_subcover
    (fun t => (F t)ᶜ) (fun t => (closedF t).isOpen_compl) cover
  obtain ⟨G, hG, htests⟩ := hfin d
  let g : V := fun i => ⟨G i, by
    change dist (G i) (0 : ℂ) ≤ R i
    simpa only [dist_zero_right] using hG i⟩
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hd (Set.mem_univ g))
  obtain ⟨htd, hfail⟩ := Set.mem_iUnion.mp ht
  exact hfail (htests t htd)

-- from e10/library/l00
open Filter Topology

theorem compression_limit_invariant
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (A Q : ℕ → H →L[ℂ] H) (a b : H) (hb : b ≠ 0)
    (C δ : ℝ) (hδ : 0 < δ)
    (hA : ∀ z, Tendsto (fun n => A n z) atTop (𝓝 (T.adjoint z)))
    (hQ : ∀ n z, ‖Q n z‖ ≤ ‖z‖)
    (hstep : ∀ n z, ‖Q n (A n z)‖ ≤ C * ‖Q n z‖)
    (ha : ∀ n, δ ≤ ‖Q n a‖)
    (hsmall : Tendsto (fun n => Q n b) atTop (𝓝 0)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  let D : Submodule ℂ H :=
    { carrier := {z | Tendsto (fun n => Q n z) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change Tendsto (fun n => Q n x) atTop (𝓝 0) at hx
        change Tendsto (fun n => Q n y) atTop (𝓝 0) at hy
        change Tendsto (fun n => Q n (x + y)) atTop (𝓝 0)
        simpa only [map_add, add_zero] using hx.add hy
      smul_mem' := by
        intro c x hx
        change Tendsto (fun n => Q n x) atTop (𝓝 0) at hx
        change Tendsto (fun n => Q n (c • x)) atTop (𝓝 0)
        simpa only [map_smul, smul_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).smul hx }
  have hi (z : H) (hz : z ∈ D) : T.adjoint z ∈ D := by
    change Tendsto (fun n => Q n z) atTop (𝓝 0) at hz
    change Tendsto (fun n => Q n (T.adjoint z)) atTop (𝓝 0)
    have he : Tendsto (fun n => ‖T.adjoint z - A n z‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds :
        Tendsto (fun _ : ℕ => T.adjoint z) atTop (𝓝 (T.adjoint z))).sub (hA z)).norm
    have hl : Tendsto (fun n => ‖T.adjoint z - A n z‖ + C * ‖Q n z‖)
        atTop (𝓝 0) := by
      simpa using he.add ((tendsto_const_nhds :
        Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).mul hz.norm)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) ?_ hl
    intro n
    calc
      ‖Q n (T.adjoint z)‖ = ‖Q n (T.adjoint z - A n z) + Q n (A n z)‖ := by
        rw [map_sub, sub_add_cancel]
      _ ≤ ‖Q n (T.adjoint z - A n z)‖ + ‖Q n (A n z)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hQ n (T.adjoint z - A n z)) (hstep n z)
  have hspan : orbitSpan T.adjoint b ≤ D := by
    apply Submodule.span_le.mpr
    rintro z ⟨k, rfl⟩
    change ((T.adjoint : H → H)^[k]) b ∈ D
    induction k with
    | zero => exact hsmall
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hi _ ih
  have hgap (z : H) (hz : z ∈ D) : δ ≤ ‖a - z‖ := by
    change Tendsto (fun n => Q n z) atTop (𝓝 0) at hz
    have hl : Tendsto (fun n => ‖a - z‖ + ‖Q n z‖) atTop (𝓝 ‖a - z‖) := by
      simpa using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => ‖a - z‖) atTop (𝓝 ‖a - z‖)).add hz.norm
    apply ge_of_tendsto hl
    apply Eventually.of_forall
    intro n
    calc
      δ ≤ ‖Q n a‖ := ha n
      _ = ‖Q n (a - z) + Q n z‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ ‖Q n (a - z)‖ + ‖Q n z‖ := norm_add_le _ _
      _ ≤ ‖a - z‖ + ‖Q n z‖ := add_le_add (hQ n (a - z)) le_rfl
  let K := orbitClosure T.adjoint b
  have hproper : K ≠ ⊤ := by
    intro heq
    have hm : a ∈ K := by rw [heq]; trivial
    have hs : (orbitSpan T.adjoint b : Set H) ⊆ {z : H | δ ≤ ‖a - z‖} :=
      fun z hz => hgap z (hspan hz)
    have hc : IsClosed {z : H | δ ≤ ‖a - z‖} :=
      isClosed_le continuous_const (by fun_prop)
    have hh : δ ≤ ‖a - a‖ := closure_minimal hs hc hm
    exact hδ.not_ge (by simpa using hh)
  haveI : IsClosed (K : Set H) := orbitClosure_closed _ _
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  refine ⟨Kᗮ, K.isClosed_orthogonal,
    fun h => hproper (Submodule.orthogonal_eq_bot_iff.mp h), ?_, ?_⟩
  · intro h
    have hm : b ∈ K := iterate_mem_orbitClosure T.adjoint b 0
    rw [(K.orthogonal_eq_top_iff).mp h] at hm
    exact hb (by simpa using hm)
  · intro x hx
    apply (K.mem_orthogonal _).mpr
    intro z hz
    rw [← T.adjoint_inner_left]
    exact (K.mem_orthogonal _).mp hx _ (orbitClosure_invariant T.adjoint b hz)

open scoped ENNReal in
set_option maxHeartbeats 1500000 in
theorem hilbert_core_for_countably_many_contractions
    {X E : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [TopologicalSpace.SeparableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : X →L[ℂ] E) (F : ℕ → X →L[ℂ] X)
    (hF : ∀ i x, ‖F i x‖ ≤ ‖x‖) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (_ : TopologicalSpace.SeparableSpace H)
      (J : X →L[ℂ] H), DenseRange J ∧ (∀ x, ‖U x‖ ≤ ‖J x‖) ∧
      ∀ i x, ‖J (F i x)‖ ≤ (2 : ℝ) ^ (i + 1) * ‖J x‖ := by
  classical
  let enc : List ℕ → ℕ := List.foldr (fun i k => 2 ^ i * (2 * k + 1)) 0
  have enc_pos (i : ℕ) (w : List ℕ) : 0 < enc (i :: w) := by
    change 0 < 2 ^ i * (2 * enc w + 1)
    positivity
  have parts (i j k l : ℕ) (h : 2 ^ i * (2*k+1) = 2 ^ j * (2*l+1)) :
      i = j ∧ k = l := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => simp only [pow_zero, one_mul] at h; exact ⟨rfl, by omega⟩
      | succ j =>
        have he : 2*k+1 = 2*(2^j*(2*l+1)) := by
          simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
        omega
    | succ i ih =>
      cases j with
      | zero =>
        have he : 2*(2^i*(2*k+1)) = 2*l+1 := by
          simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
        omega
      | succ j =>
        have he : 2*(2^i*(2*k+1)) = 2*(2^j*(2*l+1)) := by
          simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
        obtain ⟨hij, hkl⟩ := ih j (by omega)
        exact ⟨congrArg Nat.succ hij, hkl⟩
  have henc : Function.Injective enc := by
    intro u
    induction u with
    | nil =>
      intro v h
      cases v with
      | nil => rfl
      | cons j v => exact ((enc_pos j v).ne' h.symm).elim
    | cons i u ih =>
      intro v h
      cases v with
      | nil => exact ((enc_pos i u).ne' h).elim
      | cons j v =>
        obtain ⟨hij, huv⟩ := parts i j (enc u) (enc v) h
        rw [hij, ih huv]

  let r (i : ℕ) : ℝ := 2 ^ (i + 1)
  have hr (i : ℕ) : 0 < r i := by dsimp [r]; positivity
  let col : List ℕ → X →L[ℂ] E :=
    List.foldr (fun i B => (r i : ℂ)⁻¹ • B.comp (F i)) U
  have step (i : ℕ) (w : List ℕ) (x : X) :
      ‖col (i :: w) x‖ = (r i)⁻¹ * ‖col w (F i x)‖ := by
    change ‖(r i : ℂ)⁻¹ • col w (F i x)‖ = _
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos (hr i)]
  have bound (w : List ℕ) (x : X) :
      ((enc w : ℝ) + 1) * ‖col w x‖ ≤ ‖U‖ * ‖x‖ := by
    induction w generalizing x with
    | nil => simpa [enc, col] using U.le_opNorm x
    | cons i w ih =>
      have he : (enc (i :: w) : ℝ) + 1 ≤ r i * ((enc w : ℝ) + 1) := by
        change ((2 ^ i * (2 * enc w + 1) : ℕ) : ℝ) + 1 ≤
          2 ^ (i+1) * ((enc w : ℝ) + 1)
        push_cast
        rw [pow_succ]
        nlinarith [show (1 : ℝ) ≤ 2 ^ i from one_le_pow₀ (by norm_num)]
      calc
        _ ≤ (r i * ((enc w : ℝ) + 1)) * ‖col (i :: w) x‖ :=
          mul_le_mul_of_nonneg_right he (norm_nonneg _)
        _ = ((enc w : ℝ) + 1) * ‖col w (F i x)‖ := by
          rw [step]
          field_simp [(hr i).ne']
        _ ≤ ‖U‖ * ‖F i x‖ := ih _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hF i x) (norm_nonneg _)

  let wt (w : List ℕ) : ℝ := 1 / ((enc w : ℝ) + 1)
  have hseries : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
    have htwo : 1 < (2 : ℕ) := by decide
    first
    | exact Real.summable_one_div_nat_pow.mpr htwo
    | exact summable_one_div_nat_pow.mpr htwo
    | exact?
  have hshift : Summable (fun n : ℕ => 1 / ((n+1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 hseries
  have hwt : Summable (fun w : List ℕ => wt w ^ 2) := by
    simpa [wt, one_div, inv_pow, Function.comp_def] using hshift.comp_injective henc
  have major (x : X) (w : List ℕ) :
      ‖col w x‖ ^ 2 ≤ wt w ^ 2 * (‖U‖ * ‖x‖) ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [show wt w * (‖U‖ * ‖x‖) = (‖U‖ * ‖x‖) / ((enc w : ℝ) + 1) by
      dsimp [wt]; ring]
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [mul_comm ‖col w x‖] using bound w x
  have hsum (x : X) : Summable (fun w : List ℕ => ‖col w x‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (major x) (hwt.mul_right _)

  let V := lp (fun _ : List ℕ => E) 2
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem (x : X) : Memℓp (fun w : List ℕ => col w x) 2 := by
    first
    | simpa [Memℓp, Real.rpow_two] using hsum x
    | apply (memℓp_gen_iff hp).2
      simpa only [htwo, Real.rpow_two] using hsum x
    | have h : Summable (fun w : List ℕ => ‖col w x‖ ^ (2 : ℝ≥0∞).toReal) := by
        simpa only [htwo, Real.rpow_two] using hsum x
      exact?
  let L : X →ₗ[ℂ] V :=
    { toFun := fun x => ⟨fun w => col w x, hmem x⟩
      map_add' := fun x y => Subtype.ext (funext fun w => (col w).map_add x y)
      map_smul' := fun a x => Subtype.ext (funext fun w => (col w).map_smul a x) }
  have energy (x : X) : ‖L x‖ ^ 2 = ∑' w : List ℕ, ‖col w x‖ ^ 2 := by
    let v : lp (fun _ : List ℕ => E) 2 := L x
    have hcoord (w : List ℕ) : v w = col w x := rfl
    have he : ‖v‖ ^ (2 : ℝ≥0∞).toReal = ∑' w, ‖v w‖ ^ (2 : ℝ≥0∞).toReal := by
      first | apply lp.norm_rpow_eq_tsum <;> norm_num | exact?
    calc
      ‖L x‖ ^ 2 = ‖v‖ ^ 2 := rfl
      _ = ∑' w : List ℕ, ‖v w‖ ^ 2 := by simpa only [htwo, Real.rpow_two] using he
      _ = _ := tsum_congr fun w => congrArg (fun y : E => ‖y‖ ^ (2 : ℕ)) (hcoord w)

  let C := Real.sqrt (∑' w : List ℕ, wt w ^ 2) * ‖U‖
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hL (x : X) : ‖L x‖ ≤ C * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [energy]
    calc
      _ ≤ ∑' w : List ℕ, wt w ^ 2 * (‖U‖ * ‖x‖) ^ 2 :=
        (hsum x).tsum_le_tsum (major x) (hwt.mul_right _)
      _ = (C * ‖x‖) ^ 2 := by
        rw [tsum_mul_right]
        simp only [C, mul_pow, Real.sq_sqrt (tsum_nonneg fun w : List ℕ => sq_nonneg (wt w))]
        ring
  have anchor (x : X) : ‖U x‖ ≤ ‖L x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [energy]
    simpa [col] using (hsum x).sum_le_tsum ({[]} : Finset (List ℕ))
      (fun _ _ => sq_nonneg _)
  have liftBound (i : ℕ) (x : X) : ‖L (F i x)‖ ≤ r i * ‖L x‖ := by
    have inj : Function.Injective (List.cons i : List ℕ → List ℕ) :=
      fun _ _ h => (List.cons.inj h).2
    have hsub : (∑' w : List ℕ, ‖col (i :: w) x‖ ^ 2) ≤
        ∑' w : List ℕ, ‖col w x‖ ^ 2 := by
      have hs := (hsum x).comp_injective inj
      apply le_of_tendsto hs.hasSum
      apply Filter.Eventually.of_forall
      intro s
      calc
        _ = ∑ v ∈ s.image (List.cons i), ‖col v x‖ ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ hab => inj hab)]
          rfl
        _ ≤ _ := (hsum x).sum_le_tsum _ (fun _ _ => sq_nonneg _)
    have he (w : List ℕ) :
        ‖col w (F i x)‖ ^ 2 = ‖col (i :: w) x‖ ^ 2 * r i ^ 2 := by
      rw [step]
      field_simp [(hr i).ne']
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hr i).le (norm_nonneg _))).mp
    rw [energy, mul_pow, energy]
    calc
      _ = (∑' w : List ℕ, ‖col (i :: w) x‖ ^ 2) * r i ^ 2 := by
        simp_rw [he]
        rw [tsum_mul_right]
      _ ≤ _ := by
        simpa only [mul_comm (r i ^ 2)] using
          mul_le_mul_of_nonneg_right hsub (sq_nonneg (r i))

  let K := (LinearMap.range L).topologicalClosure
  have hK : IsClosed (K : Set V) := isClosed_closure
  letI : CompleteSpace K := hK.completeSpace_coe
  let L' := L.codRestrict K (fun x => subset_closure
    (show L x ∈ LinearMap.range L from ⟨x, rfl⟩))
  let J : X →L[ℂ] K := L'.mkContinuous C hL
  have hden : DenseRange J := by
    intro y
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp
      (show (y : V) ∈ closure (LinearMap.range L : Set V) from y.property) ε hε
    obtain ⟨x, rfl⟩ := hv
    exact ⟨J x, ⟨x, rfl⟩, hdist⟩
  have hc : Continuous J := J.continuous
  letI : TopologicalSpace.SeparableSpace K := by
    first | exact hden.separableSpace hc | exact hc.separableSpace hden | exact?
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, J, hden,
    anchor, liftBound⟩

set_option maxHeartbeats 1000000 in
private theorem factorableLimit_coreTransfer
    {X H : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hdim : ¬ FiniteDimensional ℂ X)
    (S A : X →L[ℂ] X) (J : X →L[ℂ] H)
    (hS : ∀ N : Submodule ℂ X, IsClosed (N : Set X) →
      (∀ x ∈ N, S x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hA : Function.Injective A) (hAS : ∀ x, A (S x) = S (A x))
    (hJ : DenseRange J) (b d : ℝ)
    (hb : ∀ x, ‖A x‖ ≤ b * ‖J x‖)
    (hd : ∀ x, ‖J (S x)‖ ≤ d * ‖J x‖)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (c : ℕ → ℂ), ∀ x : X,
      ‖J (A x - ∑ k ∈ Finset.range m, c k • ((S : X → X)^[k]) x)‖ ≤
        ε * ‖J x‖) :
    ¬ P := by
  classical
  have hJi : Function.Injective J := by
    intro x y h
    apply hA
    apply sub_eq_zero.mp
    have hh : ‖A x - A y‖ ≤ 0 := by
      simpa only [map_sub, h, sub_self, norm_zero, mul_zero] using hb (x - y)
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))

  have extendCore {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
      (F : X →L[ℂ] Y) (a : ℝ) (ha : ∀ x, ‖F x‖ ≤ a * ‖J x‖) :
      ∃ L : H →L[ℂ] Y, ∀ x, L (J x) = F x := by
    let D := LinearMap.range J.toLinearMap
    let e : X ≃ₗ[ℂ] D := LinearEquiv.ofInjective J.toLinearMap hJi
    let l : D →ₗ[ℂ] Y := F.toLinearMap.comp e.symm.toLinearMap
    let f := l.mkContinuous a (fun z => by
      obtain ⟨x, rfl⟩ := e.surjective z
      change ‖F (e.symm (e x))‖ ≤ a * ‖J x‖
      rw [e.symm_apply_apply]
      exact ha x)
    have hden : DenseRange D.subtypeL := by
      have hs : Set.range J ⊆ Set.range D.subtypeL := by
        rintro _ ⟨x, rfl⟩
        exact ⟨e x, rfl⟩
      exact fun y => closure_mono hs (hJ y)
    have hui : IsUniformInducing D.subtypeL := by
      change IsUniformInducing ((↑) : D → H)
      exact (isUniformInducing_iff Subtype.val).mpr rfl
    refine ⟨f.extend D.subtypeL, fun x => ?_⟩
    calc
      f.extend D.subtypeL (D.subtypeL (e x)) = f (e x) := f.extend_eq hden hui _
      _ = F x := by
        change F (e.symm (e x)) = F x
        rw [e.symm_apply_apply]

  obtain ⟨B, hBJ⟩ := extendCore A b hb
  obtain ⟨T, hTJ⟩ := extendCore (J.comp S) d hd
  change ∀ x, T (J x) = J (S x) at hTJ
  have hBT (y : H) : B (T y) = S (B y) := by
    have hs : Set.range J ⊆ {v : H | B (T v) = S (B v)} := by
      rintro _ ⟨x, rfl⟩
      change B (T (J x)) = S (B (J x))
      simp only [hTJ, hBJ, hAS]
    exact closure_minimal hs
      (isClosed_eq (B.continuous.comp T.continuous) (S.continuous.comp B.continuous))
      (hJ y)
  have hiter (k : ℕ) (x : X) :
      ((T : H → H)^[k]) (J x) = J (((S : X → X)^[k]) x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' (T : H → H),
        Function.iterate_succ_apply' (S : X → X), ih, hTJ]

  have hmem (z : H) : J (B z) ∈ orbitClosure T z := by
    change J (B z) ∈ closure (orbitSpan T z : Set H)
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let η := ε / (‖z‖ + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨m, c, hc⟩ := hp η hη
    let w (v : H) := ∑ k ∈ Finset.range m, c k • ((T : H → H)^[k]) v
    have hw : Continuous w :=
      continuous_finsetSum _ (fun k _ => continuous_const.smul (T.continuous.iterate k))
    have hwJ (x : X) :
        w (J x) = J (∑ k ∈ Finset.range m, c k • ((S : X → X)^[k]) x) := by
      simp only [w, hiter, map_sum, map_smul]
    have hs : Set.range J ⊆ {v : H | ‖J (B v) - w v‖ ≤ η * ‖v‖} := by
      rintro _ ⟨x, rfl⟩
      change ‖J (B (J x)) - w (J x)‖ ≤ η * ‖J x‖
      rw [hBJ, hwJ, ← map_sub]
      exact hc x
    have herr : ‖J (B z) - w z‖ ≤ η * ‖z‖ := closure_minimal hs
      (isClosed_le ((J.continuous.comp B.continuous).sub hw).norm
        (continuous_const.mul continuous_norm)) (hJ z)
    have hlt : η * ‖z‖ < ε := calc
      η * ‖z‖ < η * (‖z‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hη
      _ = ε := div_mul_cancel₀ ε (by positivity : ‖z‖ + 1 ≠ 0)
    have hdist : dist (J (B z)) (w z) < ε := by
      rw [dist_eq_norm]
      exact herr.trans_lt hlt
    have hk (k : ℕ) : ((T : H → H)^[k]) z ∈ orbitSpan T z :=
      Submodule.subset_span ⟨k, rfl⟩
    exact ⟨w z, (orbitSpan T z).sum_mem
      (fun k _ => (orbitSpan T z).smul_mem _ (hk k)), hdist⟩

  have hcyc (z : H) (hz : B z ≠ 0) : orbitClosure T z = ⊤ := by
    let M := orbitClosure T z
    let N := M.comap J.toLinearMap
    have hc : IsClosed (M : Set H) := orbitClosure_closed T z
    have hi : ∀ x ∈ N, S x ∈ N := by
      intro x hx
      change J (S x) ∈ M
      rw [← hTJ]
      exact orbitClosure_invariant T z hx
    rcases hS N (hc.preimage J.continuous) hi with he | he
    · have h : B z ∈ N := hmem z
      rw [he] at h
      exact (hz (by simpa using h)).elim
    · have hs : Set.range J ⊆ (M : Set H) := by
        rintro _ ⟨x, rfl⟩
        change x ∈ N
        rw [he]
        trivial
      exact le_antisymm le_top (fun y _ => closure_minimal hs hc (hJ y))

  let D := LinearMap.ker B.toLinearMap
  haveI : IsClosed (D : Set H) := B.isClosed_ker
  letI : CompleteSpace D := IsClosed.completeSpace_coe
  let K : Submodule ℂ H := Dᗮ
  haveI : IsClosed (K : Set H) := D.isClosed_orthogonal
  letI : CompleteSpace K := IsClosed.completeSpace_coe
  have hK0 (z : K) (hz : B z = 0) : z = 0 := by
    have hh := (D.mem_orthogonal _).mp z.property (z : H) (show (z : H) ∈ D from hz)
    exact Subtype.ext (by simpa using hh)
  have hdimK : ¬ FiniteDimensional ℂ K := by
    intro hK
    letI : FiniteDimensional ℂ K := hK
    let L : K →ₗ[ℂ] X := B.toLinearMap.comp K.subtype
    have hsup : D ⊔ Dᗮ = ⊤ := D.isCompl_orthogonal.sup_eq_top
    have hr (x : X) : A x ∈ LinearMap.range L := by
      have hx : J x ∈ D ⊔ Dᗮ := by rw [hsup]; trivial
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨v, hv⟩, ?_⟩
      change B v = A x
      rw [← hBJ, ← huv, map_add, show B u = 0 from hu, zero_add]
    let L' := A.toLinearMap.codRestrict (LinearMap.range L) hr
    have hi : Function.Injective L' :=
      fun x y h => hA (congrArg Subtype.val h)
    letI : FiniteDimensional ℂ (LinearMap.range L) := inferInstance
    exact hdim (FiniteDimensional.of_injective L' hi)
  have hstar (z : K) : T.adjoint (z : H) ∈ K := by
    apply (D.mem_orthogonal _).mpr
    intro u hu
    rw [T.adjoint_inner_right]
    apply (D.mem_orthogonal _).mp z.property
    change B (T u) = 0
    rw [hBT, show B u = 0 from hu, map_zero]
  let R : K →L[ℂ] K :=
    { toFun := fun z => ⟨T.adjoint z, hstar z⟩
      map_add' := fun u v => Subtype.ext (map_add T.adjoint (u : H) (v : H))
      map_smul' := fun c u => Subtype.ext (map_smul T.adjoint c (u : H))
      cont := by fun_prop }
  intro hP
  obtain ⟨M, hclosed, hbot, htop, hinv⟩ := hP K hdimK R
  haveI : IsClosed (M : Set K) := hclosed
  letI : CompleteSpace M := IsClosed.completeSpace_coe
  have pick (U : Submodule ℂ K) (hu : U ≠ ⊥) : ∃ z ∈ U, z ≠ (0 : K) := by
    by_contra! hh
    apply hu
    exact le_antisymm (fun z hz => by simpa using hh z hz) bot_le
  obtain ⟨z, hz, hz0⟩ := pick Mᗮ (fun h => htop (Submodule.orthogonal_eq_bot_iff.mp h))
  obtain ⟨w, hw, hw0⟩ := pick M hbot
  have hc := hcyc (z : H) (fun h => hz0 (hK0 z h))
  have hpow (n : ℕ) : ((R : K → K)^[n]) w ∈ M := by
    induction n with
    | zero => exact hw
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hinv _ ih
  have hpair (n : ℕ) (x : H) :
      inner ℂ ((((R : K → K)^[n]) w : K) : H) x =
        inner ℂ (w : H) (((T : H → H)^[n]) x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply' (R : K → K), Function.iterate_succ_apply (T : H → H)]
      change inner ℂ (T.adjoint _) x = _
      rw [T.adjoint_inner_left]
      exact ih (T x)
  let f := (InnerProductSpace.toDual ℂ H) (w : H)
  have hf : orbitClosure T (z : H) ≤ LinearMap.ker f.toLinearMap := by
    apply orbitClosure_le_of_iterates_mem T (z : H) _ f.isClosed_ker
    intro n
    change inner ℂ (w : H) (((T : H → H)^[n]) (z : H)) = 0
    rw [← hpair]
    exact (M.mem_orthogonal _).mp hz _ (hpow n)
  rw [hc] at hf
  have hh : inner ℂ (w : H) (w : H) = 0 :=
    hf (show (w : H) ∈ (⊤ : Submodule ℂ H) from trivial)
  exact hw0 (Subtype.ext (by simpa using hh))

set_option maxHeartbeats 1200000 in
theorem notP_of_factorable_polynomial_limit
    {X E : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (hdim : ¬ FiniteDimensional ℂ X)
    (S A : X →L[ℂ] X) (U : X →L[ℂ] E) (V : E →L[ℂ] X)
    (hS : ∀ N : Submodule ℂ X, IsClosed (N : Set X) →
      (∀ x ∈ N, S x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hA : A ≠ 0) (hVU : ∀ x, A x = V (U x))
    (hp : ∀ ε : ℝ, 0 < ε → ∃ (Q : X →L[ℂ] X) (m : ℕ) (c : ℕ → ℂ),
      ‖A - Q‖ ≤ ε ∧ ∀ x, Q x = ∑ k ∈ Finset.range m, c k • ((S : X → X)^[k]) x) :
    ¬ P := by
  classical
  have hAS (x : X) : A (S x) = S (A x) := by
    let C : Set (X →L[ℂ] X) := {Q | Q (S x) = S (Q x)}
    have hc : IsClosed C :=
      isClosed_eq (ContinuousLinearMap.apply ℂ X (S x)).continuous
        (S.continuous.comp (ContinuousLinearMap.apply ℂ X x).continuous)
    change A ∈ C
    rw [← hc.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨Q, m, c, herr, he⟩ := hp (ε / 2) (half_pos hε)
    refine ⟨Q, ?_, ?_⟩
    · change Q (S x) = S (Q x)
      rw [he (S x), he x]
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Function.iterate_succ_apply (S : X → X) k x, Function.iterate_succ_apply']
    · rw [dist_eq_norm]
      exact herr.trans_lt (half_lt_self hε)
  have hker : LinearMap.ker A.toLinearMap = ⊥ := by
    rcases hS _ A.isClosed_ker (by
      intro x hx
      change A (S x) = 0
      rw [hAS, show A x = 0 from hx, map_zero]) with h | h
    · exact h
    · exfalso
      apply hA
      apply ContinuousLinearMap.ext
      intro x
      have hx : x ∈ LinearMap.ker A.toLinearMap := by rw [h]; trivial
      exact hx
  have hAi : Function.Injective A := LinearMap.ker_eq_bot.mp hker

  let d : ℝ := ‖S‖ + 1
  let r (n : ℕ) : ℝ := ((n : ℝ) + 1) * 2 ^ (n + 2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  choose Q m c hnorm heval using (fun n : ℕ => hp (r n)⁻¹ (inv_pos.mpr (hr n)))
  let F : ℕ → X →L[ℂ] X
    | 0 => ((d⁻¹ : ℝ) : ℂ) • S
    | n + 1 => (r n : ℂ) • (A - Q n)
  have scale {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
      (t : ℝ) (ht : 0 < t) (y : Y) : ‖(t : ℂ) • y‖ = t * ‖y‖ := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hF (i : ℕ) (x : X) : ‖F i x‖ ≤ ‖x‖ := by
    cases i with
    | zero =>
      change ‖((d⁻¹ : ℝ) : ℂ) • S x‖ ≤ ‖x‖
      rw [scale _ (inv_pos.mpr hd)]
      have hs : ‖S‖ ≤ d := by dsimp [d]; linarith
      calc
        _ ≤ d⁻¹ * (d * ‖x‖) := mul_le_mul_of_nonneg_left
          ((S.le_opNorm x).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
          (inv_nonneg.mpr hd.le)
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
    | succ n =>
      change ‖(r n : ℂ) • ((A - Q n) x)‖ ≤ ‖x‖
      rw [scale _ (hr n)]
      calc
        _ ≤ r n * ((r n)⁻¹ * ‖x‖) := mul_le_mul_of_nonneg_left
          (((A - Q n).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hnorm n) (norm_nonneg _))) (hr n).le
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (hr n).ne', one_mul]
  obtain ⟨H, nH, iH, cH, sH, J, hJ, hU, hB⟩ :=
    hilbert_core_for_countably_many_contractions U F hF
  letI := nH
  letI := iH
  letI := cH
  letI := sH
  apply factorableLimit_coreTransfer hdim S A J hS hAi hAS hJ ‖V‖ (2 * d)
  · intro x
    rw [hVU]
    exact (V.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hU x) (norm_nonneg _))
  · intro x
    have hh := hB 0 x
    change ‖J (((d⁻¹ : ℝ) : ℂ) • S x)‖ ≤ (2 : ℝ) ^ (0 + 1 : ℕ) * ‖J x‖ at hh
    rw [map_smul, scale _ (inv_pos.mpr hd)] at hh
    calc
      ‖J (S x)‖ = d * (d⁻¹ * ‖J (S x)‖) := by rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
      _ ≤ d * ((2 : ℝ) ^ (0 + 1 : ℕ) * ‖J x‖) := mul_le_mul_of_nonneg_left hh hd.le
      _ = _ := by ring
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
    refine ⟨m n, c n, fun x => ?_⟩
    rw [← heval n x]
    have hh := hB (n + 1) x
    change ‖J ((r n : ℂ) • ((A - Q n) x))‖ ≤ (2 : ℝ) ^ (n + 2) * ‖J x‖ at hh
    rw [map_smul, scale _ (hr n)] at hh
    change r n * ‖J (A x - Q n x)‖ ≤ _ at hh
    have hone : 1 ≤ ((n : ℝ) + 1) * ε := by
      have hm := mul_lt_mul_of_pos_right hn hε
      rw [inv_mul_cancel₀ hε.ne'] at hm
      nlinarith
    have hcoef : (2 : ℝ) ^ (n + 2) ≤ r n * ε := calc
      (2 : ℝ) ^ (n + 2) = 1 * 2 ^ (n + 2) := (one_mul _).symm
      _ ≤ (((n : ℝ) + 1) * ε) * 2 ^ (n + 2) :=
        mul_le_mul_of_nonneg_right hone (by positivity)
      _ = r n * ε := by dsimp [r]; ring
    by_contra! h
    apply (mul_lt_mul_of_pos_left h (hr n)).not_ge
    calc
      r n * ‖J (A x - Q n x)‖ ≤ _ := hh
      _ ≤ (r n * ε) * ‖J x‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ = r n * (ε * ‖J x‖) := mul_assoc .. 



end Problem
