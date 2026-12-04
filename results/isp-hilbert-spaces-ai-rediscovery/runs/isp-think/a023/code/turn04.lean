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

-- from e12/library/l00
open Filter Topology in
theorem all_nonzero_cyclic_of_norm_limit_transfer
    {X H : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : X →L[ℂ] X) (T : H →L[ℂ] H)
    (J : X →L[ℂ] H) (B : H →L[ℂ] X)
    (p : ℕ → Polynomial ℂ) (Q : ℕ → H →L[ℂ] H)
    (hS : ∀ N : Submodule ℂ X, IsClosed (N : Set X) →
      (∀ x ∈ N, S x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hJ : DenseRange J) (hB : Function.Injective B)
    (hinter : ∀ x : X, J (S x) = T (J x))
    (hpoly : ∀ n (z : H), Q n z =
      ∑ k ∈ (p n).support, (p n).coeff k • ((T : H → H)^[k]) z)
    (hQ : CauchySeq Q)
    (hcore : ∀ x : X, Tendsto (fun n => Q n (J x)) atTop (𝓝 (J (B (J x))))) :
    ∀ z : H, z ≠ 0 → orbitClosure T z = ⊤ := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hQ
  have hev (z : H) : Tendsto (fun n => Q n z) atTop (𝓝 (L z)) :=
    ((ContinuousLinearMap.apply ℂ H z).continuous.tendsto L).comp hL
  have hr : Set.range J ⊆ {z : H | L z = J (B z)} := by
    rintro _ ⟨x, rfl⟩
    exact tendsto_nhds_unique (hev _) (hcore x)
  have heq (z : H) : L z = J (B z) :=
    closure_minimal hr (isClosed_eq L.continuous (J.continuous.comp B.continuous)) (hJ z)
  intro z hz
  let M := orbitClosure T z
  let N := M.comap J.toLinearMap
  have hc : IsClosed (M : Set H) := orbitClosure_closed T z
  have hQN (n : ℕ) : Q n z ∈ M := by
    rw [hpoly]
    exact M.sum_mem fun k _ => M.smul_mem _ (iterate_mem_orbitClosure T z k)
  have hLz : L z ∈ M := hc.mem_of_tendsto (hev z) (Eventually.of_forall hQN)
  have hBz : B z ∈ N := by
    change J (B z) ∈ M
    rwa [← heq]
  have hi : ∀ x ∈ N, S x ∈ N := by
    intro x hx
    change J (S x) ∈ M
    rw [hinter]
    exact orbitClosure_invariant T z hx
  rcases hS N (hc.preimage J.continuous) hi with hbot | htop
  · rw [hbot] at hBz
    have hz' : B z = 0 := by simpa using hBz
    exact (hz (hB (hz'.trans (map_zero B).symm))).elim
  · have hs : Set.range J ⊆ (M : Set H) := by
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ N := by rw [htop]; trivial
      exact hx
    exact le_antisymm le_top (fun y _ => closure_minimal hs hc (hJ y))

theorem adjacent_invariants_of_missing_split_radius
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (u : H) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hbudget : ‖u‖ ^ 2 = r ^ 2 + s ^ 2)
    (hmiss : ∀ x : H, ‖x‖ = s →
      ∃ n : ℕ, inner ℂ (u - x) (((T : H → H)^[n]) x) ≠ 0) :
    ∃ L K : Submodule ℂ H,
      IsClosed (L : Set H) ∧ IsClosed (K : Set H) ∧
      (∀ x ∈ L, T x ∈ L) ∧ (∀ x ∈ K, T x ∈ K) ∧ L < K ∧
      ∀ M : Submodule ℂ H, IsClosed (M : Set H) → (∀ x ∈ M, T x ∈ M) →
        L ≤ M → M ≤ K → M = L ∨ M = K := by
  classical
  let Good (d : ℝ) (F : Submodule ℂ H) :=
    ∀ z ∈ F, ‖inner ℂ u z‖ ≤ d * ‖z‖
  let Inv (S : H →L[ℂ] H) (F : Submodule ℂ H) := ∀ z ∈ F, S z ∈ F
  have test (d : ℝ) (hd : 0 ≤ d) (F : Submodule ℂ H) (x : H) (hx : x ∈ F)
      (he : ∀ z ∈ F, inner ℂ u z = inner ℂ x z) : Good d F ↔ ‖x‖ ≤ d := by
    constructor
    · intro hg
      have hh := hg x hx
      rw [he x hx] at hh
      have hh' : ‖x‖ ^ 2 ≤ d * ‖x‖ := by
        simpa [inner_self_eq_norm_sq_to_K, norm_pow] using hh
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) (lt_of_le_of_lt hd h)]
    · intro h z hz
      rw [he z hz]
      exact (norm_inner_le_norm x z).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have cut (M : Submodule ℂ H) (hc : IsClosed (M : Set H)) (hi : Inv T M) :
      Good s M ↔ ¬ Good r Mᗮ := by
    haveI : IsClosed (M : Set H) := hc
    letI : CompleteSpace M := IsClosed.completeSpace_coe
    have htop : M ⊔ Mᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
    have hu : u ∈ M ⊔ Mᗮ := by rw [htop]; trivial
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hu
    have horth : inner ℂ x y = 0 := (M.mem_orthogonal _).mp hy x hx
    have hfx : Good s M ↔ ‖x‖ ≤ s := by
      apply test s hs M x hx
      intro z hz
      rw [← hxy, inner_add_left,
        inner_eq_zero_symm.mp ((M.mem_orthogonal _).mp hy z hz), add_zero]
    have hfy : Good r Mᗮ ↔ ‖y‖ ≤ r := by
      apply test r hr Mᗮ y hy
      intro z hz
      rw [← hxy, inner_add_left, (M.mem_orthogonal _).mp hz x hx, zero_add]
    have hsq : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      first
      | simpa [horth] using (norm_add_sq (𝕜 := ℂ) x y)
      | simpa [horth] using (norm_add_sq ℂ x y)
      | exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero horth
      | have selfRe (z : H) : (inner ℂ z z).re = ‖z‖ ^ 2 := by
          first
          | exact (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
          | exact (norm_sq_eq_re_inner ℂ z).symm
          | exact inner_self_eq_norm_sq (𝕜 := ℂ) z
          | exact inner_self_eq_norm_sq ℂ z
          | simpa [pow_two] using (inner_self_eq_norm_mul_norm (𝕜 := ℂ) z)
          | change RCLike.re (inner ℂ z z) = ‖z‖ ^ 2
            exact?
        have he : inner ℂ (x + y) (x + y) = inner ℂ x x + inner ℂ y y := by
          simp only [inner_add_left, inner_add_right, horth, inner_eq_zero_symm.mp horth,
            zero_add, add_zero]
        simpa only [Complex.add_re, selfRe] using congrArg Complex.re he
      | exact?
    rw [hxy, hbudget] at hsq
    have hne : ‖x‖ ≠ s := by
      intro he
      obtain ⟨n, hn⟩ := hmiss x he
      have hm (k : ℕ) : ((T : H → H)^[k]) x ∈ M := by
        induction k with
        | zero => exact hx
        | succ k ih => rw [Function.iterate_succ_apply']; exact hi _ ih
      have hsub : u - x = y := by rw [← hxy]; abel
      apply hn
      rw [hsub]
      exact inner_eq_zero_symm.mp ((M.mem_orthogonal _).mp hy _ (hm n))
    rw [hfx, hfy]
    constructor
    · intro h₁ h₂
      have hlt := lt_of_le_of_ne h₁ hne
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < s + ‖x‖ by linarith [norm_nonneg x]),
        mul_nonneg (sub_nonneg.mpr h₂) (add_nonneg hr (norm_nonneg y))]
    · intro hn
      have h₂ : r < ‖y‖ := lt_of_not_ge hn
      by_contra! h₁
      nlinarith [mul_pos (sub_pos.mpr h₂) (show 0 < ‖y‖ + r by linarith),
        mul_nonneg (sub_nonneg.mpr h₁.le) (add_nonneg (norm_nonneg x) hs)]
  have maxGood (S : H →L[ℂ] H) (E : Submodule ℂ H) (hEc : IsClosed (E : Set H))
      (d : ℝ) : ∃ F, Maximal (fun F : Submodule ℂ H =>
        IsClosed (F : Set H) ∧ Inv S F ∧ F ≤ E ∧ Good d F) F := by
    let D : Set (Submodule ℂ H) :=
      {F | IsClosed (F : Set H) ∧ Inv S F ∧ F ≤ E ∧ Good d F}
    change ∃ F, Maximal (fun F => F ∈ D) F
    apply zorn_le₀
    intro c hc hchain
    by_cases hn : c.Nonempty
    · obtain ⟨F₀, h₀⟩ := hn
      let V : Submodule ℂ H :=
        { carrier := {z | ∃ F ∈ c, z ∈ (F : Submodule ℂ H)}
          zero_mem' := ⟨F₀, h₀, F₀.zero_mem⟩
          add_mem' := by
            rintro x y ⟨F, hF, hx⟩ ⟨G, hG, hy⟩
            rcases hchain.total hF hG with h | h
            · exact ⟨G, hG, G.add_mem (h hx) hy⟩
            · exact ⟨F, hF, F.add_mem hx (h hy)⟩
          smul_mem' := by
            rintro a z ⟨F, hF, hz⟩
            exact ⟨F, hF, F.smul_mem a hz⟩ }
      let U := V.topologicalClosure
      have hUc : IsClosed (U : Set H) := isClosed_closure
      have hVU : V ≤ U := subset_closure
      have hpre : V ≤ U.comap S.toLinearMap := by
        rintro z ⟨F, hF, hz⟩
        exact hVU (show S z ∈ V from ⟨F, hF, (hc hF).2.1 z hz⟩)
      have hiU : U ≤ U.comap S.toLinearMap :=
        closure_minimal
          (show (V : Set H) ⊆ (U.comap S.toLinearMap : Set H) from hpre)
          (hUc.preimage S.continuous)
      have hVE : (V : Set H) ⊆ (E : Set H) := by
        rintro z ⟨F, hF, hz⟩
        exact (hc hF).2.2.1 hz
      have hVG : (V : Set H) ⊆ {z : H | ‖inner ℂ u z‖ ≤ d * ‖z‖} := by
        rintro z ⟨F, hF, hz⟩
        exact (hc hF).2.2.2 z hz
      have hGc : IsClosed {z : H | ‖inner ℂ u z‖ ≤ d * ‖z‖} :=
        isClosed_le (by fun_prop) (by fun_prop)
      refine ⟨U, ⟨hUc, fun z hz => hiU hz, closure_minimal hVE hEc,
        fun z hz => closure_minimal hVG hGc hz⟩, ?_⟩
      intro F hF z hz
      exact hVU (show z ∈ V from ⟨F, hF, hz⟩)
    · refine ⟨⊥, ⟨?_, ?_, bot_le, ?_⟩, fun F hF => (hn ⟨F, hF⟩).elim⟩
      · change IsClosed ({0} : Set H)
        exact isClosed_singleton
      · intro z hz
        have he : z = 0 := by simpa using hz
        simp [he]
      · intro z hz
        have he : z = 0 := by simpa using hz
        simp [he]
  have switch {F G : Submodule ℂ H} (h : F ≤ Gᗮ) : G ≤ Fᗮ := by
    intro z hz
    exact (F.mem_orthogonal _).mpr (fun w hw =>
      inner_eq_zero_symm.mp ((G.mem_orthogonal _).mp (h hw) z hz))
  have rev {F G : Submodule ℂ H} (h : F ≤ G) : Gᗮ ≤ Fᗮ := by
    intro z hz
    exact (F.mem_orthogonal _).mpr (fun w hw => (G.mem_orthogonal _).mp hz w (h hw))
  have bi (F : Submodule ℂ H) (hc : IsClosed (F : Set H)) : (Fᗮ)ᗮ = F := by
    haveI : IsClosed (F : Set H) := hc
    letI : CompleteSpace F := IsClosed.completeSpace_coe
    first | exact F.orthogonal_orthogonal | solve_by_elim | simp
  obtain ⟨L, hL⟩ := maxGood T ⊤ isClosed_univ s
  obtain ⟨A, hA⟩ := maxGood T.adjoint Lᗮ L.isClosed_orthogonal r
  have hLK : L ≤ Aᗮ := switch hA.1.2.2.1
  have hiK : Inv T Aᗮ := by
    intro z hz
    apply (A.mem_orthogonal _).mpr
    intro w hw
    rw [← T.adjoint_inner_left]
    exact (A.mem_orthogonal _).mp hz _ (hA.1.2.1 w hw)
  have hlt : L < Aᗮ := by
    apply lt_of_le_of_ne hLK
    intro he
    have hn := (cut L hL.1.1 hL.1.2.1).mp hL.1.2.2.2
    apply hn
    rw [he, bi A hA.1.1]
    exact hA.1.2.2.2
  refine ⟨L, Aᗮ, hL.1.1, A.isClosed_orthogonal, hL.1.2.1, hiK, hlt, ?_⟩
  intro M hMc hMi hLM hMK
  by_cases hg : Good s M
  · exact Or.inl (le_antisymm (hL.2 ⟨hMc, hMi, le_top, hg⟩ hLM) hLM)
  · have hg' : Good r Mᗮ := by
      by_contra hn
      exact hg ((cut M hMc hMi).mpr hn)
    have hi' : Inv T.adjoint Mᗮ := by
      intro z hz
      apply (M.mem_orthogonal _).mpr
      intro w hw
      rw [T.adjoint_inner_right]
      exact (M.mem_orthogonal _).mp hz _ (hMi w hw)
    have hback : Mᗮ ≤ A :=
      hA.2 ⟨M.isClosed_orthogonal, hi', rev hLM, hg'⟩ (switch hMK)
    have hh := rev hback
    rw [bi M hMc] at hh
    exact Or.inr (le_antisymm hMK hh)



end Problem
