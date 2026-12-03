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
    have h := hpre (show v ∈ (⊤ : Submodule ℂ H) from trivial)
    change v - L v • b 0 ∈ D at h
    change L v = 0 at hv
    simpa [hv] using h


end Problem
