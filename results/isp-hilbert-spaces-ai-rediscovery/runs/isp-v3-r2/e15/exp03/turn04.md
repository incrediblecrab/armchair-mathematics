```lean
theorem ternary_root_graph
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H]
    (V R : H →L[ℂ] H) (a : ℂ) (ha : a ≠ 0)
    (hR : R ^ 3 = (-(a ^ 2)) • V) :
    ∃ M : Submodule ℂ (H × H × H), IsClosed (M : Set (H × H × H)) ∧
      M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, (V x.2.2, a • x.1, (-a) • x.2.1) ∈ M := by
  let b : ℂ := -(a ^ 2)
  have hb : b ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 ha)
  let L : H →L[ℂ] (H × H × H) :=
    (R ^ 2).prod ((a • R).prod (b • ContinuousLinearMap.id ℂ H))
  let S : (H × H × H) → H := fun x => b⁻¹ • x.2.2
  have hSL (v : H) : S (L v) = v := by
    change b⁻¹ • (b • v) = v
    simp [smul_smul, hb]
  let M := L.toLinearMap.range
  have hfix : (M : Set (H × H × H)) = {x | L (S x) = x} := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact congrArg L (hSL v)
    · intro hx
      exact ⟨S x, hx⟩
  have hS : Continuous S :=
    continuous_const.smul (continuous_snd.comp continuous_snd)
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨M, hfix ▸ isClosed_eq (L.continuous.comp hS) continuous_id, ?_, ?_, ?_⟩
  · intro hm
    have hm' : L v ∈ M := ⟨v, rfl⟩
    rw [hm] at hm'
    have hz : L v = 0 := hm'
    apply hv
    rw [← hSL v, hz]
    exact smul_zero _
  · intro hm
    have hm' : (v, (0 : H), (0 : H)) ∈ M := by simp [hm]
    rw [← SetLike.mem_coe, hfix] at hm'
    have hz : S (v, (0 : H), (0 : H)) = 0 := smul_zero _
    change L (S (v, (0 : H), (0 : H))) = _ at hm'
    rw [hz, map_zero] at hm'
    exact hv (congrArg Prod.fst hm'.symm)
  · rintro _ ⟨u, rfl⟩
    refine ⟨R u, ?_⟩
    change ((R ^ 2) (R u), a • R (R u), b • R u) =
      (V (b • u), a • (R ^ 2) u, (-a) • (a • R u))
    have hc : (R ^ 2) (R u) = b • V u := by
      have hh := congrArg (fun A : H →L[ℂ] H => A u) hR
      simpa only [pow_succ R 2, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.smul_apply] using hh
    rw [hc]
    simp only [map_smul, pow_two, ContinuousLinearMap.mul_apply, smul_smul, b, neg_mul]
```
