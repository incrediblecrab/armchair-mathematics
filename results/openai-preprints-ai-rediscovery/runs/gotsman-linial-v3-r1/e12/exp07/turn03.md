```lean
theorem vcShatterIndependent {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] (v : ι → V)
    (h : ∀ S : Set ι, ∃ L : V →ₗ[ℝ] ℝ, ∀ i, i ∈ S ↔ 0 ≤ L (v i)) :
    LinearIndependent ℝ v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨L, hL⟩ := h {i | 0 ≤ c i}
  obtain ⟨K, hK⟩ := h {i | c i < 0}
  change ∀ i, 0 ≤ c i ↔ 0 ≤ L (v i) at hL
  change ∀ i, c i < 0 ↔ 0 ≤ K (v i) at hK
  have sumZero (T : V →ₗ[ℝ] ℝ) : ∑ i, c i * T (v i) = 0 := by
    simpa using congrArg T hc
  have hz : ∑ i, c i * (L (v i) - K (v i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, sumZero, sub_zero]
  have hs (i : ι) : 0 ≤ c i * (L (v i) - K (v i)) ∧
      (c i ≠ 0 → 0 < c i * (L (v i) - K (v i))) := by
    rcases lt_trichotomy (c i) 0 with hi | hi | hi
    · have hl : L (v i) < 0 := lt_of_not_ge (mt (hL i).mpr (not_le.mpr hi))
      have hk := (hK i).mp hi
      have hp := mul_pos_of_neg_of_neg hi (sub_neg.mpr (hl.trans_le hk))
      exact ⟨hp.le, fun _ => hp⟩
    · simp [hi]
    · have hk : K (v i) < 0 := lt_of_not_ge (mt (hK i).mpr (not_lt.mpr hi.le))
      have hl := (hL i).mp hi.le
      have hp := mul_pos hi (sub_pos.mpr (hk.trans_le hl))
      exact ⟨hp.le, fun _ => hp⟩
  have heach (j : ι) : c j = 0 := by
    by_contra hj
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hs i).1)).mp hz
    exact ((hs j).2 hj).ne' (hzero j (Finset.mem_univ _))
  first | exact heach | exact funext heach

theorem vcLinearShatterBound {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (v : ι → V)
    (h : ∀ S : Set ι, ∃ L : V →ₗ[ℝ] ℝ, ∀ i, i ∈ S ↔ 0 ≤ L (v i)) :
    Fintype.card ι ≤ Module.finrank ℝ V :=
  (vcShatterIndependent v h).fintype_card_le_finrank

theorem vcPencilShatterBound {ι : Type*} [Fintype ι] (s : ℕ)
    (u v : ι → Fin s → ℝ)
    (h : ∀ S : Set ι, ∃ A : Matrix (Fin s) (Fin s) ℝ, ∀ i,
      i ∈ S ↔ 0 ≤ ∑ j : Fin s × Fin s, A j.1 j.2 * (v i j.1 * u i j.2)) :
    Fintype.card ι ≤ s^2 := by
  classical
  let w (i : ι) (j : Fin s × Fin s) := v i j.1 * u i j.2
  let L (A : Matrix (Fin s) (Fin s) ℝ) : ((Fin s × Fin s) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => ∑ j, A j.1 j.2 * z j
      map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring }
  have hw : ∀ S : Set ι, ∃ T : ((Fin s × Fin s) → ℝ) →ₗ[ℝ] ℝ,
      ∀ i, i ∈ S ↔ 0 ≤ T (w i) := by
    intro S
    obtain ⟨A, hA⟩ := h S
    exact ⟨L A, hA⟩
  simpa [pow_two] using vcLinearShatterBound w hw
```
