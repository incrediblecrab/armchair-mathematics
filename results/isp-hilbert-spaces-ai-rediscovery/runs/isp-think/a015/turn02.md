```lean
/-- Finite column test for a diagonal Hilbert factorization. For squared matrix
entries `a i j`, the weights bound both the squared norm of each rescaled
column and the squared norm of the diagonal map from ℓ² to ℓ¹. The positive
regularization `δ` can have arbitrarily small sum, even for sparse matrices. -/
theorem diagonal_hilbert_weights_of_column_mixtures
    {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ]
    (a : ι → κ → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (C : ℝ) (htest : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∑ j, Real.sqrt (∑ i, p i * a i j)) ≤ C)
    (δ : κ → ℝ) (hδ : ∀ j, 0 < δ j) :
    ∃ w : κ → ℝ, (∀ j, 0 < w j) ∧ (∑ j, w j) ≤ C + ∑ j, δ j ∧
      ∀ i, (∑ j, a i j / w j) ≤ ∑ j, w j := by
  classical
  let A (i : ι) (j : κ) := a i j + δ j ^ 2
  have mix (v : ι → ℝ) (hv : (∑ i, v i) = 1) (j : κ) :
      (∑ i, v i * A i j) = (∑ i, v i * a i j) + δ j ^ 2 := by
    simp only [A, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hv, one_mul]
  let D := Set.Icc (0 : ℝ) 1
  letI : CompactSpace ↥D := isCompact_iff_compactSpace.mp isCompact_Icc
  let E : Set (ι → ↥D) := {p | (∑ i, (p i : ℝ)) = 1}
  let F (p : ι → ↥D) := ∑ j, Real.sqrt (∑ i, (p i : ℝ) * A i j)
  have hcE : IsClosed E := by
    dsimp only [E]
    exact isClosed_eq (by fun_prop) continuous_const
  have hcF : Continuous F := by dsimp only [F]; fun_prop
  let e (i k : ι) : ℝ := if k = i then 1 else 0
  have he (i k : ι) : e i k ∈ D := by
    by_cases h : k = i <;> simp [D, e, h]
  have hsum_e (i : ι) : (∑ k, e i k) = 1 := by simp [e]
  let i₀ := Classical.choice ‹Nonempty ι›
  have hne : E.Nonempty := ⟨fun k => ⟨e i₀ k, he i₀ k⟩, hsum_e i₀⟩
  obtain ⟨p, hp, hmax⟩ := hcE.isCompact.exists_isMaxOn hne hcF.continuousOn
  have hsum : (∑ i, (p i : ℝ)) = 1 := hp
  let r (j : κ) := ∑ i, (p i : ℝ) * A i j
  let w (j : κ) := Real.sqrt (r j)
  have hraw (j : κ) : 0 ≤ ∑ i, (p i : ℝ) * a i j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (p i).property.1 (ha i j)
  have hr (j : κ) : 0 < r j := by
    dsimp only [r]
    rw [mix _ hsum]
    exact add_pos_of_nonneg_of_pos (hraw j) (sq_pos_of_pos (hδ j))
  have hw (j : κ) : 0 < w j := Real.sqrt_pos.2 (hr j)
  have hw2 (j : κ) : w j ^ 2 = r j := Real.sq_sqrt (hr j).le
  have hcost (j : κ) : w j ≤ Real.sqrt (∑ i, (p i : ℝ) * a i j) + δ j := by
    have hs := hw2 j
    change w j ^ 2 = ∑ i, (p i : ℝ) * A i j at hs
    rw [mix _ hsum] at hs
    nlinarith [Real.sq_sqrt (hraw j), Real.sqrt_nonneg (∑ i, (p i : ℝ) * a i j),
      mul_nonneg (Real.sqrt_nonneg (∑ i, (p i : ℝ) * a i j)) (hδ j).le, hw j, hδ j]
  refine ⟨w, hw, ?_, fun i => ?_⟩
  · calc
      _ ≤ ∑ j, (Real.sqrt (∑ i, (p i : ℝ) * a i j) + δ j) :=
        Finset.sum_le_sum fun j _ => hcost j
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add_right (htest _ (fun i => (p i).property.1) hsum) _
  · let m (t : ℝ) (j : κ) := (1 - t) * r j + t * A i j
    let b (t : ℝ) (j : κ) := (A i j - r j) / (Real.sqrt (m t j) + w j)
    have hneg (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : (∑ j, b t j) ≤ 0 := by
      have ht' := sub_nonneg.mpr ht.2.le
      let q (k : ι) := (1 - t) * (p k : ℝ) + t * e i k
      have hq (k : ι) : q k ∈ D := by
        constructor
        · exact add_nonneg (mul_nonneg ht' (p k).property.1)
            (mul_nonneg ht.1.le (he i k).1)
        · calc
            q k ≤ (1 - t) * 1 + t * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (p k).property.2 ht')
              (mul_le_mul_of_nonneg_left (he i k).2 ht.1.le)
            _ = 1 := by ring
      let q' (k : ι) : ↥D := ⟨q k, hq k⟩
      have hqE : q' ∈ E := by
        change (∑ k, ((1 - t) * (p k : ℝ) + t * e i k)) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hsum_e]
        ring
      have hmom (j : κ) : (∑ k, (q' k : ℝ) * A k j) = m t j := by
        change (∑ k, ((1 - t) * (p k : ℝ) + t * e i k) * A k j) = _
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [e, ite_mul, m, r]
      have hle : (∑ j, Real.sqrt (m t j)) ≤ ∑ j, w j := by
        have h : F q' ≤ F p := by first | exact hmax hqE | exact hmax q' hqE
        simpa only [F, hmom] using h
      have hb (j : κ) : t * b t j = Real.sqrt (m t j) - w j := by
        have hm₀ : 0 ≤ m t j := add_nonneg (mul_nonneg ht' (hr j).le)
          (mul_nonneg ht.1.le (add_nonneg (ha i j) (sq_nonneg _)))
        have hd := (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg (m t j)) (hw j)).ne'
        dsimp only [b]
        rw [← mul_div_assoc, div_eq_iff hd]
        have hid : m t j = (1 - t) * r j + t * A i j := rfl
        nlinarith only [Real.sq_sqrt hm₀, hw2 j, hid]
      have h := sub_nonpos.mpr hle
      rw [← Finset.sum_sub_distrib] at h
      simp_rw [← hb] at h
      rw [← Finset.mul_sum] at h
      by_contra! hpos
      exact (not_lt_of_ge h) (mul_pos ht.1 hpos)
    have hcont (j : κ) : Continuous (fun t => b t j) := by
      have hm : Continuous (fun t => m t j) := by dsimp only [m]; fun_prop
      exact continuous_const.div ((Real.continuous_sqrt.comp hm).add continuous_const)
        (fun t => (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (hw j)).ne')
    have hc : IsClosed {t : ℝ | (∑ j, b t j) ≤ 0} :=
      isClosed_le (continuous_finset_sum _ fun j _ => hcont j) continuous_const
    have hs : Set.Ioo (0 : ℝ) 1 ⊆ {t : ℝ | (∑ j, b t j) ≤ 0} :=
      fun ⦃t⦄ ht => hneg t ht
    have hmem : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    have hzero : (∑ j, b 0 j) ≤ 0 := closure_minimal hs hc hmem
    have htwo (j : κ) : A i j / w j - w j = 2 * b 0 j := by
      have hz : Real.sqrt (m 0 j) = w j := by simp [m, w]
      dsimp only [b]
      rw [hz, ← hw2 j]
      field_simp [(hw j).ne', (add_pos (hw j) (hw j)).ne'] <;> ring
    calc
      (∑ j, a i j / w j) ≤ ∑ j, A i j / w j := by
        apply Finset.sum_le_sum
        intro j _
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (hw j).le
      _ ≤ ∑ j, w j := by
        apply sub_nonpos.mp
        rw [← Finset.sum_sub_distrib]
        simp_rw [htwo]
        rw [← Finset.mul_sum]
        linarith
```
