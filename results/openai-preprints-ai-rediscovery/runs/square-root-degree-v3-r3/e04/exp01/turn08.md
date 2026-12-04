```lean
noncomputable section
open Classical

def qfUp {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (w : Finset ι → R) (s : Finset ι) : R :=
  ∑ t ∈ Finset.univ.filter (fun t : Finset ι => s ⊆ t), w t

theorem qf_integer_of_up {ι : Type*} [Fintype ι] (g : Finset ι → ℝ)
    (hu : ∀ s, ∃ z : ℤ, qfUp g s = z) (s : Finset ι) :
    ∃ z : ℤ, g s = z := by
  apply Finset.strongDownwardInduction (n := Fintype.card ι) (s := s) _ (Finset.card_le_univ s)
  intro s ih _
  let U := Finset.univ.filter (fun t : Finset ι => s ⊆ t)
  have hs : s ∈ U := by simp [U]
  have hi (t : Finset ι) (ht : t ∈ U.erase s) : ∃ z : ℤ, g t = z := by
    obtain ⟨hn, hu⟩ := Finset.mem_erase.mp ht
    have hst := (Finset.mem_filter.mp hu).2
    exact ih (Finset.card_le_univ t) (lt_of_le_of_ne hst hn.symm)
  obtain ⟨z, hz⟩ := hu s
  change ∑ t ∈ U, g t = z at hz
  have he := Finset.sum_erase_add U g hs
  rw [hz] at he
  refine ⟨z - ∑ t ∈ U.erase s, ⌊g t⌋, ?_⟩
  have hh : ∑ t ∈ U.erase s, g t = ∑ t ∈ U.erase s, (⌊g t⌋ : ℝ) := by
    apply Finset.sum_congr rfl
    intro t ht
    obtain ⟨v,hv⟩ := hi t ht
    simp [hv]
  push_cast
  linarith

theorem qf_scaled_integer {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (hd : fourierDegree f ≤ 5)
    (hzero : ∃ z : ℤ, 16 * qfUp (fourierCoeff f) ∅ = z)
    (hlat : ∀ s : Finset ι, s.Nonempty →
      ∃ z : ℤ, (2 : ℝ)^s.card * qfUp (fourierCoeff f) s = 2 * z) :
    ∃ w : Finset ι → ℤ, ∀ s, 16 * fourierCoeff f s = w s := by
  apply Classical.axiomOfChoice
  apply qf_integer_of_up (fun t => 16 * fourierCoeff f t)
  intro s
  have hscale : qfUp (fun t => 16 * fourierCoeff f t) s = 16 * qfUp (fourierCoeff f) s := by
    simp [qfUp, Finset.mul_sum]
  rw [hscale]
  by_cases he : s = ∅
  · simpa [he] using hzero
  by_cases h : s.card ≤ 5
  · obtain ⟨z, hz⟩ := hlat s (Finset.nonempty_iff_ne_empty.mpr he)
    have hpow : (2 : ℝ)^(5 - s.card) * 2^s.card = 32 := by
      rw [← pow_add, Nat.sub_add_cancel h]
      norm_num
    refine ⟨(2 : ℤ)^(5 - s.card) * z, ?_⟩
    push_cast
    linear_combination ((2 : ℝ)^(5 - s.card) * hz - qfUp (fourierCoeff f) s * hpow) / 2
  · refine ⟨0, ?_⟩
    have hz : qfUp (fourierCoeff f) s = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      exact feedback_coeff_zero f t (lt_of_lt_of_le (by omega)
        (Finset.card_le_card (Finset.mem_filter.mp ht).2))
    simp [hz]

theorem qf_incidence_sum {ι : Type*} [Fintype ι] (w : Finset ι → ℤ)
    (r : Finset ι) (k : ℕ) :
    (∑ t ∈ Finset.univ.filter (fun t : Finset ι => r ⊆ t ∧ (t \ r).card = k), qfUp w t) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset ι => r ⊆ s),
        ((s \ r).card.choose k : ℤ) * w s := by
  let T := Finset.univ.filter (fun t : Finset ι => r ⊆ t ∧ (t \ r).card = k)
  have cnt (s : Finset ι) (hrs : r ⊆ s) :
      (T.filter (fun t => t ⊆ s)).card = (s \ r).card.choose k := by
    rw [← Finset.card_powersetCard]
    apply Finset.card_bij' (fun t _ => t \ r) (fun u _ => u ∪ r)
    · intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff ht.2 le_rfl, ht.1.2⟩
    · intro u hu
      obtain ⟨hu, hk⟩ := Finset.mem_powersetCard.mp hu
      have hh : (u ∪ r) \ r = u := by
        ext i
        have h : i ∈ u → i ∉ r := fun hi => (Finset.mem_sdiff.mp (hu hi)).2
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hh, hk, and_true]
      exact ⟨Finset.subset_union_right, Finset.union_subset (hu.trans Finset.sdiff_subset) hrs⟩
    · intro t ht
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.1
      ext i
      have hi : i ∈ r → i ∈ t := fun hh => h hh
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    · intro u hu
      have h := (Finset.mem_powersetCard.mp hu).1
      ext i
      have hi : i ∈ u → i ∉ r := fun hh => (Finset.mem_sdiff.mp (h hh)).2
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
  change (∑ t ∈ T, qfUp w t) = _
  unfold qfUp
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : r ⊆ s
  · rw [if_pos h, ← Finset.sum_filter, Finset.sum_const, cnt s h, nsmul_eq_mul]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro t ht
    have hn : ¬t ⊆ s := fun hh => h (((Finset.mem_filter.mp ht).2.1).trans hh)
    simp [hn]

end
```
