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
    exact ih (Finset.card_le_univ t) (lt_of_le_of_ne (Finset.mem_filter.mp hu).2 hn.symm)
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
    ∃ w : Finset ι → ℤ, (∀ s, 16 * fourierCoeff f s = w s) ∧
      ∀ s, s.Nonempty → s.card ≤ 5 → (2 : ℤ)^(5-s.card) ∣ qfUp w s := by
  have hscale (s : Finset ι) : qfUp (fun t => 16 * fourierCoeff f t) s =
      16 * qfUp (fourierCoeff f) s := by simp [qfUp, Finset.mul_sum]
  have hstrong (s : Finset ι) (hne : s.Nonempty) (h : s.card ≤ 5) :
      ∃ z : ℤ, qfUp (fun t => 16 * fourierCoeff f t) s = (2 : ℝ)^(5 - s.card) * z := by
    obtain ⟨z, hz⟩ := hlat s hne
    have hpow : (2 : ℝ)^(5 - s.card) * 2^s.card = 32 := by
      rw [← pow_add, Nat.sub_add_cancel h]
      norm_num
    refine ⟨z, ?_⟩
    rw [hscale]
    linear_combination ((2 : ℝ)^(5 - s.card) * hz - qfUp (fourierCoeff f) s * hpow) / 2
  have hu (s : Finset ι) : ∃ z : ℤ, qfUp (fun t => 16 * fourierCoeff f t) s = z := by
    by_cases he : s = ∅
    · simpa only [he, hscale] using hzero
    by_cases h : s.card ≤ 5
    · obtain ⟨z,hz⟩ := hstrong s (Finset.nonempty_iff_ne_empty.mpr he) h
      exact ⟨(2 : ℤ)^(5-s.card) * z, by exact_mod_cast hz⟩
    · refine ⟨0, ?_⟩
      have hz : qfUp (fourierCoeff f) s = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        exact feedback_coeff_zero f t (lt_of_lt_of_le (by omega)
          (Finset.card_le_card (Finset.mem_filter.mp ht).2))
      simp [hscale, hz]
  choose w hw using qf_integer_of_up (fun t => 16 * fourierCoeff f t) hu
  refine ⟨w, hw, ?_⟩
  intro s hs hc
  obtain ⟨z,hz⟩ := hstrong s hs hc
  refine ⟨z, ?_⟩
  unfold qfUp at hz ⊢
  simp_rw [hw] at hz
  exact_mod_cast hz

def qfLayer {ι : Type*} [Fintype ι] (w : Finset ι → ℤ) (r : Finset ι) (m : ℕ) : ℤ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset ι => r ⊆ s ∧ s.card = m), w s

theorem qf_moment_split {ι : Type*} [Fintype ι] (w : Finset ι → ℤ) (r : Finset ι)
    (h : ∀ s, w s ≠ 0 → s.card = 1 ∨ s.card = 3 ∨ s.card = 5) (g : ℕ → ℤ) :
    (∑ s ∈ Finset.univ.filter (fun s : Finset ι => r ⊆ s), g s.card * w s) =
      g 1 * qfLayer w r 1 + g 3 * qfLayer w r 3 + g 5 * qfLayer w r 5 := by
  unfold qfLayer
  simp only [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hw : w s = 0
  · simp [hw]
  rcases h s hw with he | he | he <;> by_cases hr : r ⊆ s <;> simp [he, hr]

theorem qf_congruences_of_moments (A B C a b c : ℤ)
    (h0 : 16 ∣ A+B+C)
    (h3 : 4 ∣ B+10*C) (h4 : 2 ∣ 5*C)
    (h1 : 16 ∣ a+b+c) (h2 : 8 ∣ 2*b+4*c) :
    2 ∣ A ∧ 4 ∣ 2*a+b := by omega

end
```
