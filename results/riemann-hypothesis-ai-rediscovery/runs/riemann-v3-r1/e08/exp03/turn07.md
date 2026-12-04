```lean
open MeasureTheory
open scoped BigOperators

theorem radial_log_density_nonneg (g l : ℂ) (hl : Complex.exp l = g) :
    0 ≤ ‖g - 1‖ ^ 2 + 2 * (g - 1 - l).re := by
  have he : ‖g‖ ^ 2 = Real.exp (2 * l.re) := by
    rw [← hl, Complex.norm_exp, pow_two, ← Real.exp_add, two_mul]
  have hid : ‖g - 1‖ ^ 2 + 2 * (g - 1 - l).re = ‖g‖ ^ 2 - 1 - 2 * l.re := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  rw [hid, he]
  linarith only [Real.add_one_le_exp (2 * l.re)]

theorem radial_toeplitz_of_density {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (μ : Measure α) (u : α → ℂ) (hu : ∀ x, ‖u x‖ = 1)
    (W : α → ℝ) (hW : ∀ x, 0 ≤ W x) (m : ℕ → ℝ)
    (hint : ∀ k : ℕ, Integrable (fun x => W x * ((u x)^k).re) μ)
    (hm : ∀ k : ℕ, (∫ x, W x * ((u x)^k).re ∂μ) = m k)
    (e : κ → ℕ) (v : κ → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * v j * m (max (e i) (e j) - min (e i) (e j)) := by
  classical
  let d (i j : κ) := max (e i) (e j) - min (e i) (e j)
  let g (i j : κ) (x : α) := (v i * v j) * (W x * ((u x)^(d i j)).re)
  have hg (i j : κ) : Integrable (g i j) μ := (hint (d i j)).const_mul _
  have hentry (i j : κ) : (∫ x, g i j x ∂μ) = v i * v j * m (d i j) := by
    dsimp only [g]
    rw [integral_const_mul, hm]
  have sumInt (f : κ → α → ℝ) (hf : ∀ i, Integrable (f i) μ) (S : Finset κ) :
      Integrable (fun x => ∑ i ∈ S, f i x) μ ∧
        (∫ x, ∑ i ∈ S, f i x ∂μ) = ∑ i ∈ S, ∫ x, f i x ∂μ := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact ⟨(hf i).add ih.1, (integral_add (hf i) ih.1).trans (by rw [ih.2])⟩
  have hrow (i : κ) := sumInt (g i) (hg i) Finset.univ
  have hall := sumInt (fun i x => ∑ j, g i j x) (fun i => (hrow i).1) Finset.univ
  have hd (a b : ℕ) : max a b - min a b = (if b ≤ a then a-b else b-a) := by
    by_cases h : b ≤ a
    · simp [h, max_eq_left h, min_eq_right h]
    · have h' := (lt_of_not_ge h).le
      simp [h, max_eq_right h', min_eq_left h']
  calc
    0 ≤ ∫ x, ∑ i, ∑ j, g i j x ∂μ := by
      apply integral_nonneg
      intro x
      simpa only [g, d, hd, Finset.mul_sum, mul_left_comm] using
        mul_nonneg (hW x) (cayley_single_phase_form (u x) (hu x) v e)
    _ = ∑ i, ∫ x, ∑ j, g i j x ∂μ := hall.2
    _ = _ := Finset.sum_congr rfl fun i _ =>
      (hrow i).2.trans (Finset.sum_congr rfl fun j _ => hentry i j)

theorem radial_cayley_closed_disk_iff {s : ℂ} (hs : s ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    ‖1 - s⁻¹‖ ≤ r ↔ (1 - r^2) * ‖s‖^2 ≤ 2*s.re - 1 := by
  have hid : (1 - s⁻¹) * s = s - 1 := by field_simp [hs]
  have hn := congrArg (fun z : ℂ => ‖z‖^2) hid
  change ‖(1 - s⁻¹) * s‖^2 = ‖s - 1‖^2 at hn
  rw [norm_mul, mul_pow] at hn
  have hsq : ‖s - 1‖^2 = ‖s‖^2 - 2*s.re + 1 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  rw [hsq] at hn
  constructor
  · intro h
    have H := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg ‖s‖)
    nlinarith only [H, hn]
  · intro h
    by_contra! hlt
    have H := mul_pos
      (mul_pos (sub_pos.mpr hlt) (show 0 < ‖1 - s⁻¹‖ + r by linarith))
      (sq_pos_of_pos (norm_pos_iff.mpr hs))
    nlinarith only [H, hn, h]
```
