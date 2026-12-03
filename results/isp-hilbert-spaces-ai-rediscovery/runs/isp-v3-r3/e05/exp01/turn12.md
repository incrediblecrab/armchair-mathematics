```lean
open Filter Topology

theorem spectrum_norm_one_of_dyadic_power_bounds
    {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] [NormOneClass R]
    (t : Rˣ) (W : ℕ → ℝ)
    (hs : Summable fun k : ℕ => Real.log (W k) / (2 : ℝ) ^ k)
    (hpos : ∀ k : ℕ, ‖(t : R) ^ (2 ^ k)‖ ≤ W k)
    (hneg : ∀ k : ℕ, ‖((t⁻¹ : Rˣ) : R) ^ (2 ^ k)‖ ≤ W k)
    (z : ℂ) (hz : z ∈ spectrum ℂ (t : R)) : ‖z‖ = 1 := by
  have bound (u : Rˣ) (w : ℂ) (hw : w ∈ spectrum ℂ (u : R))
      (hb : ∀ k : ℕ, ‖(u : R) ^ (2 ^ k)‖ ≤ W k) : ‖w‖ ≤ 1 := by
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact (spectrum.zero_mem_iff ℂ).mp hw u.isUnit
    have hlog : Real.log ‖w‖ ≤ 0 := by
      apply le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := Real.log ‖w‖))
        hs.tendsto_atTop_zero
      intro k
      have hp : w ^ (2 ^ k : ℕ) ∈ spectrum ℂ ((u : R) ^ (2 ^ k : ℕ)) := by
        rw [spectrum.map_pow]
        exact ⟨w, hw, rfl⟩
      have h := (spectrum.norm_le_norm_of_mem hp).trans (hb k)
      rw [norm_pow] at h
      have hl := Real.log_le_log (pow_pos (norm_pos_iff.mpr hw0) _) h
      rw [Real.log_pow] at hl
      apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).mpr
      simpa [mul_comm] using hl
    by_contra! h
    exact (Real.log_pos h).not_ge hlog
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact (spectrum.zero_mem_iff ℂ).mp hz t.isUnit
  have hzi : z⁻¹ ∈ spectrum ℂ ((t⁻¹ : Rˣ) : R) := by
    rw [← spectrum.map_inv]
    change (z⁻¹)⁻¹ ∈ spectrum ℂ (t : R)
    rwa [inv_inv]
  have hi := bound t⁻¹ z⁻¹ hzi hneg
  rw [norm_inv] at hi
  refine le_antisymm (bound t z hz hpos) ?_
  calc
    1 = ‖z‖⁻¹ * ‖z‖ := (inv_mul_cancel₀ (norm_pos_iff.mpr hz0).ne').symm
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hi (norm_nonneg _)
    _ = ‖z‖ := one_mul _

noncomputable def dyadicCopies (W : ℕ → ℝ) (k : ℕ) : ℕ :=
  ⌈Real.log (W k) / Real.log 2⌉₊ + 3 * k

theorem dyadic_copies_width_and_attenuation
    (W : ℕ → ℝ) (hW : ∀ k, 1 ≤ W k)
    (hs : Summable fun k : ℕ => Real.log (W k) / (2 : ℝ) ^ k) :
    (Summable fun k : ℕ => (dyadicCopies W k : ℝ) / (2 : ℝ) ^ k) ∧
    ∀ k, W k * (1 / 2 : ℝ) ^ dyadicCopies W k ≤ (1 / 2 : ℝ) ^ (3 * k) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq (k : ℕ) : 0 ≤ Real.log (W k) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (hW k)) h2.le
  constructor
  · have hg := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)
    have hkg : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
        (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    have hsum := ((hs.mul_left (Real.log 2)⁻¹).add hg).add (hkg.mul_left 3)
    apply Summable.of_nonneg_of_le (fun k => by positivity) _ hsum
    intro k
    have hh := (Nat.ceil_lt_add_one (hq k)).le
    have hb : (dyadicCopies W k : ℝ) ≤
        Real.log (W k) / Real.log 2 + 1 + 3 * (k : ℝ) := by
      unfold dyadicCopies
      push_cast
      linarith
    calc
      (dyadicCopies W k : ℝ) / (2 : ℝ) ^ k ≤
          (Real.log (W k) / Real.log 2 + 1 + 3 * (k : ℝ)) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right hb (by positivity)
      _ = _ := by simp only [one_div, inv_pow, div_eq_mul_inv]; ring
  · intro k
    let d := ⌈Real.log (W k) / Real.log 2⌉₊
    have hd : W k ≤ (2 : ℝ) ^ d := by
      apply (Real.log_le_log_iff (lt_of_lt_of_le zero_lt_one (hW k)) (by positivity)).mp
      rw [Real.log_pow]
      exact (div_le_iff₀ h2).mp (Nat.le_ceil _)
    have hcancel : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by
      rw [← mul_pow]; norm_num
    change W k * (1 / 2 : ℝ) ^ (d + 3 * k) ≤ _
    rw [pow_add, ← mul_assoc]
    have hle := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (1 / 2 : ℝ) ^ d)
    rw [hcancel] at hle
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle
      (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (3 * k))
```
