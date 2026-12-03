```lean
open Set MeasureTheory
open scoped ENNReal

namespace FiniteRestart

private abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def jetSize (f : E → ℝ → E) (m : ℕ) (x : E) (t : ℝ) : ℝ :=
  ‖iteratedFDerivWithin ℝ m (↿f) (univ ×ˢ Ici 0) (x,t)‖

theorem force_jet_slice_budget {f : E → ℝ → E} (hf : AdmissibleForce f) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ≥ 0,
      (∫⁻ x : E, ENNReal.ofReal ((jetSize f m x t)^2)) ≤
        ENNReal.ofReal (A / (1+t)^6) := by
  obtain ⟨C, hC⟩ := hf.decay m 6
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  have hb (x : E) (t : ℝ) (ht : 0 ≤ t) :
      jetSize f m x t ≤ K / (1+t)^3 / (1+‖x‖)^3 := by
    have h := hC x t ht
    rw [Real.rpow_ofNat] at h
    have h₁ : 1 + t ≤ 1 + ‖x‖ + t := by linarith [norm_nonneg x]
    have h₂ : 1 + ‖x‖ ≤ 1 + ‖x‖ + t := by linarith
    have hden : (1+t)^3 * (1+‖x‖)^3 ≤ (1+‖x‖+t)^6 := calc
      _ ≤ (1+‖x‖+t)^3 * (1+‖x‖+t)^3 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3)
          (pow_le_pow_left₀ (by positivity) h₂ 3) (by positivity) (by positivity)
      _ = _ := by ring
    calc
      _ ≤ C / (1+‖x‖+t)^6 := h
      _ ≤ K / (1+‖x‖+t)^6 :=
        div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ K / ((1+t)^3 * (1+‖x‖)^3) :=
        div_le_div_of_nonneg_left hK (by positivity) hden
      _ = _ := by rw [div_div]
  let W : E → ℝ := fun x => (1+‖x‖) ^ (-(6 : ℝ))
  have hi : Integrable W := by
    change Integrable (fun x : E => (1+‖x‖) ^ (-(6 : ℝ))) volume
    exact integrable_one_add_norm (by norm_num [E])
  have hn (x : E) : 0 ≤ W x := Real.rpow_nonneg (by positivity) _
  refine ⟨K^2 * (∫ x : E, W x), mul_nonneg (sq_nonneg _) (integral_nonneg hn), ?_⟩
  intro t ht
  let c := K^2 / (1+t)^6
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (by positivity)
  have hsq (x : E) : (jetSize f m x t)^2 ≤ c * W x := calc
    _ ≤ (K / (1+t)^3 / (1+‖x‖)^3)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hb x t ht) 2
    _ = _ := by
      dsimp only [c, W]
      rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
      field_simp [show 1+t ≠ 0 by linarith, show 1+‖x‖ ≠ 0 by positivity] <;> ring
  calc
    _ ≤ ∫⁻ x : E, ENNReal.ofReal (c * W x) :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hsq x)
    _ = ENNReal.ofReal (∫ x : E, c * W x) :=
      (ofReal_integral_eq_lintegral_ofReal (hi.const_mul c)
        (Filter.Eventually.of_forall fun x => mul_nonneg hc (hn x))).symm
    _ = _ := by
      rw [integral_const_mul]
      apply congrArg ENNReal.ofReal
      dsimp only [c]
      ring

theorem optimize_fourier_split {Q m d : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hs : ∀ R : ℝ, 0 < R →
      Q ≤ (m * Real.sqrt R + d / Real.sqrt R) / (Real.sqrt 2 * Real.pi)) :
    Q ≤ (Real.sqrt 2 / Real.pi) * Real.sqrt (m*d) := by
  let R := d/m
  let z := Real.sqrt R
  have hR : 0 < R := div_pos hd hm
  have hz : 0 < z := Real.sqrt_pos.2 hR
  have hz' : z^2 = d/m := Real.sq_sqrt hR.le
  have hmz : m*z^2 = d := by
    simpa only [mul_comm] using (eq_div_iff hm.ne').1 hz'
  have hroot : Real.sqrt (m*d) = m*z := by
    have he : m*d = (m*z)^2 := by rw [← hmz]; ring
    rw [he, Real.sqrt_sq (mul_nonneg hm.le hz.le)]
  have hbal : d/z = m*z := (div_eq_iff hz.ne').2 (by nlinarith only [hmz])
  calc
    Q ≤ (m*z + d/z) / (Real.sqrt 2 * Real.pi) := hs R hR
    _ = (Real.sqrt 2)^2 * (m*z) / (Real.sqrt 2 * Real.pi) := by
      rw [hbal, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    _ = _ := by
      rw [hroot]
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'] <;> ring

theorem exists_deadline_certificate (C M D B : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ∃ H > (0 : ℝ), C^4 * M^2 * D < (ν/4)^4 * H ∧ 2*B < ν*(1+H)^2 := by
  let L := C^4 * M^2 * D / (ν/4)^4
  let F := (2*B)/ν
  let H := 1 + max 0 (max L F)
  have hH : 0 < H := by dsimp only [H]; linarith [le_max_left (0:ℝ) (max L F)]
  have hL : L < H := by
    dsimp only [H]
    linarith [(le_max_left L F).trans (le_max_right 0 (max L F))]
  have hF : F < H := by
    dsimp only [H]
    linarith [(le_max_right L F).trans (le_max_right 0 (max L F))]
  have hH₂ : H ≤ (1+H)^2 := by nlinarith only [sq_nonneg H, hH]
  refine ⟨H, hH, ?_, ?_⟩
  · have hh : C^4 * M^2 * D < H * (ν/4)^4 := (div_lt_iff₀ (by positivity)).1 hL
    simpa only [mul_comm] using hh
  · have hh : 2*B < (1+H)^2 * ν := (div_lt_iff₀ hν).1 (hF.trans_le hH₂)
    simpa only [mul_comm] using hh

end FiniteRestart
```
