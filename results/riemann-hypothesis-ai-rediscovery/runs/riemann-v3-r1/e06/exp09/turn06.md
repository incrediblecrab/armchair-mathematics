```lean
open scoped ENNReal ComplexConjugate
open InnerProductSpace

abbrev AnchorHardy : Type := lp (fun _ : ℕ => ℂ) 2

theorem hardyAnchor_mem (z : ℂ) (hz : ‖z‖ < 1) :
    Memℓp (fun n : ℕ => (conj z) ^ n) 2 := by
  apply memℓp_gen
  have hsq : ‖z‖ ^ 2 < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr hz) (show 0 < 1 + ‖z‖ by positivity)]
  have he (n : ℕ) :
      ‖(conj z) ^ n‖ ^ (2 : ℝ≥0∞).toReal = (‖z‖ ^ 2) ^ n := by
    norm_num [norm_pow, ← pow_mul, Nat.mul_comm]
  simpa only [he] using summable_geometric_of_lt_one (sq_nonneg ‖z‖) hsq

noncomputable def hardyAnchorK (z : ℂ) (hz : ‖z‖ < 1) : AnchorHardy :=
  ⟨fun n => (conj z) ^ n, hardyAnchor_mem z hz⟩

theorem hardyAnchor_eval (z : ℂ) (hz : ‖z‖ < 1) (f : AnchorHardy) :
    inner ℂ (hardyAnchorK z hz) f = ∑' n : ℕ, f n * z ^ n := by
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  first
  | change f n * conj ((conj z) ^ n) = _
    rw [map_pow, Complex.conj_conj]
  | change conj ((conj z) ^ n) * f n = _
    rw [map_pow, Complex.conj_conj, mul_comm]

theorem hardyAnchor_gram (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    inner ℂ (hardyAnchorK z hz) (hardyAnchorK w hw) = (1 - z * conj w)⁻¹ := by
  have hm : ‖z * conj w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith only [hz, mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hw.le)]
  rw [hardyAnchor_eval]
  change (∑' n : ℕ, (conj w) ^ n * z ^ n) = _
  simpa only [mul_pow, mul_comm z (conj w), mul_comm z _] using
    (show (∑' n : ℕ, (z * conj w) ^ n) = (1 - z * conj w)⁻¹ from
      (hasSum_geometric_of_norm_lt_one hm).tsum_eq) |>.trans' (by
        apply tsum_congr
        intro n
        rw [mul_pow, mul_comm])

theorem hardyAnchor_half_lt : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num [norm_div]

noncomputable def hardyAnchorInterp (a b : ℂ) : AnchorHardy :=
  a • hardyAnchorK 0 (by simp) +
    (3 * (b - a)) • (hardyAnchorK (1 / 2) hardyAnchor_half_lt - hardyAnchorK 0 (by simp))

theorem hardyAnchor_interp_eval (a b w : ℂ) (hw : ‖w‖ < 1) :
    inner ℂ (hardyAnchorK w hw) (hardyAnchorInterp a b) =
      a + (3 / 2) * (b - a) * w / (1 - w / 2) := by
  have hn : 1 - w / 2 ≠ 0 := by
    intro he
    have hw2 : w = 2 := by linear_combination -2 * he
    rw [hw2] at hw
    norm_num at hw
  calc
    _ = a + (3 * (b - a)) * ((1 - w / 2)⁻¹ - 1) := by
      simp [hardyAnchorInterp, inner_add_right, inner_smul_right, inner_sub_right,
        hardyAnchor_gram, div_eq_mul_inv]
    _ = _ := by field_simp [hn] <;> ring

theorem hardyAnchor_interp_matches (a b : ℂ) :
    inner ℂ (hardyAnchorK 0 (by simp)) (hardyAnchorInterp a b) = a ∧
    inner ℂ (hardyAnchorK (1 / 2) hardyAnchor_half_lt) (hardyAnchorInterp a b) = b := by
  constructor <;> rw [hardyAnchor_interp_eval] <;> norm_num <;> ring

theorem hardyAnchor_interp_energy (f : AnchorHardy) (a b : ℂ)
    (h0 : inner ℂ (hardyAnchorK 0 (by simp)) f = a)
    (hh : inner ℂ (hardyAnchorK (1 / 2) hardyAnchor_half_lt) f = b) :
    ‖hardyAnchorInterp a b‖ ^ 2 = ‖a‖ ^ 2 + 3 * ‖b - a‖ ^ 2 ∧
    ‖f - hardyAnchorInterp a b‖ ^ 2 = ‖f‖ ^ 2 - (‖a‖ ^ 2 + 3 * ‖b - a‖ ^ 2) := by
  let g := hardyAnchorInterp a b
  have ip (v : AnchorHardy) (v0 : inner ℂ (hardyAnchorK 0 (by simp)) v = a)
      (vh : inner ℂ (hardyAnchorK (1 / 2) hardyAnchor_half_lt) v = b) :
      inner ℂ g v = ((‖a‖ ^ 2 + 3 * ‖b - a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [g, hardyAnchorInterp, inner_add_left, inner_smul_left, inner_sub_left, v0, vh]
    calc
      _ = a * conj a + 3 * ((b - a) * conj (b - a)) := by
        rw [map_mul]
        norm_num <;> ring
      _ = _ := by simp [Complex.mul_conj, Complex.sq_norm]
  obtain ⟨hg0, hgh⟩ := hardyAnchor_interp_matches a b
  have hn : ‖g‖ ^ 2 = ‖a‖ ^ 2 + 3 * ‖b - a‖ ^ 2 := calc
    _ = (inner ℂ g g).re := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
    _ = _ := by rw [ip g hg0 hgh, Complex.ofReal_re]
  refine ⟨hn, ?_⟩
  change ‖f - g‖ ^ 2 = _
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ)]
  change ‖g‖ ^ 2 - 2 * (inner ℂ g f).re + ‖f‖ ^ 2 = _
  rw [hn, ip f h0 hh, Complex.ofReal_re]
  ring
```
