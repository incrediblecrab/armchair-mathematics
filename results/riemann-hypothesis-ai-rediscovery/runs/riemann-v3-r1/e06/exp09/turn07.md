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
  change f n * conj ((conj z) ^ n) = _
  rw [map_pow, Complex.conj_conj]

theorem hardyAnchor_gram (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    inner ℂ (hardyAnchorK z hz) (hardyAnchorK w hw) = (1 - z * conj w)⁻¹ := by
  have hm : ‖z * conj w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith only [hz, mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hw.le)]
  rw [hardyAnchor_eval]
  change (∑' n : ℕ, (conj w) ^ n * z ^ n) = _
  calc
    _ = ∑' n : ℕ, (z * conj w) ^ n := by
      apply tsum_congr
      intro n
      rw [mul_pow]
      exact mul_comm _ _
    _ = _ := (hasSum_geometric_of_norm_lt_one hm).tsum_eq

theorem hardyAnchor_half_lt : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num [norm_div]

private theorem anchor_conj_two : conj (2 : ℂ) = 2 := by
  rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]

private theorem anchor_den_ne (w : ℂ) (hw : ‖w‖ < 1) : 1 - w / 2 ≠ 0 := by
  intro he
  have hw2 : w = 2 := by linear_combination -2 * he
  rw [hw2] at hw
  norm_num at hw

private theorem anchor_inv_sub_one (w : ℂ) (hw : ‖w‖ < 1) :
    (1 - w / 2)⁻¹ - 1 = (w / 2) / (1 - w / 2) := by
  have hn := anchor_den_ne w hw
  apply (eq_div_iff hn).2
  rw [sub_mul, inv_mul_cancel₀ hn, one_mul]
  ring

noncomputable def hardyAnchorInterp (a b : ℂ) : AnchorHardy :=
  a • hardyAnchorK 0 (by simp) +
    (3 * (b - a)) • (hardyAnchorK (1 / 2) hardyAnchor_half_lt - hardyAnchorK 0 (by simp))

theorem hardyAnchor_interp_eval (a b w : ℂ) (hw : ‖w‖ < 1) :
    inner ℂ (hardyAnchorK w hw) (hardyAnchorInterp a b) =
      a + (3 / 2) * (b - a) * w / (1 - w / 2) := by
  have ch : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, anchor_conj_two]
  calc
    _ = a + (3 * (b - a)) * ((1 - w / 2)⁻¹ - 1) := by
      simp only [hardyAnchorInterp, inner_add_right, inner_smul_right, inner_sub_right,
        hardyAnchor_gram, map_zero, ch, mul_zero, sub_zero, inv_one, mul_one]
      <;> simp only [div_eq_mul_inv, one_mul]
    _ = _ := by rw [anchor_inv_sub_one w hw]; ring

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
  have h3 : conj (3 : ℂ) = 3 := by
    rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, map_add, map_add, map_one]
  have ip (v : AnchorHardy) (v0 : inner ℂ (hardyAnchorK 0 (by simp)) v = a)
      (vh : inner ℂ (hardyAnchorK (1 / 2) hardyAnchor_half_lt) v = b) :
      inner ℂ g v = ((‖a‖ ^ 2 + 3 * ‖b - a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [g, hardyAnchorInterp, inner_add_left, inner_smul_left, inner_sub_left, v0, vh]
    calc
      _ = a * conj a + 3 * ((b - a) * conj (b - a)) := by rw [map_mul, h3]; ring
      _ = _ := by simp only [Complex.mul_conj, Complex.sq_norm] <;> push_cast <;> ring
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

theorem hardyAnchor_kernel_deficit (w : ℂ) (hw : ‖w‖ < 1) :
    ‖hardyAnchorK w hw‖ ^ 2 -
      (‖inner ℂ (hardyAnchorK 0 (by simp)) (hardyAnchorK w hw)‖ ^ 2 +
        3 * ‖inner ℂ (hardyAnchorK (1 / 2) hardyAnchor_half_lt) (hardyAnchorK w hw) -
          inner ℂ (hardyAnchorK 0 (by simp)) (hardyAnchorK w hw)‖ ^ 2) =
      ‖w * (w - 1 / 2) / (1 - w / 2)‖ ^ 2 / (1 - ‖w‖ ^ 2) := by
  have hk : ‖hardyAnchorK w hw‖ ^ 2 = (1 - ‖w‖ ^ 2)⁻¹ := by
    have H := hardyAnchor_gram w w hw hw
    rw [inner_self_eq_norm_sq_to_K, Complex.mul_conj, ← Complex.sq_norm] at H
    exact_mod_cast H
  have hz : inner ℂ (hardyAnchorK 0 (by simp)) (hardyAnchorK w hw) = 1 := by
    rw [hardyAnchor_gram]; simp
  have hb : inner ℂ (hardyAnchorK (1 / 2) hardyAnchor_half_lt) (hardyAnchorK w hw) - 1 =
      conj (w / 2 / (1 - w / 2)) := by
    rw [← anchor_inv_sub_one w hw, hardyAnchor_gram]
    simp only [map_sub, map_inv₀, map_div₀, map_one, anchor_conj_two, div_eq_mul_inv, one_mul]
    <;> rw [mul_comm (2 : ℂ)⁻¹ (conj w)]
  have hs : ‖w - (1 / 2 : ℂ)‖ ^ 2 = ‖1 - w / 2‖ ^ 2 - 3 / 4 * (1 - ‖w‖ ^ 2) := by
    norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.div_re, Complex.div_im] <;> ring
  have hu : 0 < 1 - ‖w‖ ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hw) (show 0 < 1 + ‖w‖ by positivity)]
  have hd := pow_pos (norm_pos_iff.mpr (anchor_den_ne w hw)) 2
  have alg (u d : ℝ) (hd' : d ≠ 0) (hu' : 1 - u ≠ 0) :
      (1 - u)⁻¹ - (1 + 3 * (u / 2 ^ 2 / d)) =
        u * (d - 3 / 4 * (1 - u)) / d / (1 - u) := by
    field_simp [hd', hu'] <;> ring
  rw [hk, hz, hb, Complex.norm_conj]
  simpa only [norm_one, one_pow, norm_div, norm_mul, div_pow, mul_pow,
    show ‖(2 : ℂ)‖ = 2 by norm_num, hs] using
    alg (‖w‖ ^ 2) (‖1 - w / 2‖ ^ 2) hd.ne' hu.ne'

theorem hardyAnchor_interp_error (f : AnchorHardy) (a b w : ℂ) (hw : ‖w‖ < 1)
    (h0 : inner ℂ (hardyAnchorK 0 (by simp)) f = a)
    (hh : inner ℂ (hardyAnchorK (1 / 2) hardyAnchor_half_lt) f = b) :
    ‖inner ℂ (hardyAnchorK w hw) f - (a + (3 / 2) * (b - a) * w / (1 - w / 2))‖ ^ 2 ≤
      ‖w * (w - 1 / 2) / (1 - w / 2)‖ ^ 2 / (1 - ‖w‖ ^ 2) *
        (‖f‖ ^ 2 - (‖a‖ ^ 2 + 3 * ‖b - a‖ ^ 2)) := by
  let k := hardyAnchorK w hw
  let u := inner ℂ (hardyAnchorK 0 (by simp)) k
  let v := inner ℂ (hardyAnchorK (1 / 2) hardyAnchor_half_lt) k
  let q := hardyAnchorInterp u v
  let e := f - hardyAnchorInterp a b
  have e0 : inner ℂ (hardyAnchorK 0 (by simp)) e = 0 := by
    dsimp only [e]
    rw [inner_sub_right, h0, (hardyAnchor_interp_matches a b).1, sub_self]
  have eh : inner ℂ (hardyAnchorK (1 / 2) hardyAnchor_half_lt) e = 0 := by
    dsimp only [e]
    rw [inner_sub_right, hh, (hardyAnchor_interp_matches a b).2, sub_self]
  have hq : inner ℂ q e = 0 := by
    simp only [q, hardyAnchorInterp, inner_add_left, inner_smul_left, inner_sub_left,
      e0, eh, sub_self, mul_zero, add_zero]
  have hk : ‖k - q‖ ^ 2 = ‖w * (w - 1 / 2) / (1 - w / 2)‖ ^ 2 / (1 - ‖w‖ ^ 2) :=
    (hardyAnchor_interp_energy k u v rfl rfl).2.trans (hardyAnchor_kernel_deficit w hw)
  have he : ‖e‖ ^ 2 = ‖f‖ ^ 2 - (‖a‖ ^ 2 + 3 * ‖b - a‖ ^ 2) :=
    (hardyAnchor_interp_energy f a b h0 hh).2
  calc
    _ = ‖inner ℂ k e‖ ^ 2 := by
      dsimp only [k, e]
      rw [inner_sub_right, hardyAnchor_interp_eval]
    _ = ‖inner ℂ (k - q) e‖ ^ 2 := by rw [inner_sub_left, hq, sub_zero]
    _ ≤ (‖k - q‖ * ‖e‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    _ = _ := by rw [mul_pow, hk, he]
```
