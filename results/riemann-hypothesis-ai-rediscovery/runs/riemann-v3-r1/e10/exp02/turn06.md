```lean
open Filter
open scoped BigOperators Topology

namespace ShiftGramContinuation

noncomputable def factor (p : ℝ) (z : ℂ) : ℂ := (z - (p : ℂ)) / (z + (p : ℂ))

noncomputable def basis (p : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt (2 * p n) : ℂ) / (z + (p n : ℂ))) *
    ∏ k ∈ Finset.range n, factor (p k) z

theorem den_pos {p : ℝ} {z : ℂ} (hp : 0 < p) (hz : 0 < z.re) :
    0 < ‖z + (p : ℂ)‖ :=
  lt_of_lt_of_le (by simpa only [Complex.add_re, Complex.ofReal_re] using add_pos hz hp)
    (Complex.re_le_norm _)

theorem gap {p : ℝ} {z : ℂ} (hp : 0 < p) (hz : 0 < z.re) :
    1 - ‖factor p z‖ ^ 2 = 4 * z.re * p / ‖z + (p : ℂ)‖ ^ 2 := by
  rw [factor, norm_div, div_pow]
  field_simp [(den_pos hp hz).ne'] <;>
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

theorem bessel (p : ℕ → ℝ) (hp : ∀ n, 0 < p n) {z : ℂ} (hz : 0 < z.re) (N : ℕ) :
    (2 * z.re) * (∑ n ∈ Finset.range N, ‖basis p n z‖ ^ 2) +
      ‖∏ k ∈ Finset.range N, factor (p k) z‖ ^ 2 = 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hb : ‖basis p n z‖ ^ 2 =
        (2 * p n / ‖z + (p n : ℂ)‖ ^ 2) *
          ‖∏ k ∈ Finset.range n, factor (p k) z‖ ^ 2 := by
      rw [basis, norm_mul, mul_pow, norm_div, div_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hp n).le)]
    rw [Finset.sum_range_succ, Finset.prod_range_succ, norm_mul, mul_pow, hb]
    linear_combination ih -
      (‖∏ k ∈ Finset.range n, factor (p k) z‖ ^ 2) * gap (hp n) hz

theorem factor_le {p u : ℝ} {z : ℂ} (hp : 0 < p) (hu : 0 < u) (huz : u ≤ z.re)
    (hgeo : u * ‖z‖ ^ 2 ≤ (z.re - u) * p ^ 2) :
    ‖factor p z‖ ≤ ‖factor p (u : ℂ)‖ := by
  have hz := hu.trans_le huz
  have hreal : ‖(u : ℂ) + (p : ℂ)‖ = u + p := by
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (add_pos hu hp)]
  have hid : ‖z + (p : ℂ)‖ ^ 2 = ‖z‖ ^ 2 + 2 * z.re * p + p ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hscale : u * ‖z + (p : ℂ)‖ ^ 2 ≤ z.re * (u + p) ^ 2 := by
    rw [hid]
    nlinarith only [hgeo, mul_nonneg hz.le (sq_nonneg u)]
  have hdiv : 4 * u * p / (u + p) ^ 2 ≤ 4 * z.re * p / ‖z + (p : ℂ)‖ ^ 2 := by
    apply (div_le_div_iff₀ (pow_pos (add_pos hu hp) 2)
      (pow_pos (den_pos hp hz) 2)).2
    linarith only [mul_le_mul_of_nonneg_left hscale (show 0 ≤ 4 * p by positivity)]
  have hgu := gap (z := (u : ℂ)) hp hu
  rw [Complex.ofReal_re, hreal] at hgu
  have hs : ‖factor p z‖ ^ 2 ≤ ‖factor p (u : ℂ)‖ ^ 2 := by
    linarith only [gap hp hz, hgu, hdiv]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hs

theorem local_majorant (p : ℕ → ℝ) {m : ℝ} (hm : 0 < m) (hp : ∀ n, m ≤ p n)
    {z : ℂ} (hz : 0 < z.re) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ (∀ w ∈ U, 0 < w.re) ∧
      ∃ u : ℝ, 0 < u ∧ ∀ n, ∀ w ∈ U, ‖basis p n w‖ ≤ ‖basis p n (u : ℂ)‖ := by
  let δ := z.re / 2
  let R := ‖z‖ + 1
  let u := min (δ / 2) (δ / 2 * m ^ 2 / R ^ 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hu : 0 < u := lt_min (by positivity) (by positivity)
  have hu₁ : u ≤ δ / 2 := min_le_left _ _
  have hu₂ : u * R ^ 2 ≤ δ / 2 * m ^ 2 :=
    (le_div_iff₀ (pow_pos hR 2)).mp (min_le_right _ _)
  let U := {w : ℂ | δ < w.re} ∩ Metric.ball 0 R
  refine ⟨U, (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball,
    ⟨show δ < z.re by dsimp [δ]; linarith, by simp [Metric.mem_ball, R]⟩,
    fun w hw => hδ.trans hw.1, u, hu, ?_⟩
  intro n w hw
  have hw₁ : δ < w.re := hw.1
  have hw₂ : ‖w‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hw.2
  have hpu (k : ℕ) : 0 < p k := hm.trans_le (hp k)
  have huz : u ≤ w.re := by linarith
  have hfac (k : ℕ) : ‖factor (p k) w‖ ≤ ‖factor (p k) (u : ℂ)‖ := by
    apply factor_le (hpu k) hu huz
    calc
      _ ≤ u * R ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hw₂.le 2) hu.le
      _ ≤ δ / 2 * m ^ 2 := hu₂
      _ ≤ _ := mul_le_mul (by linarith : δ / 2 ≤ w.re - u)
        (pow_le_pow_left₀ hm.le (hp k) 2) (sq_nonneg _) (by linarith)
  have hreal : ‖(u : ℂ) + (p n : ℂ)‖ = u + p n := by
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (add_pos hu (hpu n))]
  have hden : u + p n ≤ ‖w + (p n : ℂ)‖ := calc
    u + p n ≤ w.re + p n := add_le_add huz le_rfl
    _ ≤ _ := by simpa only [Complex.add_re, Complex.ofReal_re] using
      Complex.re_le_norm (w + (p n : ℂ))
  have hprod (j : ℕ) :
      (∏ k ∈ Finset.range j, ‖factor (p k) w‖) ≤
        ∏ k ∈ Finset.range j, ‖factor (p k) (u : ℂ)‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (hfac j) (norm_nonneg _)
        (Finset.prod_nonneg (fun k _ => norm_nonneg _))
  simp only [basis, norm_mul, norm_div, norm_prod, hreal]
  exact mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg _) (add_pos hu (hpu n)) hden)
    (hprod n) (Finset.prod_nonneg (fun k _ => norm_nonneg _))
    (div_nonneg (norm_nonneg _) (add_pos hu (hpu n)).le)

theorem synthesis (p : ℕ → ℝ) {m : ℝ} (hm : 0 < m) (hp : ∀ n, m ≤ p n)
    (a : ℕ → ℂ) {B : ℝ}
    (hB : ∀ N, (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) ≤ B) :
    DifferentiableOn ℂ (fun z : ℂ => ∑' n, a n * basis p n z) {z : ℂ | 0 < z.re} ∧
    ∀ j : ℕ, (∑' n, a n * basis p n (p j : ℂ)) =
      ∑ n ∈ Finset.range (j + 1), a n * basis p n (p j : ℂ) := by
  have sum_sq (f : ℕ → ℝ) {C : ℝ} (hf : ∀ n, 0 ≤ f n)
      (h : ∀ N, ∑ n ∈ Finset.range N, f n ≤ C) : Summable f :=
    summable_of_sum_range_le hf h
  have ha := sum_sq (fun n => ‖a n‖ ^ 2) (fun n => sq_nonneg _) hB
  have hp₀ (k : ℕ) := hm.trans_le (hp k)
  constructor
  · intro z hz
    obtain ⟨U, hU, hzU, hpos, u, hu, hdom⟩ := local_majorant p hm hp hz
    have hsum : Summable (fun n => ‖basis p n (u : ℂ)‖ ^ 2) := by
      apply sum_sq _ (C := 1 / (2 * u)) (fun _ => sq_nonneg _)
      intro N
      apply (le_div_iff₀ (by positivity : 0 < 2 * u)).2
      have h := bessel p hp₀ (z := (u : ℂ)) hu N
      rw [Complex.ofReal_re] at h
      linarith only [h, sq_nonneg ‖∏ k ∈ Finset.range N, factor (p k) (u : ℂ)‖]
    have hdiff (n : ℕ) : DifferentiableOn ℂ (fun w => a n * basis p n w) U := by
      intro w hw
      have hn (k : ℕ) : w + (p k : ℂ) ≠ 0 := norm_pos_iff.mp (den_pos (hp₀ k) (hpos w hw))
      unfold basis factor
      fun_prop (disch := apply hn)
    have hlim : DifferentiableOn ℂ (fun w : ℂ => ∑' n, a n * basis p n w) U := by
      apply Complex.differentiableOn_tsum_of_summable_norm (ha.add hsum) hdiff hU
      intro n w hw
      change ‖a n * basis p n w‖ ≤ ‖a n‖ ^ 2 + ‖basis p n (u : ℂ)‖ ^ 2
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (hdom n w hw) (norm_nonneg _)).trans ?_
      nlinarith only [sq_nonneg (‖a n‖ - ‖basis p n (u : ℂ)‖),
        sq_nonneg ‖a n‖, sq_nonneg ‖basis p n (u : ℂ)‖]
    exact ((hlim z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt
  · intro j
    apply tsum_eq_sum
    intro n hn
    have hj : j ∈ Finset.range n := Finset.mem_range.mpr (by
      simp only [Finset.mem_range, not_lt] at hn
      omega)
    have hzero : (∏ k ∈ Finset.range n, factor (p k) (p j : ℂ)) = 0 :=
      Finset.prod_eq_zero hj (by simp [factor])
    simp [basis, hzero]

theorem synthesis_bound (p : ℕ → ℝ) (hp : ∀ n, 0 < p n)
    (a : ℕ → ℂ) {B : ℝ} (hB : ∀ N, (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) ≤ B)
    {z : ℂ} (hz : 0 < z.re) :
    (2 * z.re) * ‖∑' n, a n * basis p n z‖ ^ 2 ≤ B := by
  have hB₀ : 0 ≤ B := by simpa using hB 0
  by_cases hs : Summable (fun n => a n * basis p n z)
  · apply le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.mul (hs.hasSum.tendsto_sum_nat.norm.pow 2)) tendsto_const_nhds
    intro N
    have hnorm := norm_sum_le (Finset.range N) (fun n => a n * basis p n z)
    simp only [norm_mul] at hnorm
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun n => ‖a n‖) (fun n => ‖basis p n z‖)
    let S := ∑ n ∈ Finset.range N, ‖basis p n z‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hS₁ : 2 * z.re * S ≤ 1 := by
      dsimp only [S]
      linarith only [bessel p hp hz N, sq_nonneg ‖∏ k ∈ Finset.range N, factor (p k) z‖]
    calc
      _ ≤ (2 * z.re) * ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2) * S) :=
        mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hCS)
          (by positivity)
      _ = (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) * (2 * z.re * S) := by ring
      _ ≤ B * (2 * z.re * S) :=
        mul_le_mul_of_nonneg_right (hB N) (mul_nonneg (by positivity) hS)
      _ ≤ B := mul_le_of_le_one_right hB₀ hS₁
  · simpa [tsum_eq_zero_of_not_summable hs] using hB₀

theorem bounded_combination (p : ℕ → ℝ) {m : ℝ} (hm : 0 < m) (hp : ∀ n, m ≤ p n)
    (r : ℕ → EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)
    (y : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ)
    (htri : ∀ j v, (∑ n ∈ Finset.range (j + 1), r n v * basis p n (p j : ℂ)) = y j v)
    {B : ℝ} (hb : ∀ N : ℕ, ∃ v, ‖v‖ = 1 ∧ (∑ n ∈ Finset.range N, ‖r n v‖ ^ 2) ≤ B) :
    ∃ (v : EuclideanSpace ℂ (Fin 2)) (F : ℂ → ℂ), ‖v‖ = 1 ∧
      DifferentiableOn ℂ F {z : ℂ | 0 < z.re} ∧ (∀ j, F (p j : ℂ) = y j v) ∧
      ∀ z : ℂ, 0 < z.re → 2 * z.re * ‖F z‖ ^ 2 ≤ B := by
  choose x hx hBx using hb
  have hxS (n : ℕ) : x n ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    simpa [Metric.mem_sphere] using hx n
  obtain ⟨v, hv, φ, hφ, hlim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin 2)) 1).tendsto_subseq hxS
  have hB (N : ℕ) : (∑ n ∈ Finset.range N, ‖r n v‖ ^ 2) ≤ B := by
    have hclosed : IsClosed {w : EuclideanSpace ℂ (Fin 2) |
        (∑ n ∈ Finset.range N, ‖r n w‖ ^ 2) ≤ B} := by
      apply isClosed_le _ continuous_const
      fun_prop
    apply hclosed.mem_of_tendsto hlim
    filter_upwards [eventually_ge_atTop N] with k hk
    have hNk := hk.trans (hφ.id_le k)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNk)
      (fun n _ _ => sq_nonneg ‖r n (x (φ k))‖)).trans (hBx (φ k))
  obtain ⟨hd, hnode⟩ := synthesis p hm hp (fun n => r n v) hB
  exact ⟨v, _, by simpa [Metric.mem_sphere] using hv, hd,
    fun j => (hnode j).trans (htri j v),
    fun z hz => synthesis_bound p (fun n => hm.trans_le (hp n)) _ hB hz⟩

theorem no_zero_of_shift_identity (Z H : ℤ → ℂ) (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hrel : ∀ k, H k * Z k * Z (k + 1) = a * Z (k + 1) + b * Z k)
    (hpos : ∃ n : ℕ, Z (n : ℤ) ≠ 0) (hneg : ∃ n : ℕ, Z (-(n : ℤ)) ≠ 0) :
    Z 0 ≠ 0 := by
  intro hzero
  rcases hab with ha | hb
  · have hall (n : ℕ) : Z (n : ℤ) = 0 := by
      induction n with
      | zero => exact hzero
      | succ n ih =>
        have h := (hrel (n : ℤ)).symm
        rw [ih] at h
        have h' : a * Z ((n : ℤ) + 1) = 0 := by simpa only [mul_zero, zero_mul, add_zero] using h
        simpa only [Nat.cast_succ] using (mul_eq_zero.mp h').resolve_left ha
    obtain ⟨n, hn⟩ := hpos
    exact hn (hall n)
  · have hall (n : ℕ) : Z (-(n : ℤ)) = 0 := by
      induction n with
      | zero => simpa using hzero
      | succ n ih =>
        have h := (hrel (-(n.succ : ℤ))).symm
        rw [show -(n.succ : ℤ) + 1 = -(n : ℤ) by omega, ih] at h
        have h' : b * Z (-(n.succ : ℤ)) = 0 := by simpa only [mul_zero, zero_add] using h
        exact (mul_eq_zero.mp h').resolve_left hb
    obtain ⟨n, hn⟩ := hneg
    exact hn (hall n)

end ShiftGramContinuation
```
