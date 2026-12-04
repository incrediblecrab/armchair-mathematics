```lean
theorem revolution_ellipsoid_core
    (lo hi : ℝ → ℝ)
    (hlo : ConvexOn ℝ (Icc (0 : ℝ) 1) lo)
    (hhi : ConcaveOn ℝ (Icc (0 : ℝ) 1) hi)
    (hloM : MonotoneOn lo (Icc (0 : ℝ) 1))
    (hhiM : AntitoneOn hi (Icc (0 : ℝ) 1))
    (hend : lo 1 ≤ hi 1)
    {p : ℝ} (hp : 1 / 2 ≤ p) (hp' : p ≤ 1) :
    (∀ r s : ℝ, 0 ≤ r → r ^ 2 + p * s ^ 2 ≤ p →
      (lo p + hi p) / 2 + ((hi p - lo p) / 2) * s ∈ Icc (lo r) (hi r)) ∧
    2 * (1 - p) * (∫ r : ℝ in 0..1, hi r - lo r) ≤ hi p - lo p := by
  have hp₀ : 0 < p := by linarith
  have hpm : p ∈ Icc (0 : ℝ) 1 := ⟨hp₀.le, hp'⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have htop : lo 1 ≤ hi p := hend.trans (hhiM hpm h1 hp')
  have hbot : lo p ≤ hi 1 := (hloM hpm h1 hp').trans hend
  have hwidth : 0 ≤ hi p - lo p := sub_nonneg.mpr ((hloM hpm h1 hp').trans htop)
  constructor
  · intro r s hr hrs
    have hs : |s| ≤ 1 := by
      by_contra! h
      have hh : 1 < |s| ^ 2 := by nlinarith only [sq_nonneg (|s| - 1), h]
      rw [sq_abs] at hh
      nlinarith only [mul_lt_mul_of_pos_left hh hp₀, sq_nonneg r, hrs]
    let t := (1 - |s|) / 2
    let d := (1 - t) * p + t * 1
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have ht' : 0 ≤ 1 - t := by dsimp [t]; linarith [abs_nonneg s]
    have hsum : 1 - t + t = 1 := by ring
    have hd : d ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact add_nonneg (mul_nonneg ht' hp₀.le) (mul_nonneg ht zero_le_one)
      · dsimp only [d]
        nlinarith only [mul_nonneg ht' (sub_nonneg.mpr hp')]
    have hrd : r ≤ d := by
      have hsq : r ^ 2 ≤ d ^ 2 := calc
        r ^ 2 ≤ p * (1 - s ^ 2) := by linarith only [hrs]
        _ ≤ d ^ 2 := by
          dsimp only [d, t]
          rw [← sq_abs s]
          nlinarith only [sq_nonneg ((1 - p) - (1 + p) * |s|)]
      by_contra! h
      have hpos : 0 < r + d := by linarith only [h, hd.1]
      nlinarith only [hsq, mul_pos (sub_pos.mpr h) hpos]
    have hrm : r ∈ Icc (0 : ℝ) 1 := ⟨hr, hrd.trans hd.2⟩
    have JL := hlo.2 hpm h1 ht' ht hsum
    have JU := hhi.2 hpm h1 ht' ht hsum
    simp only [smul_eq_mul] at JL JU
    have hL : lo r ≤ (1 - t) * lo p + t * hi p :=
      (hloM hrm hd hrd).trans (JL.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left htop ht)))
    have hU : (1 - t) * hi p + t * lo p ≤ hi r :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbot ht)).trans
        (JU.trans (hhiM hrm hd hrd))
    dsimp only [t] at hL hU
    constructor
    · nlinarith only [hL, mul_le_mul_of_nonneg_left (neg_abs_le s) hwidth]
    · nlinarith only [hU, mul_le_mul_of_nonneg_left (le_abs_self s) hwidth]
  · let w := fun x : ℝ => hi x - lo x
    have hw : AntitoneOn w (Icc (0 : ℝ) 1) := fun _ hx _ hy hxy =>
      sub_le_sub (hhiM hx hy hxy) (hloM hx hy hxy)
    have hconc {x y a b : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
        (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
        a * w x + b * w y ≤ w (a * x + b * y) := by
      have L := hlo.2 hx hy ha hb hab
      have U := hhi.2 hx hy ha hb hab
      simp only [smul_eq_mul] at L U
      dsimp only [w]
      linarith only [L, U]
    have href {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 - x ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
    have hpair (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
        w x + w (1 - x) ≤ 2 * w (1 / 2) := by
      have H := hconc (a := 1 / 2) (b := 1 / 2) hx (href hx)
        (by norm_num) (by norm_num) (by norm_num)
      rw [show (1 / 2 : ℝ) * x + 1 / 2 * (1 - x) = 1 / 2 by ring] at H
      linarith only [H]
    have hIw : IntervalIntegrable w volume 0 1 := by
      apply AntitoneOn.intervalIntegrable
      simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hw
    have hIr : IntervalIntegrable (fun x : ℝ => w (1 - x)) volume 0 1 := by
      apply MonotoneOn.intervalIntegrable
      simp only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      intro x hx y hy hxy
      exact hw (href hy) (href hx) (by linarith)
    have hIc : IntervalIntegrable (fun _ : ℝ => 2 * w (1 / 2)) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have H := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hIw.add hIr) hIc hpair
    change (∫ x : ℝ in 0..1, w x + w (1 - x)) ≤
      ∫ _ : ℝ in 0..1, 2 * w (1 / 2) at H
    have he : (∫ x : ℝ in 0..1, w (1 - x)) = ∫ x : ℝ in 0..1, w x := by
      rw [intervalIntegral.integral_comp_sub_left] <;> norm_num
    rw [intervalIntegral.integral_add hIw hIr, he, intervalIntegral.integral_const,
      smul_eq_mul] at H
    have hm : (∫ x : ℝ in 0..1, w x) ≤ w (1 / 2) := by linarith only [H]
    have ha : 0 ≤ 2 * (1 - p) := by linarith
    have hb : 0 ≤ 2 * p - 1 := by linarith
    have J := hconc (a := 2 * (1 - p)) (b := 2 * p - 1)
      (x := 1 / 2) (by constructor <;> norm_num) h1 ha hb (by ring)
    rw [show 2 * (1 - p) * (1 / 2) + (2 * p - 1) * 1 = p by ring] at J
    have hlast : 0 ≤ w 1 := sub_nonneg.mpr hend
    change 2 * (1 - p) * (∫ x : ℝ in 0..1, w x) ≤ w p
    linarith only [mul_le_mul_of_nonneg_left hm ha, J, mul_nonneg hb hlast]
```
