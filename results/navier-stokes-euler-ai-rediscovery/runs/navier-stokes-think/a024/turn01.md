```lean
open Set MeasureTheory

/-- A finite-horizon small-data criterion. The force majorant `hforce` is supplied
by `force_slice_L2_bound`. The two differential inequalities are hypotheses. -/
theorem finite_horizon_enstrophy_barrier
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {A T ν κ b δ : ℝ} {E X : ℝ → ℝ}
    (hA : 0 ≤ A) (hν : 0 < ν) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hforce : ∀ t ≥ 0, (eLpNorm (fun x => f x t) 2).toReal ≤ A / (1+t)^3)
    (hcE : ContinuousOn E (Icc 0 T)) (hcX : ContinuousOn X (Icc 0 T))
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ E t ∧ 0 ≤ X t)
    (hode : ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ E t ∧ DifferentiableAt ℝ X t ∧
      deriv E t + 2 * ν * X t ≤
        2 * (eLpNorm (fun x => f x t) 2).toReal * Real.sqrt (E t) ∧
      deriv X t ≤ κ * (X t)^3 + b * ((eLpNorm (fun x => f x t) 2).toReal)^2) :
    let j := 1 / (X 0 + δ + b * A^2 / 5) -
      κ / (2*ν) * (Real.sqrt (E 0 + δ) + A / 2)^2
    0 < j → ∀ t ∈ Icc 0 T, X t ≤ 1 / j := by
  dsimp only
  let F : ℝ → ℝ := fun t => A / (1+t)^3
  let B : ℝ → ℝ := fun t => (A / 2) / (1+t)^2
  let G : ℝ → ℝ := fun t => (b * A^2 / 5) / (1+t)^5
  let S : ℝ → ℝ := fun t => Real.sqrt (E t + δ)
  let W : ℝ → ℝ := fun t => (S t + B t)^2
  let Y : ℝ → ℝ := fun t => X t + δ + G t
  let J : ℝ → ℝ := fun t => 1 / Y t - κ / (2*ν) * W t
  have hlin (t : ℝ) : HasDerivAt (fun r : ℝ => 1+r) 1 t := by
    have h := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    change HasDerivAt (fun r : ℝ => 1+r) (0+1 : ℝ) t at h
    simpa only [zero_add] using h
  have hB (t : ℝ) (ht : 0 ≤ t) : HasDerivAt B (-F t) t := by
    have hp : 0 < 1+t := by linarith
    have h := (hasDerivAt_const t (A / 2)).div ((hlin t).pow 2) (pow_ne_zero 2 hp.ne')
    change HasDerivAt B _ t at h
    convert h using 1 <;> first
      | rfl
      | norm_num [F, Pi.pow_apply] <;> field_simp [hp.ne'] <;> ring
  have hG (t : ℝ) (ht : 0 ≤ t) : HasDerivAt G (-(b * (F t)^2)) t := by
    have hp : 0 < 1+t := by linarith
    have h := (hasDerivAt_const t (b * A^2 / 5)).div ((hlin t).pow 5)
      (pow_ne_zero 5 hp.ne')
    change HasDerivAt G _ t at h
    convert h using 1 <;> first
      | rfl
      | norm_num [F, Pi.pow_apply] <;> field_simp [hp.ne'] <;> ring
  have hB0 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ B t := by dsimp [B]; positivity
  have hG0 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ G t := by dsimp [G]; positivity
  have hXY (t : ℝ) (ht : 0 ≤ t) : X t ≤ Y t := by
    dsimp only [Y]
    linarith only [hδ, hG0 t ht]
  have hYpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < Y t := by
    dsimp only [Y]
    linarith only [(hn t ht).2, hδ, hG0 t ht.1]
  have hcB : ContinuousOn B (Icc 0 T) :=
    fun t ht => (hB t ht.1).continuousAt.continuousWithinAt
  have hcG : ContinuousOn G (Icc 0 T) :=
    fun t ht => (hG t ht.1).continuousAt.continuousWithinAt
  have hcS : ContinuousOn S (Icc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn (hcE.add continuousOn_const)
  have hcY : ContinuousOn Y (Icc 0 T) := (hcX.add continuousOn_const).add hcG
  have hcJ : ContinuousOn J (Icc 0 T) :=
    (continuousOn_const.div hcY (fun t ht => (hYpos t ht).ne')).sub
      (continuousOn_const.mul ((hcS.add hcB).pow 2))
  have hdJ (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∃ d : ℝ, HasDerivAt J d t ∧ 0 ≤ d := by
    have ht0 : 0 ≤ t := ht.1.le
    have hi : t ∈ Icc 0 T := ⟨ht0, ht.2.le⟩
    obtain ⟨he0, hx0⟩ := hn t hi
    obtain ⟨hde, hdx, he, hx⟩ := hode t ht
    have hsp : 0 < S t := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos he0 hδ)
    have hsl : Real.sqrt (E t) ≤ S t :=
      Real.sqrt_le_sqrt (by linarith : E t ≤ E t + δ)
    have hf0 : 0 ≤ (eLpNorm (fun x => f x t) 2).toReal := ENNReal.toReal_nonneg
    have hf1 : (eLpNorm (fun x => f x t) 2).toReal ≤ F t := hforce t ht0
    have he' : deriv E t + 2 * ν * X t ≤ 2 * F t * S t :=
      he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hf1 (by norm_num)) hsl
        (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (hf0.trans hf1)))
    have hx' : deriv X t - b * (F t)^2 ≤ κ * (X t)^3 := by
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf0 hf1 2) hb
      linarith only [hx, hh]
    have hse : HasDerivAt (fun r => E r + δ) (deriv E t) t := by
      have hh := hde.hasDerivAt.add (hasDerivAt_const t δ)
      change HasDerivAt (fun r => E r + δ) (deriv E t + 0) t at hh
      simpa only [add_zero] using hh
    have hsd : HasDerivAt S (deriv E t / (2 * S t)) t := by
      have hne : E t + δ ≠ 0 := by linarith
      first
      | exact hse.sqrt hne
      | convert (Real.hasDerivAt_sqrt hne).comp t hse using 1 <;>
          first | rfl | simp [S, div_eq_mul_inv, mul_comm]
    let w' := 2 * (S t + B t) * (deriv E t / (2 * S t) - F t)
    have hwd : HasDerivAt W w' t := by
      have hh := (hsd.add (hB t ht0)).pow 2
      change HasDerivAt W _ t at hh
      convert hh using 1 <;> first | rfl | norm_num [w'] <;> ring
    have hneg : deriv E t / (2 * S t) - F t ≤ 0 := by
      apply sub_nonpos.mpr
      apply (div_le_iff₀ (by positivity : 0 < 2 * S t)).2
      linarith only [he', mul_nonneg hν.le hx0]
    have hwle : w' ≤ -(2 * ν * X t) := calc
      w' ≤ 2 * S t * (deriv E t / (2 * S t) - F t) :=
        mul_le_mul_of_nonpos_right (by linarith only [hB0 t ht0]) hneg
      _ = deriv E t - 2 * S t * F t := by field_simp [hsp.ne'] <;> ring
      _ ≤ _ := by linarith only [he']
    let y' := deriv X t - b * (F t)^2
    have hyd : HasDerivAt Y y' t := by
      have hh := (hdx.hasDerivAt.add (hasDerivAt_const t δ)).add (hG t ht0)
      change HasDerivAt Y _ t at hh
      simpa only [y', add_zero, sub_eq_add_neg] using hh
    have hcub : κ * (X t)^3 ≤ (κ * X t) * (Y t)^2 := calc
      _ = (κ * X t) * (X t)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (hXY t ht0) 2)
        (mul_nonneg hκ hx0)
    have hyp := hYpos t hi
    have hinv : -(κ * X t) ≤ -y' / (Y t)^2 := by
      apply (le_div_iff₀ (by positivity : 0 < (Y t)^2)).2
      dsimp only [y']
      linarith only [hx'.trans hcub]
    have hm := mul_le_mul_of_nonneg_left hwle (div_nonneg hκ (by positivity : 0 ≤ 2*ν))
    have hcancel : κ / (2*ν) * -(2 * ν * X t) = -(κ * X t) := by
      field_simp [hν.ne'] <;> ring
    rw [hcancel] at hm
    have hjd := ((hasDerivAt_const t (1 : ℝ)).div hyd hyp.ne').sub
      ((hasDerivAt_const t (κ / (2*ν))).mul hwd)
    change HasDerivAt J _ t at hjd
    refine ⟨_, hjd, ?_⟩
    simpa only [zero_mul, mul_zero, one_mul, mul_one, zero_sub, zero_add, add_zero]
      using sub_nonneg.mpr (hm.trans hinv)
  have hmono : MonotoneOn J (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcJ
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, _⟩ := hdJ t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, hd0⟩ := hdJ t ht
      rwa [hd.deriv]
  intro hj t ht
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hjpos : 0 < J 0 := by simpa [J, Y, W, S, B, G] using hj
  have hw0 : 0 ≤ κ / (2*ν) * W t :=
    mul_nonneg (div_nonneg hκ (by positivity)) (sq_nonneg _)
  have hle : J 0 ≤ 1 / Y t := (hmono hz ht ht.1).trans (sub_le_self _ hw0)
  have hy : Y t ≤ 1 / J 0 := (le_div_iff₀ hjpos).2 (by
    linarith only [(le_div_iff₀ (hYpos t ht)).1 hle])
  simpa [J, Y, W, S, B, G] using (hXY t ht.1).trans hy
```
