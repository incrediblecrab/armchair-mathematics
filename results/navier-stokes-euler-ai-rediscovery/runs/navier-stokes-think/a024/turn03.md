```lean
open Set MeasureTheory

/-- No smallness hypothesis on the initial energy or enstrophy. On an interval
where the two differential inequalities hold, enstrophy has an explicit bound
at every time past `κ * m^2 / 2`. This does not assert existence up to that time. -/
theorem large_data_late_enstrophy_bound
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
    let m := (Real.sqrt (E 0 + δ) + A / 2)^2 / (2 * ν) + (b * A^2 / 5 + δ) / 4
    ∀ t ∈ Icc 0 T, κ * m^2 / 2 < t → X t ≤ m / (t - κ * m^2 / 2) := by
  dsimp only
  let F : ℝ → ℝ := fun t => A / (1+t)^3
  let B : ℝ → ℝ := fun t => (A / 2) / (1+t)^2
  let a := b * A^2 / 5 + δ
  let G : ℝ → ℝ := fun t => a / (1+t)^5
  let Q : ℝ → ℝ := fun t => (a / 4) / (1+t)^4
  let S : ℝ → ℝ := fun t => Real.sqrt (E t + δ)
  let W : ℝ → ℝ := fun t => (S t + B t)^2
  let H : ℝ → ℝ := fun t => 1 / (2*ν) * W t + Q t
  let D : ℝ → ℝ := fun t => H 0 - H t
  let Y : ℝ → ℝ := fun t => X t + G t
  have ha : 0 < a := by dsimp [a]; positivity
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
  have hG (t : ℝ) (ht : 0 ≤ t) : HasDerivAt G (-(5*a / (1+t)^6)) t := by
    have hp : 0 < 1+t := by linarith
    have h := (hasDerivAt_const t a).div ((hlin t).pow 5) (pow_ne_zero 5 hp.ne')
    change HasDerivAt G _ t at h
    convert h using 1 <;> first
      | rfl
      | norm_num [Pi.pow_apply] <;> field_simp [hp.ne'] <;> ring
  have hQ (t : ℝ) (ht : 0 ≤ t) : HasDerivAt Q (-G t) t := by
    have hp : 0 < 1+t := by linarith
    have h := (hasDerivAt_const t (a / 4)).div ((hlin t).pow 4) (pow_ne_zero 4 hp.ne')
    change HasDerivAt Q _ t at h
    convert h using 1 <;> first
      | rfl
      | norm_num [G, Pi.pow_apply] <;> field_simp [hp.ne'] <;> ring
  have hGpos (t : ℝ) (ht : 0 ≤ t) : 0 < G t := by dsimp [G]; positivity
  have hYpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < Y t :=
    add_pos_of_nonneg_of_pos (hn t ht).2 (hGpos t ht.1)
  have hcB : ContinuousOn B (Icc 0 T) :=
    fun t ht => (hB t ht.1).continuousAt.continuousWithinAt
  have hcG : ContinuousOn G (Icc 0 T) :=
    fun t ht => (hG t ht.1).continuousAt.continuousWithinAt
  have hcQ : ContinuousOn Q (Icc 0 T) :=
    fun t ht => (hQ t ht.1).continuousAt.continuousWithinAt
  have hcS : ContinuousOn S (Icc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn (hcE.add continuousOn_const)
  have hcD : ContinuousOn D (Icc 0 T) :=
    continuousOn_const.sub ((continuousOn_const.mul ((hcS.add hcB).pow 2)).add hcQ)
  have hcY : ContinuousOn Y (Icc 0 T) := hcX.add hcG
  have hdiff (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∃ d y : ℝ, HasDerivAt D d t ∧ HasDerivAt Y y t ∧
        Y t ≤ d ∧ y ≤ κ * (Y t)^3 := by
    have ht0 := ht.1.le
    have hi : t ∈ Icc 0 T := ⟨ht0, ht.2.le⟩
    have hp : 0 < 1+t := by linarith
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
    have hse : HasDerivAt (fun r => E r + δ) (deriv E t) t := by
      have hh := hde.hasDerivAt.add (hasDerivAt_const t δ)
      change HasDerivAt (fun r => E r + δ) (deriv E t + 0) t at hh
      simpa only [add_zero] using hh
    have hsd : HasDerivAt S (deriv E t / (2 * S t)) t := hse.sqrt (by linarith)
    let w' := 2 * (S t + B t) * (deriv E t / (2 * S t) - F t)
    have hwd : HasDerivAt W w' t := by
      have hh := (hsd.add (hB t ht0)).pow 2
      change HasDerivAt W _ t at hh
      simpa [w', Pi.add_apply, sub_eq_add_neg] using hh
    have hneg : deriv E t / (2 * S t) - F t ≤ 0 := by
      apply sub_nonpos.mpr
      apply (div_le_iff₀ (by positivity : 0 < 2 * S t)).2
      linarith only [he', mul_nonneg hν.le hx0]
    have hB0 : 0 ≤ B t := by dsimp [B]; positivity
    have hwle : w' ≤ -(2 * ν * X t) := calc
      w' ≤ 2 * S t * (deriv E t / (2 * S t) - F t) :=
        mul_le_mul_of_nonpos_right (by linarith only [hB0]) hneg
      _ = deriv E t - 2 * S t * F t := by field_simp [hsp.ne'] <;> ring
      _ ≤ _ := by linarith only [he']
    have hw := mul_le_mul_of_nonneg_left hwle (by positivity : 0 ≤ 1 / (2*ν))
    have hcancel : 1 / (2*ν) * -(2 * ν * X t) = -(X t) := by
      field_simp [hν.ne'] <;> ring
    rw [hcancel] at hw
    have hd := (hasDerivAt_const t (H 0)).sub
      (((hasDerivAt_const t (1 / (2*ν))).mul hwd).add (hQ t ht0))
    have hy := hdx.hasDerivAt.add (hG t ht0)
    change HasDerivAt D _ t at hd
    change HasDerivAt Y _ t at hy
    refine ⟨_, _, hd, hy, ?_, ?_⟩
    · change X t + G t ≤ _
      linarith only [hw]
    · have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf0 hf1 2) hb
      have hgdom : b * (F t)^2 ≤ 5*a / (1+t)^6 := calc
        _ = (b*A^2) / (1+t)^6 := by dsimp [F]; field_simp [hp.ne'] <;> ring
        _ ≤ _ := div_le_div_of_nonneg_right (by dsimp only [a]; linarith only [hδ])
          (by positivity)
      have hxy : X t ≤ Y t := le_add_of_nonneg_right (hGpos t ht0).le
      have hcub := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxy 3) hκ
      linarith only [hx, hsq, hgdom, hcub]
  have mono {U : ℝ → ℝ} (hc : ContinuousOn U (Icc 0 T))
      (hd : ∀ t ∈ Ioo 0 T, ∃ u : ℝ, HasDerivAt U u t ∧ 0 ≤ u) :
      MonotoneOn U (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_, hu, _⟩ := hd t ht
      exact hu.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_, hu, hpos⟩ := hd t ht
      rwa [hu.deriv]
  have hmonoD : MonotoneOn D (Icc 0 T) := by
    apply mono hcD
    intro t ht
    obtain ⟨d, y, hd, _, hdy, _⟩ := hdiff t ht
    exact ⟨d, hd, (hYpos t ⟨ht.1.le, ht.2.le⟩).le.trans hdy⟩
  have hDnon (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ D t := by
    have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
    simpa only [D, sub_self] using hmonoD hz ht ht.1
  -- D' ≥ Y and Y' ≤ κY³ imply (D/Y + κD²/2)' ≥ 1.
  let L : ℝ → ℝ := fun t => D t / Y t + (κ/2) * (D t * D t) - t
  have hcL : ContinuousOn L (Icc 0 T) :=
    ((hcD.div hcY (fun t ht => (hYpos t ht).ne')).add
      (continuousOn_const.mul (hcD.mul hcD))).sub continuousOn_id
  have hmonoL : MonotoneOn L (Icc 0 T) := by
    apply mono hcL
    intro t ht
    have hi : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have hyp := hYpos t hi
    have hDp := hDnon t hi
    obtain ⟨d, y, hd, hy, hdlo, hyhi⟩ := hdiff t ht
    have hr : 1 - κ * D t * Y t ≤ (d * Y t - D t * y) / (Y t)^2 := by
      apply (le_div_iff₀ (by positivity : 0 < (Y t)^2)).2
      linarith only [mul_le_mul_of_nonneg_right hdlo hyp.le,
        mul_le_mul_of_nonneg_left hyhi hDp]
    have hh := (((hd.div hy hyp.ne').add
      ((hasDerivAt_const t (κ/2)).mul (hd.mul hd))).sub (hasDerivAt_id t))
    change HasDerivAt L _ t at hh
    refine ⟨_, hh, ?_⟩
    linarith only [hr, mul_le_mul_of_nonneg_left hdlo (mul_nonneg hκ hDp)]
  intro t ht hlate
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hL : 0 ≤ D t / Y t + (κ/2) * (D t * D t) - t := by
    simpa only [L, D, sub_self, zero_div, zero_mul, mul_zero, add_zero, sub_zero]
      using hmonoL hz ht ht.1
  have ht0 := ht.1
  have hHnon : 0 ≤ H t := by dsimp only [H, W, Q]; positivity
  have hDt : D t ≤ H 0 := sub_le_self _ hHnon
  have hyp := hYpos t ht
  have hquota : t - κ * (H 0)^2 / 2 ≤ H 0 / Y t := by
    linarith only [hL, div_le_div_of_nonneg_right hDt hyp.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hDnon t ht) hDt 2) hκ]
  have hinit : H 0 =
      (Real.sqrt (E 0 + δ) + A / 2)^2 / (2*ν) + (b*A^2 / 5 + δ) / 4 := by
    simp [H, W, S, B, Q, a] <;> ring
  rw [← hinit] at hlate ⊢
  have hbound : Y t ≤ H 0 / (t - κ * (H 0)^2 / 2) := by
    apply (le_div_iff₀ (sub_pos.mpr hlate)).2
    linarith only [(le_div_iff₀ hyp).1 hquota]
  exact (le_add_of_nonneg_right (hGpos t ht.1).le : X t ≤ Y t).trans hbound
```
