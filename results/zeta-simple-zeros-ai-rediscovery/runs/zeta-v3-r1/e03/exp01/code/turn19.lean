import Mathlib

namespace Problem

open Complex Set

noncomputable section

def IsNontrivialZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

def zetaZeroOrder (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

def nontrivialZerosUpTo (T : ℝ) : Set ℂ := {ρ | IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T}

def zeroCount (T : ℝ) : ℕ := ∑ᶠ ρ ∈ nontrivialZerosUpTo T, zetaZeroOrder ρ

def simpleCriticalZeroCount (T : ℝ) : ℕ :=
  {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}.ncard

def SimpleCriticalLowerDensityAtLeast (κ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ T in Filter.atTop, (κ - ε) * (zeroCount T : ℝ) ≤ simpleCriticalZeroCount T

end


-- from e01/library/l00
theorem density_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) : SimpleCriticalLowerDensityAtLeast κ := by
  intro ε hε
  apply Filter.Eventually.of_forall
  intro T
  have hmul : (κ - ε) * (zeroCount T : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hκ.trans hε.le)) (Nat.cast_nonneg _)
  exact hmul.trans (Nat.cast_nonneg _)

-- from e02/library/l00
theorem singleton_zero_of_reflection (Z : Multiset ℂ) (hone : Z.card = 1)
    (hreflect : ∀ ρ ∈ Z, 1 - (starRingEnd ℂ) ρ ∈ Z) :
    ∃ ρ : ℂ, Z = {ρ} ∧ ρ.re = 1 / 2 ∧ Z.count ρ = 1 := by
  classical
  obtain ⟨ρ, rfl⟩ : ∃ ρ : ℂ, Z = {ρ} := Multiset.card_eq_one.mp hone
  have hfix : 1 - (starRingEnd ℂ) ρ = ρ := by
    simpa using hreflect ρ (by simp)
  have hre := congrArg Complex.re hfix
  simp at hre
  exact ⟨ρ, rfl, by linarith, by simp⟩

-- from e02/library/l01
theorem certified_family_le_simpleCriticalZeroCount {T : ℝ} {k : ℕ}
    (hN : 0 < zeroCount T) (D : Fin k → Set ℂ) (Z : Fin k → Multiset ℂ)
    (hdisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hone : ∀ i, (Z i).card = 1)
    (hreflect : ∀ i, ∀ ρ ∈ Z i, 1 - (starRingEnd ℂ) ρ ∈ Z i)
    (hlisted : ∀ i, ∀ ρ ∈ Z i, ρ ∈ D i ∧ ρ ∈ nontrivialZerosUpTo T ∧
      analyticOrderAt riemannZeta ρ = (Z i).count ρ) :
    k ≤ simpleCriticalZeroCount T := by
  classical
  let S : Set ℂ := {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
    0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}
  change k ≤ S.ncard
  rw [zeroCount, finsum_mem_def] at hN
  have hfin : (Function.support ((nontrivialZerosUpTo T).indicator zetaZeroOrder)).Finite := by
    by_contra hinf
    exact (ne_of_gt hN) (finsum_of_not_hasFiniteSupport hinf)
  have hS : S.Finite := hfin.subset (by
    rintro ρ ⟨hz, _, hpos, hle, hord⟩
    have hm : ρ ∈ nontrivialZerosUpTo T := ⟨hz, hpos, hle⟩
    change (nontrivialZerosUpTo T).indicator zetaZeroOrder ρ ≠ 0
    rw [Set.indicator_of_mem hm]
    simp [zetaZeroOrder, hord])
  have hw (i : Fin k) : ∃ ρ ∈ D i, ρ ∈ S := by
    obtain ⟨ρ, heq⟩ := Multiset.card_eq_one.mp (hone i)
    have hm : ρ ∈ Z i := by simp [heq]
    have hfix : 1 - (starRingEnd ℂ) ρ = ρ := by
      simpa [heq] using hreflect i ρ hm
    have hre := congrArg Complex.re hfix
    simp at hre
    obtain ⟨hd, hz, hord⟩ := hlisted i ρ hm
    exact ⟨ρ, hd, hz.1, by linarith, hz.2.1, hz.2.2, by simpa [heq] using hord⟩
  choose x hxD hxS using hw
  have hinj : Function.Injective x := by
    intro i j heq
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hxD i) (heq.symm ▸ hxD j)
  calc
    k = (Set.range x).ncard := by
      simpa using (Set.ncard_range_of_injective hinj).symm
    _ ≤ S.ncard := Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact hxS i) hS

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

noncomputable def rectArgFlux (F : ℂ → ℂ) (l r b t : ℝ) : ℝ :=
  ((∫ x in l..r, (F ((x : ℂ) + (b : ℂ) * I)).im) -
   (∫ x in l..r, (F ((x : ℂ) + (t : ℂ) * I)).im)) +
  ((∫ y in b..t, (F ((r : ℂ) + (y : ℂ) * I)).re) -
   (∫ y in b..t, (F ((l : ℂ) + (y : ℂ) * I)).re))

noncomputable def outerArgFlux (F : ℂ → ℂ) (l r b t : ℝ) : ℝ :=
  ((∫ x in l..r, (F ((x : ℂ) + (b : ℂ) * I)).im) -
   (∫ x in l..r, (F ((x : ℂ) + (t : ℂ) * I)).im)) +
   (∫ y in b..t, (F ((r : ℂ) + (y : ℂ) * I)).re)

def RectEdgeContinuous (F : ℂ → ℂ) (l r b t : ℝ) : Prop :=
  (∀ y, y = b ∨ y = t → ContinuousOn
    (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * I)) (uIcc l r)) ∧
  (∀ x, x = l ∨ x = r → ContinuousOn
    (fun y : ℝ => F ((x : ℂ) + (y : ℂ) * I)) (uIcc b t))

def RectEdgeEq (A B : ℂ → ℂ) (l r b t : ℝ) : Prop :=
  (∀ y, y = b ∨ y = t → ∀ x ∈ uIcc l r,
    A ((x : ℂ) + (y : ℂ) * I) = B ((x : ℂ) + (y : ℂ) * I)) ∧
  (∀ x, x = l ∨ x = r → ∀ y ∈ uIcc b t,
    A ((x : ℂ) + (y : ℂ) * I) = B ((x : ℂ) + (y : ℂ) * I))

theorem rect_flux_congr {F H : ℂ → ℂ} {l r b t : ℝ} (h : RectEdgeEq F H l r b t) :
    rectArgFlux F l r b t = rectArgFlux H l r b t := by
  have hh (y : ℝ) (hy : y = b ∨ y = t) :
      (∫ x in l..r, (F ((x : ℂ) + (y : ℂ) * I)).im) =
      (∫ x in l..r, (H ((x : ℂ) + (y : ℂ) * I)).im) :=
    intervalIntegral.integral_congr (fun x hx => congrArg Complex.im (h.1 y hy x hx))
  have hv (x : ℝ) (hx : x = l ∨ x = r) :
      (∫ y in b..t, (F ((x : ℂ) + (y : ℂ) * I)).re) =
      (∫ y in b..t, (H ((x : ℂ) + (y : ℂ) * I)).re) :=
    intervalIntegral.integral_congr (fun y hy => congrArg Complex.re (h.2 x hx y hy))
  unfold rectArgFlux
  rw [hh b (.inl rfl), hh t (.inr rfl), hv r (.inr rfl), hv l (.inl rfl)]

theorem rectArgFlux_add {F H : ℂ → ℂ} {l r b t : ℝ}
    (hF : RectEdgeContinuous F l r b t) (hH : RectEdgeContinuous H l r b t) :
    rectArgFlux (F + H) l r b t = rectArgFlux F l r b t + rectArgFlux H l r b t := by
  have hh (y : ℝ) (hy : y = b ∨ y = t) :
      (∫ x in l..r, ((F + H) ((x : ℂ) + (y : ℂ) * I)).im) =
      (∫ x in l..r, (F ((x : ℂ) + (y : ℂ) * I)).im) +
      (∫ x in l..r, (H ((x : ℂ) + (y : ℂ) * I)).im) :=
    intervalIntegral.integral_add
      (continuous_im.comp_continuousOn (hF.1 y hy)).intervalIntegrable
      (continuous_im.comp_continuousOn (hH.1 y hy)).intervalIntegrable
  have hv (x : ℝ) (hx : x = l ∨ x = r) :
      (∫ y in b..t, ((F + H) ((x : ℂ) + (y : ℂ) * I)).re) =
      (∫ y in b..t, (F ((x : ℂ) + (y : ℂ) * I)).re) +
      (∫ y in b..t, (H ((x : ℂ) + (y : ℂ) * I)).re) :=
    intervalIntegral.integral_add
      (continuous_re.comp_continuousOn (hF.2 x hx)).intervalIntegrable
      (continuous_re.comp_continuousOn (hH.2 x hx)).intervalIntegrable
  unfold rectArgFlux
  rw [hh b (.inl rfl), hh t (.inr rfl), hv r (.inr rfl), hv l (.inl rfl)]
  ring

theorem rect_regular {F : ℂ → ℂ} {l r b t : ℝ}
    (hF : DifferentiableOn ℂ F (uIcc l r ×ℂ uIcc b t)) :
    RectEdgeContinuous F l r b t ∧ rectArgFlux F l r b t = 0 := by
  let xy (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I
  have hre (x y : ℝ) : (xy x y).re = x := by simp [xy]
  have him (x y : ℝ) : (xy x y).im = y := by simp [xy]
  have hm (x y : ℝ) (hx : x ∈ uIcc l r) (hy : y ∈ uIcc b t) :
      xy x y ∈ uIcc l r ×ℂ uIcc b t := by
    change (xy x y).re ∈ uIcc l r ∧ (xy x y).im ∈ uIcc b t
    simpa only [hre, him] using And.intro hx hy
  have hor (y : ℝ) (hy : y ∈ uIcc b t) :
      ContinuousOn (fun x => F (xy x y)) (uIcc l r) := by
    change ContinuousOn (F ∘ fun x => xy x y) _
    apply hF.continuousOn.comp
    · dsimp [xy]; fun_prop
    · exact fun x hx => hm x y hx hy
  have vert (x : ℝ) (hx : x ∈ uIcc l r) :
      ContinuousOn (fun y => F (xy x y)) (uIcc b t) := by
    change ContinuousOn (F ∘ fun y => xy x y) _
    apply hF.continuousOn.comp
    · dsimp [xy]; fun_prop
    · exact fun y hy => hm x y hx hy
  constructor
  · constructor
    · rintro y (rfl | rfl)
      · exact hor _ left_mem_uIcc
      · exact hor _ right_mem_uIcc
    · rintro x (rfl | rfl)
      · exact vert _ left_mem_uIcc
      · exact vert _ right_mem_uIcc
  · have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      (xy l b) (xy r t) (by simpa only [hre, him] using hF)
    simp only [hre, him] at hc
    have hi := congrArg Complex.im hc
    change (((∫ x in l..r, F (xy x b)) - ∫ x in l..r, F (xy x t)) +
      I • (∫ y in b..t, F (xy r y)) - I • (∫ y in b..t, F (xy l y))).im = 0 at hi
    simp only [sub_im, add_im, smul_eq_mul, I_mul_im] at hi
    unfold rectArgFlux
    change ((∫ x in l..r, imCLM (F (xy x b))) - (∫ x in l..r, imCLM (F (xy x t)))) +
      ((∫ y in b..t, reCLM (F (xy r y))) - (∫ y in b..t, reCLM (F (xy l y)))) = 0
    rw [imCLM.intervalIntegral_comp_comm (hor b left_mem_uIcc).intervalIntegrable,
      imCLM.intervalIntegral_comp_comm (hor t right_mem_uIcc).intervalIntegrable,
      reCLM.intervalIntegral_comp_comm (vert r right_mem_uIcc).intervalIntegrable,
      reCLM.intervalIntegral_comp_comm (vert l left_mem_uIcc).intervalIntegrable]
    simp only [imCLM_apply, reCLM_apply]
    linarith

theorem rect_kernel_integral (a b c d : ℝ) (hd : d ≠ 0) :
    (∫ x in a..b, d / ((x - c)^2 + d^2)) =
      Real.arctan ((b - c) / d) - Real.arctan ((a - c) / d) := by
  have hn (x : ℝ) : (x - c)^2 + d^2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hd)).ne'
  have H (x : ℝ) : HasDerivAt (fun y : ℝ => Real.arctan ((y - c) / d))
      (d / ((x - c)^2 + d^2)) x := by
    have h := (Real.hasDerivAt_arctan ((x - c) / d)).comp x
      (((hasDerivAt_id x).sub_const c).div_const d)
    change HasDerivAt (fun y : ℝ => Real.arctan ((y - c) / d))
      (1 / (1 + ((x - c) / d)^2) * (1 / d)) x at h
    have he : 1 + ((x - c) / d)^2 = ((x - c)^2 + d^2) / d^2 := by
      rw [div_pow]
      field_simp [hd]
      ring
    rw [he, div_div_eq_mul_div] at h
    convert h using 1
    field_simp [hd, hn x]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H x)
    ((continuous_const.div (by fun_prop) hn).intervalIntegrable _ _)

theorem rect_pole_flux {l r b t : ℝ} {p : ℂ}
    (hl : l < p.re) (hr : p.re < r) (hb : b < p.im) (ht : p.im < t) :
    rectArgFlux (fun z => (z - p)⁻¹) l r b t = 2 * Real.pi := by
  have hh (x y : ℝ) :
      (((x : ℂ) + (y : ℂ) * I - p)⁻¹).im =
        (p.im - y) / ((x - p.re)^2 + (p.im - y)^2) := by
    simp [Complex.inv_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring_nf
  have hv (x y : ℝ) :
      (((x : ℂ) + (y : ℂ) * I - p)⁻¹).re =
        (x - p.re) / ((y - p.im)^2 + (x - p.re)^2) := by
    simp [Complex.inv_re, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring_nf
  simp only [rectArgFlux, hh, hv]
  rw [rect_kernel_integral _ _ _ _ (sub_ne_zero.mpr hb.ne'),
      rect_kernel_integral _ _ _ _ (sub_ne_zero.mpr ht.ne),
      rect_kernel_integral _ _ _ _ (sub_ne_zero.mpr hr.ne'),
      rect_kernel_integral _ _ _ _ (sub_ne_zero.mpr hl.ne)]
  have corner {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
      Real.arctan (a / d) + Real.arctan (d / a) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos ha hd)
    rw [inv_div] at h
    linarith
  rw [show l - p.re = -(p.re - l) by ring,
      show b - p.im = -(p.im - b) by ring,
      show p.im - t = -(t - p.im) by ring]
  simp only [neg_div, div_neg, neg_neg, Real.arctan_neg]
  linarith [corner (sub_pos.mpr hl) (sub_pos.mpr hb),
    corner (sub_pos.mpr hr) (sub_pos.mpr hb),
    corner (sub_pos.mpr hl) (sub_pos.mpr ht),
    corner (sub_pos.mpr hr) (sub_pos.mpr ht)]

theorem rectPole_cont {l r b t : ℝ} {p : ℂ}
    (hl : l < p.re) (hr : p.re < r) (hb : b < p.im) (ht : p.im < t) :
    RectEdgeContinuous (fun z => (z - p)⁻¹) l r b t := by
  have hx (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have hy (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  constructor
  · intro y he
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x _
    apply sub_ne_zero.mpr
    intro h
    have H := congrArg Complex.im h
    rw [hy] at H
    rcases he with rfl | rfl <;> linarith
  · intro x he
    apply ContinuousOn.inv₀ (by fun_prop)
    intro y _
    apply sub_ne_zero.mpr
    intro h
    have H := congrArg Complex.re h
    rw [hx] at H
    rcases he with rfl | rfl <;> linarith

noncomputable def rectPoleSum : List ℂ → ℂ → ℂ
  | [] => 0
  | p :: P => (fun z => (z - p)⁻¹) + rectPoleSum P

theorem rectPoleSum_flux {l r b t : ℝ} (P : List ℂ)
    (hin : ∀ p ∈ P, l < p.re ∧ p.re < r ∧ b < p.im ∧ p.im < t) :
    RectEdgeContinuous (rectPoleSum P) l r b t ∧
    rectArgFlux (rectPoleSum P) l r b t = 2 * Real.pi * P.length := by
  induction P with
  | nil =>
    constructor
    · constructor <;> intro c hc <;> exact continuousOn_const
    · simp [rectPoleSum, rectArgFlux]
  | cons p P ih =>
    obtain ⟨hl, hr, hb, ht⟩ := hin p (by simp)
    obtain ⟨hC, hV⟩ := ih (fun z hz => hin z (by simp [hz]))
    have hc := rectPole_cont hl hr hb ht
    constructor
    · constructor
      · intro y hy
        exact (hc.1 y hy).add (hC.1 y hy)
      · intro x hx
        exact (hc.2 x hx).add (hC.2 x hx)
    · rw [rectPoleSum, rectArgFlux_add hc hC, rect_pole_flux hl hr hb ht, hV]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

theorem vertical_log_flux {Q : ℂ → ℂ} {x b t : ℝ}
    (ha : ∀ y ∈ uIcc b t, AnalyticAt ℂ Q ((x : ℂ) + (y : ℂ) * I))
    (hs : ∀ y ∈ uIcc b t, Q ((x : ℂ) + (y : ℂ) * I) ∈ slitPlane) :
    (∫ y in b..t, (logDeriv Q ((x : ℂ) + (y : ℂ) * I)).re) =
      (Q ((x : ℂ) + (t : ℂ) * I)).arg - (Q ((x : ℂ) + (b : ℂ) * I)).arg := by
  let w (z : ℂ) := (x : ℂ) + z * I
  have hw (z : ℂ) : HasDerivAt w I z := by
    simpa [w] using (((hasDerivAt_id z).mul_const I).const_add (x : ℂ))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro y hy
    have H := ((((Complex.hasDerivAt_log (hs y hy)).comp _ (ha y hy).differentiableAt.hasDerivAt).comp
      (y : ℂ) (hw y)).const_mul (-I)).real_of_complex
    simpa [Function.comp_def, w, Complex.log_im, logDeriv, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using H
  · apply ContinuousOn.intervalIntegrable
    intro y hy
    have hn : Q (w y) ≠ 0 := by
      intro hz
      have hh := Complex.mem_slitPlane_iff.mp (hs y hy)
      change 0 < (Q (w y)).re ∨ (Q (w y)).im ≠ 0 at hh
      simp [hz] at hh
    have hd : ContinuousAt (fun z => deriv Q z / Q z) (w y) :=
      (ha y hy).deriv.continuousAt.div (ha y hy).continuousAt hn
    have hw' : ContinuousAt (fun v : ℝ => w (v : ℂ)) y :=
      (hw y).continuousAt.comp Complex.continuous_ofReal.continuousAt
    have H := Complex.continuous_re.continuousAt.tendsto.comp (hd.tendsto.comp hw'.tendsto)
    exact (show ContinuousAt (fun v : ℝ => (deriv Q (w v) / Q (w v)).re) y from H).continuousWithinAt

-- P and M list the positive and negative principal parts with repetition.
-- Common entries cancel; no disjointness of the lists is needed.
theorem finite_rectangle_comparison {Q H : ℂ → ℂ} {l r b t : ℝ} (P M : List ℂ)
    (hP : ∀ p ∈ P, l < p.re ∧ p.re < r ∧ b < p.im ∧ p.im < t)
    (hM : ∀ p ∈ M, l < p.re ∧ p.re < r ∧ b < p.im ∧ p.im < t)
    (hH : DifferentiableOn ℂ H (uIcc l r ×ℂ uIcc b t))
    (hQ : RectEdgeContinuous (logDeriv Q) l r b t)
    (hparts : RectEdgeEq (logDeriv Q + rectPoleSum M) (H + rectPoleSum P) l r b t)
    (ha : ∀ y ∈ uIcc b t, AnalyticAt ℂ Q ((l : ℂ) + (y : ℂ) * I))
    (hs : ∀ y ∈ uIcc b t, Q ((l : ℂ) + (y : ℂ) * I) ∈ slitPlane) :
    2 * Real.pi * ((P.length : ℝ) - M.length) =
      outerArgFlux (logDeriv Q) l r b t -
      ((Q ((l : ℂ) + (t : ℂ) * I)).arg - (Q ((l : ℂ) + (b : ℂ) * I)).arg) := by
  obtain ⟨hCP, hVP⟩ := rectPoleSum_flux P hP
  obtain ⟨hCM, hVM⟩ := rectPoleSum_flux M hM
  obtain ⟨hCH, hVH⟩ := rect_regular hH
  have E := rect_flux_congr hparts
  rw [rectArgFlux_add hQ hCM, rectArgFlux_add hCH hCP, hVP, hVM, hVH, zero_add] at E
  unfold rectArgFlux at E
  rw [vertical_log_flux ha hs] at E
  unfold outerArgFlux
  linarith only [E]

-- Exact signed defect, before discarding the nonnegative excess at line zeros.
theorem finite_rectangle_defect (nf ng : ℕ) (L : Finset ℂ) (m : ℂ → ℕ)
    (outer topArg bottomArg : ℝ)
    (hflux : 2 * Real.pi * ((ng : ℝ) - nf) = outer - (topArg - bottomArg)) :
    ((2 * nf + ∑ z ∈ L, m z : ℕ) : ℝ) -
      ((∑ z ∈ L, if m z = 1 then 1 else 0 : ℕ) : ℝ) +
      ((∑ z ∈ L, (m z - 2) : ℕ) : ℝ) =
    2 * ((ng + ∑ z ∈ L, (m z - 1) : ℕ) : ℝ) +
      (topArg - bottomArg - outer) / Real.pi := by
  have hnat : (∑ z ∈ L, m z) + (∑ z ∈ L, (m z - 2)) =
      (∑ z ∈ L, if m z = 1 then 1 else 0) + 2 * (∑ z ∈ L, (m z - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by split_ifs <;> omega
  have hbal := congrArg (fun n : ℕ => (n : ℝ)) hnat
  have hd : 2 * (nf : ℝ) - 2 * (ng : ℝ) = (topArg - bottomArg - outer) / Real.pi := by
    apply (eq_div_iff Real.pi_pos.ne').2
    linarith only [hflux]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hbal ⊢
  linarith only [hbal, hd]


#check @answer
#print axioms answer

end Problem
