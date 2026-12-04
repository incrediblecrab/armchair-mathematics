```lean
open Set MeasureTheory

def ridgeMixedSection (q r k l : ℝ) : Set ℝ :=
  {x | (x ≤ 2*|q+k*x| ∧ 2*|q+k*x| ≤ 1+x) ∧
       (-x ≤ 2*|r+l*x| ∧ 2*|r+l*x| ≤ 1-x)}

noncomputable def ridgeMixM (k l : ℝ) : ℝ := max (1/2) (max (1-2*k) (1-2*l))

private lemma ridgeMix_pos (k l : ℝ) : 0 < ridgeMixM k l :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)

private lemma ridgeMix_upper {q r k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) :
    volume (ridgeMixedSection q r k l) ≤ ENNReal.ofReal (1/ridgeMixM k l) := by
  let S := ridgeMixedSection q r k l
  have hb (x : ℝ) (hx : x ∈ S) : x ∈ Icc (-1:ℝ) 1 :=
    ⟨by linarith [hx.1.2,abs_nonneg (q+k*x)], by linarith [hx.2.2,abs_nonneg (r+l*x)]⟩
  have hspan (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y) :
      y-x ≤ 1/ridgeMixM k l := by
    have H : |q+k*y| ≤ |q+k*x| + k*(y-x) := by
      calc
        _ = |(q+k*x)+k*(y-x)| := by congr 1; ring
        _ ≤ _ := by simpa only [abs_of_nonneg (mul_nonneg hk (sub_nonneg.mpr hxy))] using
            abs_add_le (q+k*x) (k*(y-x))
    have J : |r+l*x| ≤ |r+l*y| + l*(y-x) := by
      calc
        _ = |(r+l*y)+(-(l*(y-x)))| := by congr 1; ring
        _ ≤ _ := by simpa only [abs_neg,abs_of_nonneg (mul_nonneg hl (sub_nonneg.mpr hxy))] using
            abs_add_le (r+l*y) (-(l*(y-x)))
    apply (le_div_iff₀ (ridgeMix_pos _ _)).mpr
    simp only [ridgeMixM, max_def]
    split_ifs <;> nlinarith only [H,J,hx.1.2,hy.1.1,hx.2.1,hy.2.2,(hb x hx).1,(hb y hy).2]
  rcases S.eq_empty_or_nonempty with he | hn
  · change volume S ≤ _
    simp [he]
  have hD : 0 ≤ 1 / ridgeMixM k l := (one_div_pos.mpr (ridgeMix_pos _ _)).le
  have sub : S ⊆ Icc (sInf S) (sInf S+1/ridgeMixM k l) := by
    intro y hy
    refine ⟨csInf_le ⟨-1,fun x hx => (hb x hx).1⟩ hy,?_⟩
    have h : y-1/ridgeMixM k l ≤ sInf S := by
      apply le_csInf hn
      intro x hx
      rcases le_total x y with hxy | hyx
      · linarith only [hspan x y hx hy hxy]
      · linarith
    linarith
  simpa only [Real.volume_Icc,add_sub_cancel_left] using (measure_mono (μ := volume) sub)

private noncomputable def ridgeMixLo (k D : ℝ) := max (k*D/2) ((1-2*k)*D/4)
private noncomputable def ridgeMixHi (k D : ℝ) := 1/2-(1-2*k)*D/4

private lemma ridgeMix_gap {k D : ℝ} (hD : D < 2) (hcap : (1-2*k)*D < 1) :
    ridgeMixLo k D < ridgeMixHi k D := by
  apply max_lt <;> dsimp only [ridgeMixHi] <;> nlinarith only [hD,hcap]

private lemma ridgeMix_piece {k D q x : ℝ} (hk : k ∈ Icc (0:ℝ) (1/2))
    (hq : q ∈ Ioo (ridgeMixLo k D) (ridgeMixHi k D)) (hx : x ∈ Icc (-(D/2)) (D/2)) :
    x ≤ 2*|q+k*x| ∧ 2*|q+k*x| ≤ 1+x := by
  have A : k*D/2 < q := lt_of_le_of_lt (le_max_left _ _) hq.1
  have B : (1-2*k)*D/4 < q := lt_of_le_of_lt (le_max_right _ _) hq.1
  have C : q < 1/2-(1-2*k)*D/4 := hq.2
  have H : 0 ≤ 1-2*k := by linarith [hk.2]
  rw [abs_of_nonneg (show 0 ≤ q+k*x by
    nlinarith only [A,mul_le_mul_of_nonneg_left hx.1 hk.1])]
  constructor
  · nlinarith only [B,mul_le_mul_of_nonneg_left hx.2 H]
  · nlinarith only [C,mul_le_mul_of_nonneg_left hx.1 H]

theorem ridge_mixed_ae_bound_iff {k l C : ℝ}
    (hk : k ∈ Icc (0:ℝ) (1/2)) (hl : l ∈ Icc (0:ℝ) (1/2)) (hC : 0 ≤ C) :
    (∀ᵐ p : ℝ × ℝ, volume (ridgeMixedSection p.1 p.2 k l) ≤ ENNReal.ofReal C) ↔
      1/ridgeMixM k l ≤ C := by
  refine ⟨?_,fun h => Filter.Eventually.of_forall (fun p =>
    (ridgeMix_upper hk.1 hl.1).trans (ENNReal.ofReal_le_ofReal h))⟩
  intro hae
  by_contra! h
  let D := (C+1/ridgeMixM k l)/2
  have hCD : C < D := by dsimp [D]; linarith
  have hDM : D < 1/ridgeMixM k l := by dsimp [D]; linarith
  have hD₀ : 0 ≤ D := hC.trans hCD.le
  have H := (lt_div_iff₀ (ridgeMix_pos k l)).mp hDM
  have cap (a : ℝ) (ha : a ≤ ridgeMixM k l) : a*D < 1 := by
    rw [mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha hD₀) H
  have h₂ : D < 2 := by linarith only [cap (1/2) (le_max_left _ _)]
  have gk := ridgeMix_gap h₂ (cap (1-2*k) ((le_max_left _ _).trans (le_max_right _ _)))
  have gl := ridgeMix_gap h₂ (cap (1-2*l) ((le_max_right _ _).trans (le_max_right _ _)))
  let R := Ioo (ridgeMixLo k D) (ridgeMixHi k D) ×ˢ Ioo (-(ridgeMixHi l D)) (-(ridgeMixLo l D))
  have hpos : 0 < volume R := by
    change 0 < ((volume : Measure ℝ).prod volume) (_ ×ˢ _)
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    have h₁ : 0 < ridgeMixHi k D - ridgeMixLo k D := sub_pos.mpr gk
    have h₂' : 0 < -ridgeMixLo l D - -ridgeMixHi l D := by linarith only [gl]
    rw [← ENNReal.ofReal_mul h₁.le]
    exact ENNReal.ofReal_pos.mpr (mul_pos h₁ h₂')
  have hnull := ae_iff.mp hae
  have hsub : R ⊆ {p : ℝ × ℝ | ¬ volume (ridgeMixedSection p.1 p.2 k l) ≤ ENNReal.ofReal C} := by
    rintro ⟨q,r⟩ hp
    have hq : q ∈ Ioo (ridgeMixLo k D) (ridgeMixHi k D) := hp.1
    have hr : -r ∈ Ioo (ridgeMixLo l D) (ridgeMixHi l D) :=
      ⟨by linarith only [hp.2.2],by linarith only [hp.2.1]⟩
    have hI : Icc (-(D/2)) (D/2) ⊆ ridgeMixedSection q r k l := by
      intro x hx
      have hx' : -x ∈ Icc (-(D/2)) (D/2) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
      have hh := ridgeMix_piece hl hr hx'
      rw [show -r+l*(-x) = -(r+l*x) by ring,abs_neg] at hh
      exact ⟨ridgeMix_piece hk hq hx,hh.1,by linarith only [hh.2]⟩
    have hvol := measure_mono (μ := volume) hI
    rw [Real.volume_Icc,show D/2 - -(D/2) = D by ring] at hvol
    exact not_le.mpr ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC).mpr hCD |>.trans_le hvol)
  exact hpos.ne' (measure_mono_null hsub hnull)

theorem ridge_mixed_physical_cost_iff {k l : ℝ}
    (hk : k ∈ Icc (0:ℝ) (1/2)) (hl : l ∈ Icc (0:ℝ) (1/2)) :
    (∀ᵐ p : ℝ × ℝ, volume (ridgeMixedSection p.1 p.2 k l) ≤
        ENNReal.ofReal (1/Real.sqrt (1/2+k^2+l^2))) ↔
      1/2+k^2+l^2 ≤ (ridgeMixM k l)^2 := by
  have hb : 0 < 1/2+k^2+l^2 := by positivity
  have hs := Real.sqrt_pos.mpr hb
  rw [ridge_mixed_ae_bound_iff hk hl (by positivity),
    div_le_div_iff₀ (ridgeMix_pos k l) hs]
  simp only [one_mul]
  constructor
  · intro h
    calc
      _ = (Real.sqrt (1/2+k^2+l^2))^2 := (Real.sq_sqrt hb.le).symm
      _ ≤ _ := pow_le_pow_left₀ hs.le h 2
  · intro h
    calc
      _ ≤ Real.sqrt ((ridgeMixM k l)^2) := Real.sqrt_le_sqrt h
      _ = _ := Real.sqrt_sq (ridgeMix_pos _ _).le

lemma ridge_mixed_half_fails :
    ¬ (∀ᵐ p : ℝ × ℝ, volume (ridgeMixedSection p.1 p.2 (1/2) (1/2)) ≤ 1) := by
  intro h
  have hk : (1/2:ℝ) ∈ Icc (0:ℝ) (1/2) := ⟨by norm_num,le_rfl⟩
  have H := (ridge_mixed_ae_bound_iff hk hk (C := 1) (by norm_num)).mp
    (by simpa only [ENNReal.ofReal_one] using h)
  norm_num [ridgeMixM] at H
```
