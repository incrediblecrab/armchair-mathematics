```lean
open Set MeasureTheory

def ridgeMixedSection (q r k l : ℝ) : Set ℝ :=
  {x | (x ≤ 2*|q+k*x| ∧ 2*|q+k*x| ≤ 1+x) ∧
       (-x ≤ 2*|r+l*x| ∧ 2*|r+l*x| ≤ 1-x)}

lemma ridgeMixed_bounded (q r k l : ℝ) : ridgeMixedSection q r k l ⊆ Icc (-1) 1 := by
  intro x hx
  exact ⟨by linarith [hx.1.2, abs_nonneg (q+k*x)],
    by linarith [hx.2.2, abs_nonneg (r+l*x)]⟩

private lemma ridgeAbsTravel (q k x y : ℝ) (h : x ≤ y) :
    |q+k*y| ≤ |q+k*x| + |k| * (y-x) := by
  calc
    _ = |(q+k*x)+k*(y-x)| := by congr 1; ring
    _ ≤ _ := by simpa only [abs_mul, abs_of_nonneg (sub_nonneg.mpr h)] using
        abs_add_le (q+k*x) (k*(y-x))

lemma ridgeMixed_diameter {q r k l x y : ℝ}
    (hx : x ∈ ridgeMixedSection q r k l) (hy : y ∈ ridgeMixedSection q r k l)
    (hxy : x ≤ y) :
    y-x ≤ 2 ∧ (1-2*|k|)*(y-x) ≤ 1 ∧ (1-2*|l|)*(y-x) ≤ 1 := by
  have H := ridgeAbsTravel q k x y hxy
  have H' : |r+l*x| ≤ |r+l*y| + |l| * (y-x) := by
    calc
      _ = |(r+l*y)+(-(l*(y-x)))| := by congr 1; ring
      _ ≤ _ := by simpa only [abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxy)] using
          abs_add_le (r+l*y) (-(l*(y-x)))
  refine ⟨by linarith [(ridgeMixed_bounded _ _ _ _ hx).1,
      (ridgeMixed_bounded _ _ _ _ hy).2], ?_, ?_⟩
  · nlinarith only [H,hx.1.2,hy.1.1]
  · nlinarith only [H',hx.2.1,hy.2.2]

private lemma ridgeVolume_of_span {S : Set ℝ} {D : ℝ} (hb : BddBelow S)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → y-x ≤ D) (hD : 0 ≤ D) :
    volume S ≤ ENNReal.ofReal D := by
  rcases S.eq_empty_or_nonempty with he | hn
  · simp [he]
  have hsub : S ⊆ Icc (sInf S) (sInf S + D) := by
    intro y hy
    refine ⟨csInf_le hb hy, ?_⟩
    have H : y-D ≤ sInf S := by
      apply le_csInf hn
      intro x hx
      rcases le_total x y with hxy | hyx
      · linarith only [h x hx y hy hxy]
      · linarith
    linarith
  simpa only [Real.volume_Icc, add_sub_cancel_left] using
    (measure_mono (μ := volume) hsub)

lemma ridgeMixed_upper (q r k l D : ℝ) (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → (1-2*|k|)*t ≤ 1 → (1-2*|l|)*t ≤ 1 → t ≤ D) :
    volume (ridgeMixedSection q r k l) ≤ ENNReal.ofReal D := by
  apply ridgeVolume_of_span ⟨-1,fun x hx => (ridgeMixed_bounded _ _ _ _ hx).1⟩ _ hD
  intro x hx y hy hxy
  obtain ⟨h₁,h₂,h₃⟩ := ridgeMixed_diameter hx hy hxy
  exact h _ (sub_nonneg.mpr hxy) h₁ h₂ h₃

private lemma ridgeMixed_one_side {k D x : ℝ}
    (hk : k ∈ Icc (0:ℝ) (1/2)) (hD : D ≤ 2) (hcap : (1-2*k)*D ≤ 1)
    (hx : x ∈ Icc (-(D/2)) (D/2)) :
    let q := (1-D/2)/2 + k*(D/2)
    x ≤ 2*|q+k*x| ∧ 2*|q+k*x| ≤ 1+x := by
  dsimp only
  have ha : 0 ≤ 1-2*k := by linarith [hk.2]
  have hb : 0 ≤ x+D/2 := by linarith [hx.1]
  have hc : 0 ≤ D/2-x := by linarith [hx.2]
  rw [abs_of_nonneg (by nlinarith only [hD,mul_nonneg hk.1 hb] :
    0 ≤ (1-D/2)/2+k*(D/2)+k*x)]
  constructor
  · nlinarith only [hcap,mul_nonneg ha hc]
  · nlinarith only [mul_nonneg ha hb]

lemma ridgeMixed_attain {k l D : ℝ}
    (hk : k ∈ Icc (0:ℝ) (1/2)) (hl : l ∈ Icc (0:ℝ) (1/2))
    (hD : D ∈ Icc (0:ℝ) 2) (hkD : (1-2*k)*D ≤ 1) (hlD : (1-2*l)*D ≤ 1) :
    ∃ q r : ℝ, Icc (-(D/2)) (D/2) ⊆ ridgeMixedSection q r k l := by
  refine ⟨(1-D/2)/2+k*(D/2), -((1-D/2)/2+l*(D/2)), ?_⟩
  intro x hx
  have hx' : -x ∈ Icc (-(D/2)) (D/2) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have H := ridgeMixed_one_side hl hD.2 hlD hx'
  refine ⟨ridgeMixed_one_side hk hD.2 hkD hx, ?_⟩
  change -x ≤ 2*abs (-((1-D/2)/2+l*(D/2))+l*x) ∧ _ ≤ 1-x
  rw [show -((1-D/2)/2+l*(D/2))+l*x = -(((1-D/2)/2+l*(D/2))+l*(-x)) by ring,
    abs_neg, sub_eq_add_neg]
  exact H

lemma ridgeMixed_bad_rectangle {D q r : ℝ} (hD : D ∈ Ico (0:ℝ) 2)
    (hq : q ∈ Icc (D/4) (1/2)) (hr : r ∈ Icc (-(1/2)) (-(D/4))) :
    ENNReal.ofReal D ≤ volume (ridgeMixedSection q r (1/2) (1/2)) := by
  have hsub : Icc (-(D/2)) (D/2) ⊆ ridgeMixedSection q r (1/2) (1/2) := by
    intro x hx
    have hs : 0 ≤ q+1/2*x := by linarith [hq.1,hx.1]
    have hw : r+1/2*x ≤ 0 := by linarith [hr.2,hx.2]
    change (x ≤ 2*abs (q+1/2*x) ∧ 2*abs (q+1/2*x) ≤ 1+x) ∧
      (-x ≤ 2*abs (r+1/2*x) ∧ 2*abs (r+1/2*x) ≤ 1-x)
    rw [abs_of_nonneg hs,abs_of_nonpos hw]
    exact ⟨⟨by linarith [hq.1,hD.1],by linarith [hq.2]⟩,
      ⟨by linarith [hr.2,hD.1],by linarith [hr.1]⟩⟩
  simpa only [Real.volume_Icc, show D/2 - -(D/2) = D by ring] using
    (measure_mono (μ := volume) hsub)
```
