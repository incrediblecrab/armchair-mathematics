import Mathlib

open Set MeasureTheory

namespace Problem

abbrev Space := EuclideanSpace ℝ (Fin 3)

def IsConvexBody (K : Set Space) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def projection (u z : Space) : Space := z - (inner ℝ u z) • u

noncomputable def area (B : Set Space) : ℝ := (Measure.euclideanHausdorffMeasure 2 B).toReal

noncomputable def shadowArea (K : Set Space) (u : Space) : ℝ := area (projection u '' K)

noncomputable def minShadowArea (K : Set Space) : ℝ :=
  sInf {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea K u}

structure Cylinder where
  axis : Space
  base : Set Space
  unit_axis : ‖axis‖ = 1
  perpendicular : ∀ z ∈ base, inner ℝ axis z = 0
  measurable : MeasurableSet base
  finite_area : Measure.euclideanHausdorffMeasure 2 base ≠ ⊤

def Cylinder.carrier (c : Cylinder) : Set Space :=
  {z | ∃ b ∈ c.base, ∃ r : ℝ, z = b + r • c.axis}

def Covers (K : Set Space) {m : ℕ} (c : Fin m → Cylinder) : Prop :=
  ∀ z ∈ K, ∃ i : Fin m, z ∈ (c i).carrier

noncomputable def totalArea {m : ℕ} (c : Fin m → Cylinder) : ℝ :=
  ∑ i : Fin m, area (c i).base

def P : Prop :=
  ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
    Covers K c → minShadowArea K / 2 ≤ totalArea c


-- from e01/library/l00
open Set Filter MeasureTheory Real intervalIntegral in
lemma crossing_section_profile_integral (miss : ℝ → ENNReal)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1/2))
    (hprofile : ∀ s ∈ Icc (1/2-r) (1/2+r),
      ENNReal.ofReal (r^2 - (s-1/2)^2) ≤ miss s) :
    ENNReal.ofReal (4/3 * r^3) ≤ ∫⁻ s in Ioc (1/2-r) (1/2+r), miss s := by
  let a : ℝ := 1/2-r
  let b : ℝ := 1/2+r
  have hab : a ≤ b := by dsimp only [a,b]; linarith [hr.1]
  have hi : IntervalIntegrable (fun s : ℝ => r^2 - (s-1/2)^2) volume a b :=
    (show Continuous (fun s : ℝ => r^2 - (s-1/2)^2) by fun_prop).intervalIntegrable a b
  have hval : (∫ s in a..b, r^2 - (s-1/2)^2) = 4/3*r^3 := by
    have hi₀ : IntervalIntegrable (fun _ : ℝ => r^2-1/4) volume a b :=
      continuous_const.intervalIntegrable a b
    have hi₁ : IntervalIntegrable (fun s : ℝ => s) volume a b :=
      continuous_id.intervalIntegrable a b
    have hi₂ : IntervalIntegrable (fun s : ℝ => s^2) volume a b :=
      (show Continuous (fun s : ℝ => s^2) by fun_prop).intervalIntegrable a b
    have hi₃ : IntervalIntegrable (fun s : ℝ => s-s^2) volume a b := hi₁.sub hi₂
    calc
      _ = ∫ s in a..b, (r^2-1/4) + (s-s^2) := by
        apply intervalIntegral.integral_congr
        intro s _
        ring
      _ = 4/3*r^3 := by
        rw [intervalIntegral.integral_add hi₀ hi₃, intervalIntegral.integral_sub hi₁ hi₂,
          intervalIntegral.integral_const, integral_id, integral_pow]
        simp only [smul_eq_mul, a, b]
        ring
  have hmem : ∀ᵐ s ∂(volume.restrict (Ioc a b)), s ∈ Ioc a b :=
    ae_restrict_mem measurableSet_Ioc
  have hpos : ∀ᵐ s ∂(volume.restrict (Ioc a b)), 0 ≤ r^2 - (s-1/2)^2 := by
    filter_upwards [hmem] with s hs
    change 1/2-r < s ∧ s ≤ 1/2+r at hs
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr hs.2)]
  have hion : IntegrableOn (fun s : ℝ => r^2 - (s-1/2)^2) (Ioc a b) volume := by
    first | exact hi.1 | exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi
  change ENNReal.ofReal (4/3 * r^3) ≤ ∫⁻ s in Ioc a b, miss s
  rw [← hval, intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal hion hpos]
  apply lintegral_mono_ae
  filter_upwards [hmem] with s hs
  exact hprofile s ⟨hs.1.le, hs.2⟩

-- from e03/library/l00
open Set
open scoped BigOperators

private lemma fan_hybrid {a b : Fin 4 → ℝ} (ha : ∀ i, a i ≤ 1/2)
    (hb : ∀ i, b i ≤ 1/2) (hs : ∑ i, a i = 1) (I : Finset (Fin 4))
    {i j : Fin 4} (hij : i ≠ j) :
    ∑ k ∈ I, (b k-a k) ≤
      (if i ∈ I then b i else a i) + (if j ∈ I then b j else a j) := by
  classical
  let m := fun k : Fin 4 => if k ∈ I then b k else a k
  have hm (k : Fin 4) : m k ≤ 1/2 := by
    dsimp [m]
    split <;> first | exact ha k | exact hb k
  have he : ∑ k, m k = 1 + ∑ k ∈ I, (b k-a k) := by
    calc
      _ = ∑ k : Fin 4, (a k + if k ∈ I then b k-a k else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : k ∈ I <;> simp [m,h]
      _ = _ := by
        rw [Finset.sum_add_distrib, hs, ← Finset.sum_filter]
        simp
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
    (f := m) (g := fun k =>
      (if k=i then m i-1/2 else 0) + (if k=j then m j-1/2 else 0) + 1/2) (by
      intro k _
      by_cases hki : k=i
      · subst k
        simp [hij]
      · by_cases hkj : k=j
        · subst k
          simp [Ne.symm hij]
        · simpa [hki,hkj] using hm k)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  change _ ≤ m i + m j
  linarith only [he,H]

private lemma fan_travel {a b p : Fin 4 → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (I : Finset (Fin 4)) :
    let r := ∑ k ∈ I, p k
    ∃ i, 0 < p i ∧ ∃ e ≥ 0, (if i ∈ I then b i else a i) ≤ e ∧
      ∀ k, p k*e ≤ (1-r)*a k + r*b k := by
  classical
  let r := ∑ k ∈ I, p k
  let v := fun k : Fin 4 => (1-r)*a k + r*b k
  change ∃ i, 0 < p i ∧ ∃ e ≥ 0, _ ≤ e ∧ ∀ k, p k*e ≤ v k
  have sub (J : Finset (Fin 4)) : ∑ k ∈ J, p k ≤ 1 := by
    rw [← hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (by
      intro k _ _
      exact hp k)
  have hr₀ : 0 ≤ r := Finset.sum_nonneg (by intro k _; exact hp k)
  have hr₁ : r ≤ 1 := sub I
  have hv (k : Fin 4) : 0 ≤ v k :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hr₁) (ha k)) (mul_nonneg hr₀ (hb k))
  let T := Finset.univ.filter (fun k : Fin 4 => 0 < p k)
  have hT : T.Nonempty := by
    by_contra hn
    have hz (k : Fin 4) : p k = 0 := by
      by_contra hnz
      exact hn ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (hp k) (Ne.symm hnz)⟩⟩
    simp [hz] at hs
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image T (fun k => v k / p k) hT
  have hpi : 0 < p i := (Finset.mem_filter.mp hi).2
  refine ⟨i,hpi,v i/p i,div_nonneg (hv i) hpi.le,?_,?_⟩
  · apply (le_div_iff₀ hpi).mpr
    change _ ≤ (1-r)*a i + r*b i
    by_cases h : i ∈ I
    · simp only [h,ite_true]
      have hpr : p i ≤ r := Finset.single_le_sum (fun k _ => hp k) h
      nlinarith only [mul_nonneg (sub_nonneg.mpr hpr) (hb i),
        mul_nonneg (sub_nonneg.mpr hr₁) (ha i)]
    · simp only [h,ite_false]
      have hpr := sub (insert i I)
      rw [Finset.sum_insert h] at hpr
      change p i+r ≤ 1 at hpr
      nlinarith only [mul_nonneg (show 0 ≤ 1-r-p i by linarith) (ha i),
        mul_nonneg hr₀ (hb i)]
  · intro k
    by_cases hk : 0 < p k
    · have hkt : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩
      simpa only [mul_comm (p k)] using (le_div_iff₀ hk).mp (hmin k hkt)
    · rw [le_antisymm (le_of_not_gt hk) (hp k), zero_mul]
      exact hv k

lemma fan_medial_fiber {a b p q : Fin 4 → ℝ}
    (ha : ∀ i, a i ∈ Icc (0 : ℝ) (1/2)) (hb : ∀ i, b i ∈ Icc (0 : ℝ) (1/2))
    (hsa : ∑ i, a i = 1) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1) (hd : ∀ i, p i*q i = 0)
    (c : ℝ) :
    ∃ r ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, ∃ e ≥ 0, ∃ f ≥ 0,
      (∀ k, 0 ≤ (1-r)*a k+r*b k-e*(p k-q k)) ∧
      (∀ k, 0 ≤ (1-s)*a k+s*b k+f*(p k-q k)) ∧
      ∑ k, max (b k-a k+c*(p k-q k)) 0 ≤ e+f+(r-s)*c := by
  classical
  let w := fun k => b k-a k+c*(p k-q k)
  let I := Finset.univ.filter (fun k => 0 < w k)
  let r := ∑ k ∈ I, p k
  let s := ∑ k ∈ I, q k
  have unitSum {g : Fin 4 → ℝ} (hg : ∀ i, 0 ≤ g i) (hsg : ∑ i, g i = 1) :
      ∑ k ∈ I, g k ∈ Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg (by intro k _; exact hg k),?_⟩
    rw [← hsg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (by
      intro k _ _
      exact hg k)
  obtain ⟨i,hi,e,he,hei,hep⟩ := fan_travel (fun k => (ha k).1) (fun k => (hb k).1) hp hsp I
  obtain ⟨j,hj,f,hf,hfj,hfq⟩ := fan_travel (fun k => (ha k).1) (fun k => (hb k).1) hq hsq I
  have hij : i ≠ j := by
    rintro rfl
    exact (mul_pos hi hj).ne' (hd i)
  have H := fan_hybrid (fun k => (ha k).2) (fun k => (hb k).2) hsa I hij
  refine ⟨r,unitSum hp hsp,s,unitSum hq hsq,e,he,f,hf,?_,?_,?_⟩
  · intro k
    have h : p k*e ≤ (1-r)*a k+r*b k := hep k
    nlinarith only [h,mul_nonneg he (hq k)]
  · intro k
    have h : q k*f ≤ (1-s)*a k+s*b k := hfq k
    nlinarith only [h,mul_nonneg hf (hp k)]
  · have hmax : ∑ k, max (w k) 0 = ∑ k ∈ I, w k := by
      dsimp [I]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : 0 < w k
      · simp only [h, ite_true, max_eq_left h.le]
      · simp only [h, ite_false, max_eq_right (le_of_not_gt h)]
    change ∑ k, max (w k) 0 ≤ _
    rw [hmax]
    dsimp only [w]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib (f := p) (g := q)]
    change _ + c*(r-s) ≤ _
    linarith only [H,hei,hfj]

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



end Problem
