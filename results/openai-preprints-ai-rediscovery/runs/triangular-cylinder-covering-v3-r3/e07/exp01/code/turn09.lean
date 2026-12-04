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

abbrev RidgeE2 := EuclideanSpace ℝ (Fin 2)

def ridgePairE (p : ℝ × ℝ) : RidgeE2 :=
  WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)

lemma ridgePairE_preserving :
    MeasurePreserving ridgePairE volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

lemma ridgePairE_zero (p : ℝ × ℝ) : ridgePairE p 0 = p.1 := by rfl
lemma ridgePairE_one (p : ℝ × ℝ) : ridgePairE p 1 = p.2 := by rfl

lemma ridgePlane_rescale {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    volume ((fun p : ℝ × ℝ => (a*p.1,b*p.2)) ⁻¹' E) =
      (ENNReal.ofReal |b⁻¹| * ENNReal.ofReal |a⁻¹|) * volume E := by
  let f := fun t : ℝ => volume ((Prod.mk t) ⁻¹' E)
  have hf : Measurable f := measurable_measure_prodMk_left hE
  have hm : Measurable (fun p : ℝ × ℝ => (a*p.1,b*p.2)) := by fun_prop
  change ((volume : Measure ℝ).prod volume) _ = _ * ((volume : Measure ℝ).prod volume) E
  rw [Measure.prod_apply (hm hE), Measure.prod_apply hE]
  calc
    _ = ∫⁻ t : ℝ, ENNReal.ofReal |b⁻¹| * f (a*t) := by
      apply lintegral_congr
      intro t
      exact Real.volume_preimage_mul_left hb ((Prod.mk (a*t)) ⁻¹' E)
    _ = ENNReal.ofReal |b⁻¹| * ∫⁻ t : ℝ, f (a*t) := by
      have h : Measurable (fun t : ℝ => f (a*t)) :=
        hf.comp (by fun_prop : Measurable (fun t : ℝ => a*t))
      exact lintegral_const_mul _ h
    _ = _ := by
      rw [← lintegral_map hf (by fun_prop : Measurable (fun t : ℝ => a*t)),
        Real.map_volume_mul_left ha, lintegral_smul_measure]
      simp only [smul_eq_mul, mul_assoc, f]

lemma ridgeIsometry_area (F : RidgeE2 → Space)
    (hF : Isometry F) (E : Set RidgeE2) :
    Measure.euclideanHausdorffMeasure 2 (F '' E) = volume E := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
  unfold Measure.euclideanHausdorffMeasure
  simp only [smul_apply]
  rw [hF.hausdorffMeasure_image (Or.inl (by positivity)) E]

lemma ridgeFrame_base_cost {F : RidgeE2 → Space} (hF : Isometry F)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {B : Set Space} (hB : MeasurableSet B) :
    volume ((fun p : ℝ × ℝ => F (ridgePairE (a*p.1,b*p.2))) ⁻¹' B) ≤
      (ENNReal.ofReal |b⁻¹| * ENNReal.ofReal |a⁻¹|) *
        Measure.euclideanHausdorffMeasure 2 B := by
  have hFB : MeasurableSet (F ⁻¹' B) := hF.continuous.measurable hB
  change volume ((fun p : ℝ × ℝ => (a*p.1,b*p.2)) ⁻¹' (ridgePairE ⁻¹' (F ⁻¹' B))) ≤ _
  rw [ridgePlane_rescale ha hb (ridgePairE_preserving.measurable hFB),
    ← Measure.map_apply ridgePairE_preserving.measurable hFB, ridgePairE_preserving.map_eq,
    ← ridgeIsometry_area F hF (F ⁻¹' B)]
  exact mul_le_mul_right (measure_mono (Set.image_preimage_subset F B)) _

def ridgeV (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]

def ridgeFrameS (a b : ℝ) (z : RidgeE2) : Space := ridgeV (a*z 0) (b*z 0) (z 1)

def ridgeFrameW (a b : ℝ) (z : RidgeE2) : Space := ridgeV (a*z 1) (z 0) (b*z 1)

def ridgeFrameXY (z : RidgeE2) : Space := ridgeV (z 0) (z 1) 0

lemma ridgeFrameS_isometry (a b : ℝ) (h : a^2+b^2=1) :
    Isometry (ridgeFrameS a b) := by
  apply Isometry.of_dist_eq
  intro z y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp [Fin.sum_univ_succ, ridgeFrameS, ridgeV, Real.dist_eq, sq_abs]
  linear_combination (z 0-y 0)^2 * h

lemma ridgeFrameW_isometry (a b : ℝ) (h : a^2+b^2=1) :
    Isometry (ridgeFrameW a b) := by
  apply Isometry.of_dist_eq
  intro z y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp [Fin.sum_univ_succ, ridgeFrameW, ridgeV, Real.dist_eq, sq_abs]
  linear_combination (z 1-y 1)^2 * h

lemma ridgeFrameXY_isometry : Isometry ridgeFrameXY := by
  apply Isometry.of_dist_eq
  intro z y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  simp [ridgeFrameXY, ridgeV, Fin.sum_univ_succ, Real.dist_eq, sq_abs]

lemma ridgeV_inner (x y z X Y Z : ℝ) :
    inner ℝ (ridgeV x y z) (ridgeV X Y Z) = x*X+y*Y+z*Z := by
  simp [ridgeV, PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
  ring

lemma ridgeProjection_axis (c : Cylinder) {y : Space}
    (hy : inner ℝ c.axis y = 0) (t : ℝ) :
    projection c.axis (y + t • c.axis) = y := by
  simp [projection, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    c.unit_axis, hy]

lemma ridgeBase_representative (c : Cylinder) {v y z : Space} {r : ℝ}
    (hr : r ≠ 0) (hu : c.axis = r • v)
    (hy : inner ℝ v y = 0) (hz : ∃ t : ℝ, z = y + t • v)
    (hc : z ∈ c.carrier) : y ∈ c.base := by
  have hy' : inner ℝ c.axis y = 0 := by rw [hu, real_inner_smul_left, hy, mul_zero]
  obtain ⟨t,ht⟩ := hz
  have ht' : z = y + (t/r) • c.axis := by
    rw [hu, smul_smul, div_mul_cancel₀ _ hr, ← ht]
  obtain ⟨b,hb,q,hq⟩ := hc
  have he : projection c.axis z = y := by rw [ht', ridgeProjection_axis c hy']
  have he' : projection c.axis z = b := by rw [hq, ridgeProjection_axis c (c.perpendicular b hb)]
  rwa [← he, he']



end Problem
