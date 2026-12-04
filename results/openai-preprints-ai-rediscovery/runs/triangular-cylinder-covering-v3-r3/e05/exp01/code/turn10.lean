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

noncomputable def sheetMap (a b c d : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  ((a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ).prod
   (c • LinearMap.fst ℝ ℝ ℝ + d • LinearMap.snd ℝ ℝ ℝ))

lemma sheet_preimage (a b c d p q : ℝ) (S : Set (ℝ × ℝ)) (hd : a*d-b*c ≠ 0) :
    volume ((fun z : ℝ × ℝ => (a*z.1+b*z.2+p,c*z.1+d*z.2+q)) ⁻¹' S) =
      ENNReal.ofReal |(a*d-b*c)⁻¹| * volume S := by
  have hdet : LinearMap.det (sheetMap a b c d) = a*d-b*c := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd, sheetMap,
      LinearEquiv.finTwoArrow]
  change volume ((sheetMap a b c d) ⁻¹' ((fun h => h+(p,q)) ⁻¹' S)) = _
  rw [Measure.addHaar_preimage_linearMap volume (by rwa [hdet]),
    hdet, measure_preimage_add_right]

lemma sheet_three_maps_bound {D A B E : Set (ℝ × ℝ)} {e f k l : ℝ}
    (he : |e| = 1) (hf : |f| = 1) (hj : f+e*k-l ≠ 0)
    (hcover : ∀ z ∈ D,
      let s := e*f*z.1-e*f/2*z.2-e*f/2
      let w := f*z.1+f/2*z.2-f/2
      (z.2,s) ∈ A ∨ (z.2,w) ∈ B ∨ (s-k*z.2,w-l*z.2) ∈ E) :
    volume D ≤ volume A + volume B + ENNReal.ofReal |(f+e*k-l)⁻¹| * volume E := by
  let S := (fun z : ℝ × ℝ => (0*z.1+1*z.2+0, e*f*z.1+(-e*f/2)*z.2+(-e*f/2))) ⁻¹' A
  let W := (fun z : ℝ × ℝ => (0*z.1+1*z.2+0, f*z.1+(f/2)*z.2+(-f/2))) ⁻¹' B
  let T := (fun z : ℝ × ℝ =>
    (e*f*z.1+(-e*f/2-k)*z.2+(-e*f/2), f*z.1+(f/2-l)*z.2+(-f/2))) ⁻¹' E
  have H : D ⊆ S ∪ W ∪ T := by
    intro z hz
    obtain h | h | h := hcover z hz
    · left; left
      change (_,_) ∈ A
      convert h using 2 <;> ring
    · left; right
      change (_,_) ∈ B
      convert h using 2 <;> ring
    · right
      change (_,_) ∈ E
      convert h using 2 <;> ring
  have h₁ : e ≠ 0 := by intro h; simp [h] at he
  have h₂ : f ≠ 0 := by intro h; simp [h] at hf
  have H₁ : volume S = volume A := by
    dsimp only [S]
    rw [sheet_preimage (hd := by simpa using mul_ne_zero h₁ h₂)]
    simp [abs_inv,abs_mul,he,hf]
  have H₂ : volume W = volume B := by
    dsimp only [W]
    rw [sheet_preimage (hd := by simpa using h₂)]
    simp [abs_inv,hf]
  have he2 : e^2 = 1 := by rw [← sq_abs,he]; norm_num
  have hdet : e*f*(f/2-l)-(-e*f/2-k)*f = e*f*(f+e*k-l) := by
    linear_combination -f*k*(he2)
  have H₃ : volume T = ENNReal.ofReal |(f+e*k-l)⁻¹| * volume E := by
    dsimp only [T]
    rw [sheet_preimage (hd := by rw [hdet]; exact mul_ne_zero (mul_ne_zero h₁ h₂) hj), hdet]
    simp [abs_inv,abs_mul,he,hf]
  calc
    volume D ≤ volume ((S ∪ W) ∪ T) := measure_mono H
    _ ≤ volume (S ∪ W) + volume T := measure_union_le _ _
    _ ≤ (volume S + volume W) + volume T := add_le_add_left (measure_union_le _ _) _
    _ = _ := by rw [H₁,H₂,H₃]

lemma sheet_best_signs (k l : ℝ) :
    ∃ e f : ℝ, |e| = 1 ∧ |f| = 1 ∧ |f+e*k-l| = 1+|k|+|l| := by
  rcases le_total 0 k with hk | hk <;> rcases le_total 0 l with hl | hl
  · exact ⟨-1,-1,by norm_num,by norm_num,by
      rw [abs_of_nonneg hk,abs_of_nonneg hl,abs_of_nonpos (by linarith : -1+(-1)*k-l ≤ 0)]
      ring⟩
  · exact ⟨1,1,by norm_num,by norm_num,by
      rw [abs_of_nonneg hk,abs_of_nonpos hl,abs_of_nonneg (by linarith : 0 ≤ 1+1*k-l)]
      ring⟩
  · exact ⟨1,-1,by norm_num,by norm_num,by
      rw [abs_of_nonpos hk,abs_of_nonneg hl,abs_of_nonpos (by linarith : -1+1*k-l ≤ 0)]
      ring⟩
  · exact ⟨-1,1,by norm_num,by norm_num,by
      rw [abs_of_nonpos hk,abs_of_nonpos hl,abs_of_nonneg (by linarith : 0 ≤ 1+(-1)*k-l)]
      ring⟩

noncomputable def sheetDomain : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ioc (0 : ℝ) 1 ∧ z.2 ∈ Icc (z.1-1) (1-z.1)}

lemma sheetDomain_measurable : MeasurableSet sheetDomain := by
  change MeasurableSet
    (((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Ioc 0 1) ∩
      ({z : ℝ × ℝ | z.1-1 ≤ z.2} ∩ {z : ℝ × ℝ | z.2 ≤ 1-z.1}))
  exact (measurable_fst measurableSet_Ioc).inter
    ((measurableSet_le (by fun_prop) measurable_snd).inter
     (measurableSet_le measurable_snd (by fun_prop)))

open scoped Interval in
lemma sheetDomain_volume : volume sheetDomain = 1 := by
  classical
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply sheetDomain_measurable]
  have hsec (t : ℝ) : volume (Prod.mk t ⁻¹' sheetDomain) =
      (Ioc (0:ℝ) 1).indicator (fun y => ENNReal.ofReal (2-2*y)) t := by
    by_cases h : t ∈ Ioc (0:ℝ) 1
    · have hset : Prod.mk t ⁻¹' sheetDomain = Icc (t-1) (1-t) := by
        ext x
        change (t ∈ Ioc (0:ℝ) 1 ∧ x ∈ Icc (t-1) (1-t)) ↔ _
        exact and_iff_right h
      rw [hset,Real.volume_Icc,Set.indicator_of_mem h]
      congr 1
      ring
    · have hset : Prod.mk t ⁻¹' sheetDomain = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact h hx.1
      simp [hset,h]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ioc]
  have hlin : IntervalIntegrable (fun t : ℝ => 2-2*t) volume 0 1 :=
    (show Continuous (fun t : ℝ => 2-2*t) by fun_prop).intervalIntegrable _ _
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun t : ℝ => 2-2*t) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
      with t ht
    change 0 ≤ 2-2*t
    linarith [ht.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hlin.1 hpos,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have he : (∫ t : ℝ in 0..1, 2-2*t) = 1 := by
    have hc : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have hm : IntervalIntegrable (fun t : ℝ => 2*t) volume 0 1 :=
      (show Continuous (fun t : ℝ => 2*t) by fun_prop).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hc hm,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id]
    norm_num
  simp [he]

lemma opposite_edge_third_cylinder {A B E : Set (ℝ × ℝ)} (k l : ℝ)
    (cover : ∀ x s w : ℝ, |s| ≤ (1+x)/2 → |w| ≤ (1-x)/2 →
      (x,s) ∈ A ∨ (x,w) ∈ B ∨ (s-k*x,w-l*x) ∈ E) :
    1 ≤ volume A + volume B + ENNReal.ofReal (1+|k|+|l|)⁻¹ * volume E := by
  obtain ⟨e,f,he,hf,H⟩ := sheet_best_signs k l
  have hn : f+e*k-l ≠ 0 := by
    intro h
    rw [h,abs_zero] at H
    linarith [abs_nonneg k, abs_nonneg l]
  rw [← sheetDomain_volume, ← H, ← abs_inv]
  apply sheet_three_maps_bound he hf hn
  intro z hz
  obtain ⟨⟨ht,_⟩,hx,hy⟩ := hz
  apply cover
  · rw [show e*f*z.1-e*f/2*z.2-e*f/2 = e*f*(z.1-(1+z.2)/2) by ring,
      abs_mul,abs_mul,he,hf,one_mul,one_mul,abs_le]
    constructor <;> linarith
  · rw [show f*z.1+f/2*z.2-f/2 = f*(z.1-(1-z.2)/2) by ring,
      abs_mul,hf,one_mul,abs_le]
    constructor <;> linarith



end Problem
