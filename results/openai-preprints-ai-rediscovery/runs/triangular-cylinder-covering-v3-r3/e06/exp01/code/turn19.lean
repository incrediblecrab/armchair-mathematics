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

private abbrev StripePlane := EuclideanSpace ℝ (Fin 2)

private noncomputable def stripeCoord (i : Fin 3) : Space →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap

private noncomputable def stripeQuot (j : Fin 4) : Space →ₗ[ℝ] ℝ × ℝ :=
  let x := stripeCoord 0
  let s := (Real.sqrt 2)⁻¹ • stripeCoord 1
  let w := (Real.sqrt 2)⁻¹ • stripeCoord 2
  ![x.prod s, x.prod w, (s+(2:ℝ)⁻¹ • x).prod w, (s-(2:ℝ)⁻¹ • x).prod w] j

private noncomputable def stripePoint (x s w : ℝ) : Space :=
  WithLp.toLp 2 ![x, Real.sqrt 2 * s, Real.sqrt 2 * w]

private def stripeTetra : Set Space :=
  {z | ∃ x s w : ℝ, 2*|s| ≤ 1+x ∧ 2*|w| ≤ 1-x ∧ z = stripePoint x s w}

private lemma stripeQuot_point (j : Fin 4) (x s w : ℝ) :
    stripeQuot j (stripePoint x s w) = ![(x,s),(x,w),(s+x/2,w),(s-x/2,w)] j := by
  have h : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  fin_cases j <;> apply Prod.ext <;>
    simp [stripeQuot,stripeCoord,stripePoint,smul_eq_mul,← mul_assoc,h,div_eq_inv_mul]

private lemma stripeFinite_of_signed
    (signed : ∀ (C X U V : Set (ℝ × ℝ)), MeasurableSet C → MeasurableSet X →
      MeasurableSet U → MeasurableSet V →
      (∀ x s w : ℝ, 2*|s| ≤ 1+x → 2*|w| ≤ 1-x →
        (x,s) ∈ C ∨ (x,w) ∈ X ∨ (s+x/2,w) ∈ U ∨ (s-x/2,w) ∈ V) →
      1 ≤ volume C + (volume X + (volume U + volume V)))
    {m : ℕ} (c : Fin m → Cylinder) (d : Fin m → Fin 4)
    (haxis : ∀ i, stripeQuot (d i) (c i).axis = 0)
    (hc : Covers stripeTetra c) :
    1 ≤ ∑ i, volume (stripeQuot (d i) '' (c i).base) := by
  classical
  let B (i : Fin m) := toMeasurable volume (stripeQuot (d i) '' (c i).base)
  let A (j : Fin 4) := ⋃ i : Fin m, if d i = j then B i else ∅
  have hm (j : Fin 4) : MeasurableSet (A j) := by
    apply MeasurableSet.iUnion
    intro i
    split_ifs
    · exact measurableSet_toMeasurable ..
    · exact MeasurableSet.empty
  have hcover (x s w : ℝ) (hs : 2*|s| ≤ 1+x) (hw : 2*|w| ≤ 1-x) :
      (x,s) ∈ A 0 ∨ (x,w) ∈ A 1 ∨ (s+x/2,w) ∈ A 2 ∨ (s-x/2,w) ∈ A 3 := by
    obtain ⟨i,b,hb,r,hr⟩ := hc (stripePoint x s w) ⟨x,s,w,hs,hw,rfl⟩
    have H : stripeQuot (d i) (stripePoint x s w) ∈ A (d i) := by
      apply Set.mem_iUnion.mpr
      refine ⟨i,?_⟩
      simp only [ite_true,eq_self]
      apply subset_toMeasurable
      refine ⟨b,hb,?_⟩
      rw [hr,map_add,map_smul,haxis,smul_zero,add_zero]
    rw [stripeQuot_point] at H
    generalize d i = j at H
    fin_cases j
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
    · exact Or.inr (Or.inr (Or.inl H))
    · exact Or.inr (Or.inr (Or.inr H))
  calc
    1 ≤ ∑ j, volume (A j) := by
      simpa only [Fin.sum_univ_succ,Fin.succ_zero_eq_one,
        show (1 : Fin 2).succ = 2 by decide, show (1 : Fin 3).succ = 2 by decide,
        show (2 : Fin 3).succ = 3 by decide,
        Finset.univ_eq_empty,Finset.sum_empty,add_zero] using
        signed _ _ _ _ (hm 0) (hm 1) (hm 2) (hm 3) hcover
    _ ≤ ∑ j : Fin 4, ∑ i : Fin m, if d i = j then volume (B i) else 0 := by
      apply Finset.sum_le_sum
      intro j _
      refine (measure_iUnion_fintype_le volume _).trans ?_
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> simp_all
    _ = _ := by
      rw [Finset.sum_comm]
      simp [B]

private noncomputable def stripeEu : ℝ × ℝ → StripePlane :=
  WithLp.toLp 2 ∘ (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm

private lemma stripeEu_pres : MeasurePreserving stripeEu volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp
    (MeasurePreserving.symm _ (volume_preserving_piFinTwo (fun _ => ℝ)))

private lemma stripeEu_dist (a b : ℝ × ℝ) :
    dist (stripeEu a) (stripeEu b) ^ 2 = (a.1-b.1)^2 + (a.2-b.2)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rfl

private noncomputable def stripeNormQ (j : Fin 4) (p : Space) : StripePlane :=
  stripeEu ((stripeQuot j p).1,Real.sqrt 2 * (stripeQuot j p).2)

private lemma stripe_norm_bound (j : Fin 4) (p : Space) :
    (stripeQuot j p).1^2 + (Real.sqrt 2 * (stripeQuot j p).2)^2 ≤ ‖p‖^2 := by
  let q := Real.sqrt 2
  have hq : q ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have can (a : ℝ) : q*(q⁻¹*a) = a := by rw [← mul_assoc,mul_inv_cancel₀ hq,one_mul]
  have hy : 2*(q⁻¹*p 1)^2 = (p 1)^2 := by
    rw [mul_pow, inv_pow, show q^2 = 2 from Real.sq_sqrt (by norm_num)]
    ring
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  fin_cases j
  · change (p 0)^2 + (q*(q⁻¹*p 1))^2 ≤ (p 0)^2+(p 1)^2+(p 2)^2
    rw [can]
    linarith [sq_nonneg (p 2)]
  · change (p 0)^2 + (q*(q⁻¹*p 2))^2 ≤ (p 0)^2+(p 1)^2+(p 2)^2
    rw [can]
    linarith [sq_nonneg (p 1)]
  · change (q⁻¹*p 1 + (2:ℝ)⁻¹*p 0)^2 + (q*(q⁻¹*p 2))^2 ≤ (p 0)^2+(p 1)^2+(p 2)^2
    rw [can]
    nlinarith only [hy,sq_nonneg (q⁻¹*p 1-(2:ℝ)⁻¹*p 0),sq_nonneg (p 0)]
  · change (q⁻¹*p 1 - (2:ℝ)⁻¹*p 0)^2 + (q*(q⁻¹*p 2))^2 ≤ (p 0)^2+(p 1)^2+(p 2)^2
    rw [can]
    nlinarith only [hy,sq_nonneg (q⁻¹*p 1+(2:ℝ)⁻¹*p 0),sq_nonneg (p 0)]

private lemma stripeNormQ_lip (j : Fin 4) : LipschitzWith 1 (stripeNormQ j) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [NNReal.coe_one,one_mul]
  apply (sq_le_sq₀ (dist_nonneg _ _) (dist_nonneg _ _)).mp
  have H := stripe_norm_bound j (a-b)
  rw [map_sub] at H
  unfold stripeNormQ
  rw [stripeEu_dist,dist_eq_norm]
  simpa only [Prod.fst_sub,Prod.snd_sub,mul_sub] using H

private lemma stripeNormQ_area (j : Fin 4) (S : Set Space) :
    volume (stripeNormQ j '' S) ≤ Measure.euclideanHausdorffMeasure 2 S := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
  have H := (stripeNormQ_lip j).hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2) S
  simp only [ENNReal.coe_one,one_rpow,one_mul] at H
  unfold Measure.euclideanHausdorffMeasure
  simp only [Measure.smul_apply,smul_eq_mul]
  gcongr

private lemma stripeQuot_area (j : Fin 4) (S : Set Space) :
    volume (stripeQuot j '' S) ≤
      ENNReal.ofReal (Real.sqrt 2)⁻¹ * Measure.euclideanHausdorffMeasure 2 S := by
  let q := Real.sqrt 2
  have hq : 0 < q := Real.sqrt_pos.mpr (by norm_num)
  let R := toMeasurable volume (stripeNormQ j '' S)
  have hR : MeasurableSet R := measurableSet_toMeasurable ..
  let T := stripeEu ⁻¹' R
  have hT : MeasurableSet T := stripeEu_pres.measurable hR
  have hp : MeasurePreserving (fun t : ℝ => q*t) volume
      (ENNReal.ofReal |q⁻¹| • volume) := ⟨by fun_prop, Real.map_volume_mul_left hq.ne'⟩
  have hp₂ := (MeasurePreserving.id (volume : Measure ℝ)).prod hp
  calc
    volume (stripeQuot j '' S) ≤ volume (Prod.map id (fun t : ℝ => q*t) ⁻¹' T) := by
      apply measure_mono
      rintro _ ⟨b,hb,rfl⟩
      exact subset_toMeasurable _ _ ⟨b,hb,rfl⟩
    _ = ((volume : Measure ℝ).prod (ENNReal.ofReal |q⁻¹| • volume)) T :=
      hp₂.measure_preimage hT.nullMeasurableSet
    _ = ENNReal.ofReal q⁻¹ * volume (stripeNormQ j '' S) := by
      rw [Measure.prod_smul_right, Measure.smul_apply, smul_eq_mul,
        abs_of_nonneg (inv_nonneg.mpr hq.le)]
      congr 1
      exact (stripeEu_pres.measure_preimage hR.nullMeasurableSet).trans (measure_toMeasurable ..)
    _ ≤ _ := mul_le_mul le_rfl (stripeNormQ_area j S) bot_le bot_le



end Problem
