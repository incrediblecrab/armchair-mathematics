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

abbrev SheetPlane := EuclideanSpace ℝ (Fin 2)

noncomputable def sheetVec (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]
noncomputable def sheetU (e f : ℝ) := sheetVec 0 (e*Real.sqrt 2) (f*Real.sqrt 2)
noncomputable def sheetV (e f : ℝ) := sheetVec 1 (-e*Real.sqrt 2/2) (f*Real.sqrt 2/2)
noncomputable def sheetO (e f : ℝ) := sheetVec 0 (-e*Real.sqrt 2/2) (-f*Real.sqrt 2/2)

noncomputable def sheetTet : Set Space :=
  {z | |z 1| ≤ Real.sqrt 2*((1+z 0)/2) ∧ |z 2| ≤ Real.sqrt 2*((1-z 0)/2)}

noncomputable def sheetDomain : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (z.1-1) (1-z.1)}

noncomputable def sheetPoint (e f : ℝ) (p : ℝ × ℝ) : Space :=
  p.1 • sheetU e f + p.2 • sheetV e f + sheetO e f

noncomputable def sheetJac (u : Space) (e f : ℝ) : ℝ :=
  e*f*(2*u 0)+f*(Real.sqrt 2*u 1)-e*(Real.sqrt 2*u 2)

lemma sheetDomain_measurable : MeasurableSet sheetDomain := by
  change MeasurableSet
    (((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Icc 0 1) ∩
      ({z : ℝ × ℝ | z.1-1 ≤ z.2} ∩ {z : ℝ × ℝ | z.2 ≤ 1-z.1}))
  exact (measurable_fst measurableSet_Icc).inter
    ((measurableSet_le (by fun_prop) measurable_snd).inter
     (measurableSet_le measurable_snd (by fun_prop)))

open scoped Interval in
lemma sheetDomain_volume : volume sheetDomain = 1 := by
  classical
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply sheetDomain_measurable]
  have hsec (t : ℝ) : volume (Prod.mk t ⁻¹' sheetDomain) =
      (Icc (0:ℝ) 1).indicator (fun y => ENNReal.ofReal (2-2*y)) t := by
    by_cases h : t ∈ Icc (0:ℝ) 1
    · have hset : Prod.mk t ⁻¹' sheetDomain = Icc (t-1) (1-t) := by
        ext x
        change (t ∈ Icc (0:ℝ) 1 ∧ x ∈ Icc (t-1) (1-t)) ↔ _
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
  rw [lintegral_indicator measurableSet_Icc,
    ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := 1))]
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

lemma sheetPoint_mem {e f : ℝ} (he : |e| = 1) (hf : |f| = 1)
    {p : ℝ × ℝ} (hp : p ∈ sheetDomain) : sheetPoint e f p ∈ sheetTet := by
  obtain ⟨⟨ht,_⟩,hx,hy⟩ := hp
  have hs : |p.1-(1+p.2)/2| ≤ (1+p.2)/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hw : |p.1-(1-p.2)/2| ≤ (1-p.2)/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  let r := Real.sqrt 2
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  change |p.1*(e*r)+p.2*(-e*r/2)+(-e*r/2)| ≤ r*((1+(p.1*0+p.2*1+0))/2) ∧
    |p.1*(f*r)+p.2*(f*r/2)+(-f*r/2)| ≤ r*((1-(p.1*0+p.2*1+0))/2)
  simp only [mul_zero,mul_one,zero_add,add_zero]
  rw [show p.1*(e*r)+p.2*(-e*r/2)+(-e*r/2) = (e*r)*(p.1-(1+p.2)/2) by ring,
    show p.1*(f*r)+p.2*(f*r/2)+(-f*r/2) = (f*r)*(p.1-(1-p.2)/2) by ring]
  simp only [abs_mul,he,hf,abs_of_nonneg hr,one_mul]
  exact ⟨mul_le_mul_of_nonneg_left hs hr,mul_le_mul_of_nonneg_left hw hr⟩

lemma sheet_gram_area {U V O : Space} {a b d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    (hu : inner ℝ U U = a^2) (hv : inner ℝ V V = b^2+d^2)
    (huv : inner ℝ U V = a*b)
    {S : Set (ℝ × ℝ)} {C : Set Space} (hC : MeasurableSet C)
    (hSC : ∀ p ∈ S, p.1 • U + p.2 • V + O ∈ C) :
    ENNReal.ofReal |a*d| * volume S ≤ Measure.euclideanHausdorffMeasure 2 C := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    ((a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ).prod
      (d • LinearMap.snd ℝ ℝ ℝ))
  have hdet : LinearMap.det L = a*d := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd, L, LinearEquiv.finTwoArrow]
  let F : ℝ × ℝ → Space := fun p => ((p.1-b*(p.2/d))/a) • U + (p.2/d) • V + O
  let p : SheetPlane → ℝ × ℝ := fun z => (z 0, z 1)
  have hp : MeasurePreserving p volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hFC : MeasurableSet (F ⁻¹' C) := by
    apply MeasurableSet.preimage hC
    dsimp [F]
    fun_prop
  have hvu : inner ℝ V U = a*b := by rwa [real_inner_comm]
  have hG : Isometry (F ∘ p) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    let r := x 0 - y 0
    let s := x 1 - y 1
    let m := (r-b*(s/d))/a
    let n := s/d
    have hsub : (F ∘ p) x - (F ∘ p) y = m • U + n • V := by
      have h₁ : m = (x 0-b*(x 1/d))/a - (y 0-b*(y 1/d))/a := by dsimp [m,r,s]; ring
      have h₂ : n = x 1/d-y 1/d := by dsimp [n,s]; ring
      rw [h₁,h₂,sub_smul,sub_smul]
      dsimp [F,p]
      abel
    have hs : ‖(F ∘ p) x - (F ∘ p) y‖^2 = ‖x-y‖^2 := by
      rw [hsub,← real_inner_self_eq_norm_sq (m • U+n • V),
        EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        hu,hv,huv,hvu,PiLp.sub_apply]
      change _ = r^2+s^2
      dsimp only [m,n]
      field_simp <;> ring
    nlinarith [norm_nonneg ((F ∘ p) x - (F ∘ p) y),norm_nonneg (x-y)]
  have himg : L '' S ⊆ F ⁻¹' C := by
    rintro z ⟨⟨x,y⟩,h,rfl⟩
    change ((a*x+b*y-b*(d*y/d))/a) • U + (d*y/d) • V + O ∈ C
    rw [show d*y/d = y by field_simp,show (a*x+b*y-b*y)/a = x by field_simp; ring]
    exact hSC (x,y) h
  calc
    ENNReal.ofReal |a*d| * volume S = volume (L '' S) := by
      simpa only [hdet] using (Measure.addHaar_image_linearMap volume L S).symm
    _ ≤ volume (F ⁻¹' C) := measure_mono himg
    _ = volume (p ⁻¹' (F ⁻¹' C)) := (hp.measure_preimage hFC.nullMeasurableSet).symm
    _ = Measure.euclideanHausdorffMeasure 2 ((F ∘ p) '' (p ⁻¹' (F ⁻¹' C))) := by
      rw [hG.euclideanHausdorffMeasure_image,EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    _ ≤ _ := measure_mono (by rintro _ ⟨z,h,rfl⟩; exact h)

lemma sheet_jac_area {U V O : Space} {J : ℝ} (hJ : 0 < J)
    (hgram : inner ℝ U U * inner ℝ V V - (inner ℝ U V)^2 = J^2)
    {S : Set (ℝ × ℝ)} {C : Set Space} (hC : MeasurableSet C)
    (hSC : ∀ p ∈ S, p.1 • U + p.2 • V + O ∈ C) :
    ENNReal.ofReal J * volume S ≤ Measure.euclideanHausdorffMeasure 2 C := by
  have hUn : U ≠ 0 := by
    rintro rfl
    simp at hgram
    nlinarith
  have ha := norm_ne_zero_iff.mpr hUn
  have he := real_inner_self_eq_norm_sq U
  have haJ : ‖U‖ * (J / ‖U‖) = J := by field_simp
  have H := sheet_gram_area (a := ‖U‖) (b := inner ℝ U V / ‖U‖) (d := J / ‖U‖)
    ha (div_ne_zero hJ.ne' ha) he (by
      field_simp
      nlinarith only [hgram,he ▸ hgram]) (by field_simp) hC hSC
  rwa [haJ,abs_of_pos hJ] at H

lemma sheet_proj_affine (u U V O : Space) (t x : ℝ) :
    projection u (t • U + x • V + O) =
      t • projection u U + x • projection u V + projection u O := by
  simp only [projection,inner_add_right,real_inner_smul_right,smul_sub,add_smul,mul_smul]
  abel

lemma sheet_carrier_projection (c : Cylinder) {z : Space} (hz : z ∈ c.carrier) :
    projection c.axis z ∈ c.base := by
  obtain ⟨b,hb,r,rfl⟩ := hz
  simpa [projection,inner_add_right,real_inner_smul_right,c.perpendicular b hb,
    real_inner_self_eq_norm_sq,c.unit_axis] using hb

lemma sheet_inner_coords (v w : Space) :
    inner ℝ v w = v 0*w 0 + v 1*w 1 + v 2*w 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]
  <;> ring

lemma sheet_inner_projected {u : Space} (hu : ‖u‖ = 1) (v w : Space) :
    inner ℝ (projection u v) (projection u w) =
      inner ℝ v w - inner ℝ u v * inner ℝ u w := by
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  rw [projection,projection]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,huu]
  rw [real_inner_comm v u]
  ring

lemma sheet_projected_gram {u : Space} (hu : ‖u‖ = 1) (v w : Space) :
    inner ℝ (projection u v) (projection u v) * inner ℝ (projection u w) (projection u w) -
        (inner ℝ (projection u v) (projection u w))^2 =
    (u 0*(v 1*w 2-v 2*w 1) + u 1*(v 2*w 0-v 0*w 2) +
      u 2*(v 0*w 1-v 1*w 0))^2 := by
  have hn := real_inner_self_eq_norm_sq u
  rw [hu,sheet_inner_coords] at hn
  simp only [sheet_inner_projected hu,sheet_inner_coords]
  linear_combination
    -((v 0*v 0+v 1*v 1+v 2*v 2)*(w 0*w 0+w 1*w 1+w 2*w 2)-
      (v 0*w 0+v 1*w 1+v 2*w 2)^2)*hn

lemma sheet_jac_formula {u : Space} (hu : ‖u‖ = 1) (e f : ℝ) :
    let U := projection u (sheetU e f)
    let V := projection u (sheetV e f)
    inner ℝ U U * inner ℝ V V - (inner ℝ U V)^2 = (sheetJac u e f)^2 := by
  dsimp only
  rw [sheet_projected_gram hu]
  congr 1
  change u 0*(e*Real.sqrt 2*(f*Real.sqrt 2/2)-f*Real.sqrt 2*(-e*Real.sqrt 2/2))+
    u 1*(f*Real.sqrt 2*1-0*(f*Real.sqrt 2/2))+
    u 2*(0*(-e*Real.sqrt 2/2)-e*Real.sqrt 2*1) =
    e*f*(2*u 0)+f*(Real.sqrt 2*u 1)-e*(Real.sqrt 2*u 2)
  linear_combination (u 0*e*f) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

lemma sheet_sign_square (a b c : ℝ) :
    ∃ e f : ℝ, |e| = 1 ∧ |f| = 1 ∧ a^2+b^2+c^2 ≤ (e*f*a+f*b-e*c)^2 := by
  by_contra! h
  have h₁ := h 1 1 (by norm_num) (by norm_num)
  have h₂ := h 1 (-1) (by norm_num) (by norm_num)
  have h₃ := h (-1) 1 (by norm_num) (by norm_num)
  have h₄ := h (-1) (-1) (by norm_num) (by norm_num)
  nlinarith only [h₁,h₂,h₃,h₄]

lemma sheet_good_direction {u : Space} (hu : ‖u‖ = 1) :
    ∃ e f : ℝ, |e| = 1 ∧ |f| = 1 ∧ 2 ≤ (sheetJac u e f)^2 := by
  obtain ⟨e,f,he,hf,H⟩ := sheet_sign_square (2*u 0) (Real.sqrt 2*u 1) (Real.sqrt 2*u 2)
  refine ⟨e,f,he,hf,le_trans ?_ H⟩
  have hn := real_inner_self_eq_norm_sq u
  rw [hu,sheet_inner_coords] at hn
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith only [hn,sq_nonneg (u 0)]

lemma sheet_edge_jac {u : Space} (hu : ‖u‖ = 1)
    (hx : u 0 = 0) (hyz : u 1 = 0 ∨ u 2 = 0) {e f : ℝ}
    (he : |e| = 1) (hf : |f| = 1) : 2 ≤ (sheetJac u e f)^2 := by
  have hn := real_inner_self_eq_norm_sq u
  rw [hu,sheet_inner_coords] at hn
  have he2 : e^2 = 1 := by rw [← sq_abs,he]; norm_num
  have hf2 : f^2 = 1 := by rw [← sq_abs,hf]; norm_num
  obtain h | h := hyz
  · have h₂ : (u 2)^2 = 1 := by rw [hx,h] at hn; nlinarith only [hn]
    simp only [sheetJac,hx,h,mul_zero,add_zero,zero_sub,neg_sq,mul_pow,he2,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),h₂] <;> norm_num
  · have h₁ : (u 1)^2 = 1 := by rw [hx,h] at hn; nlinarith only [hn]
    simp only [sheetJac,hx,h,mul_zero,zero_add,sub_zero,mul_pow,hf2,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),h₁] <;> norm_num

lemma sheet_family_bound {m : ℕ} (c : Fin m → Cylinder) (K : Set Space)
    (D : Set (ℝ × ℝ)) (F : ℝ × ℝ → Space) (r : ℝ) (hr : 0 ≤ r)
    (hd : volume D = 1) (hF : ∀ p ∈ D, F p ∈ K) (hcover : Covers K c)
    (hcharge : ∀ i, ENNReal.ofReal r * volume {p ∈ D | F p ∈ (c i).carrier} ≤
      Measure.euclideanHausdorffMeasure 2 (c i).base) :
    r ≤ totalArea c := by
  classical
  let S := fun i : Fin m => {p ∈ D | F p ∈ (c i).carrier}
  have hsub : D ⊆ ⋃ i, S i := by
    intro p hp
    obtain ⟨i,hi⟩ := hcover _ (hF p hp)
    exact mem_iUnion.mpr ⟨i,hp,hi⟩
  have Hv : volume D ≤ ∑ i, volume (S i) := calc
    _ ≤ volume (⋃ i, S i) := measure_mono hsub
    _ ≤ ∑' i, volume (S i) := measure_iUnion_le _
    _ = _ := tsum_fintype _
  have H : ENNReal.ofReal r ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base := calc
    _ = ENNReal.ofReal r * volume D := by rw [hd,mul_one]
    _ ≤ ENNReal.ofReal r * ∑ i, volume (S i) :=
      mul_le_mul_of_nonneg_left Hv (zero_le _)
    _ = ∑ i, ENNReal.ofReal r * volume (S i) := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hcharge i)
  have ht : (∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun i _ => (c i).finite_area)
  have H' := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ht).mpr H
  simpa only [ENNReal.toReal_ofReal hr, ENNReal.toReal_sum (fun i _ => (c i).finite_area),
    totalArea,area] using H'

lemma third_direction_no_saving {m : ℕ} (c : Fin m → Cylinder) {u : Space}
    (hu : ‖u‖ = 1)
    (haxis : ∀ i, ((c i).axis 0 = 0 ∧ ((c i).axis 1 = 0 ∨ (c i).axis 2 = 0)) ∨
      (c i).axis = u ∨ (c i).axis = -u)
    (hc : Covers sheetTet c) : Real.sqrt 2 ≤ totalArea c := by
  obtain ⟨e,f,he,hf,H⟩ := sheet_good_direction hu
  have good (i : Fin m) : 2 ≤ (sheetJac (c i).axis e f)^2 := by
    rcases haxis i with h | h | h
    · exact sheet_edge_jac (c i).unit_axis h.1 h.2 he hf
    · rwa [h]
    · have hn : sheetJac (-u) e f = -sheetJac u e f := by
        change e*f*(2*(-u 0))+f*(Real.sqrt 2*(-u 1))-e*(Real.sqrt 2*(-u 2)) =
          -(e*f*(2*u 0)+f*(Real.sqrt 2*u 1)-e*(Real.sqrt 2*u 2))
        ring
      rwa [h,hn,neg_sq]
  refine sheet_family_bound c sheetTet sheetDomain (sheetPoint e f) _ (Real.sqrt_nonneg _)
    sheetDomain_volume (fun _ hp => sheetPoint_mem he hf hp) hc ?_
  intro i
  let J := |sheetJac (c i).axis e f|
  have hsq : J^2 = (sheetJac (c i).axis e f)^2 := sq_abs _
  have hle : Real.sqrt 2 ≤ J :=
    Real.sqrt_le_iff.mpr ⟨abs_nonneg _,by rw [hsq]; exact good i⟩
  have hpos : 0 < J := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).trans_le hle
  calc
    _ ≤ ENNReal.ofReal J * volume {p ∈ sheetDomain | sheetPoint e f p ∈ (c i).carrier} :=
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) (zero_le _)
    _ ≤ _ := by
      refine sheet_jac_area (U := projection (c i).axis (sheetU e f))
        (V := projection (c i).axis (sheetV e f)) (O := projection (c i).axis (sheetO e f))
        hpos ?_ (c i).measurable ?_
      · rw [hsq]
        exact sheet_jac_formula (c i).unit_axis e f
      · intro p hp
        rw [← sheet_proj_affine]
        exact sheet_carrier_projection _ hp.2

lemma sheetTet_minShadow_upper : minShadowArea sheetTet ≤ 2*Real.sqrt 2 := by
  let r := Real.sqrt 2
  have hr : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  let u := sheetVec 0 1 0
  have hu : ‖u‖ = 1 := by norm_num [EuclideanSpace.norm_eq,u,sheetVec,Fin.sum_univ_succ]
  have hinner (z : Space) : inner ℝ u z = z 1 := by
    rw [sheet_inner_coords]
    change 0*z 0+1*z 1+0*z 2 = z 1
    ring
  have hInf : minShadowArea sheetTet ≤ shadowArea sheetTet u := by
    apply csInf_le _ (show ∃ v : Space, ‖v‖ = 1 ∧ shadowArea sheetTet u = shadowArea sheetTet v
      from ⟨u,hu,rfl⟩)
    exact ⟨0,by rintro _ ⟨v,_,rfl⟩; exact ENNReal.toReal_nonneg⟩
  apply hInf.trans
  let C := (fun z : ℝ × ℝ => (z.1/2+1/2,z.2/r)) ⁻¹' sheetDomain
  have hC : MeasurableSet C := MeasurableSet.preimage sheetDomain_measurable (by fun_prop)
  have hmC : volume C = ENNReal.ofReal (2*r) := by
    let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      (((2:ℝ)⁻¹ • LinearMap.fst ℝ ℝ ℝ).prod (r⁻¹ • LinearMap.snd ℝ ℝ ℝ))
    have hdet : LinearMap.det L = (2*r)⁻¹ := by
      rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply,Module.Basis.finTwoProd,L,LinearEquiv.finTwoArrow,mul_comm]
    have hC' : C = L ⁻¹' ((fun z => z+((1/2:ℝ),(0:ℝ))) ⁻¹' sheetDomain) := by
      ext ⟨x,y⟩
      change ((x/2+1/2,y/r) ∈ sheetDomain) ↔ ((2:ℝ)⁻¹*x+1/2,r⁻¹*y+0) ∈ sheetDomain
      simp [div_eq_mul_inv,mul_comm]
    rw [hC',Measure.addHaar_preimage_linearMap volume (by rw [hdet]; positivity),
      hdet,measure_preimage_add_right,sheetDomain_volume,inv_inv,abs_of_pos (by positivity),mul_one]
  let p : SheetPlane → ℝ × ℝ := fun z => (z 0,z 1)
  have hp : MeasurePreserving p volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  let G : SheetPlane → Space := fun z => sheetVec (z 0) 0 (z 1)
  have hG : Isometry G := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    congr 1
    simp [G,sheetVec,Fin.sum_univ_succ,PiLp.sub_apply]
  have hsub : projection u '' sheetTet ⊆ G '' (p ⁻¹' C) := by
    rintro _ ⟨z,⟨hs,hw⟩,rfl⟩
    change |z 1| ≤ r*((1+z 0)/2) at hs
    change |z 2| ≤ r*((1-z 0)/2) at hw
    have hx₀ : 0 ≤ (1+z 0)/2 := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hs) hr
    have hx₁ : 0 ≤ (1-z 0)/2 := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hw) hr
    refine ⟨WithLp.toLp 2 ![z 0,z 2],?_,?_⟩
    · change (0 ≤ z 0/2+1/2 ∧ z 0/2+1/2 ≤ 1) ∧
        z 0/2+1/2-1 ≤ z 2/r ∧ z 2/r ≤ 1-(z 0/2+1/2)
      obtain ⟨hl,hh⟩ := abs_le.mp hw
      refine ⟨⟨by linarith, by linarith⟩,(le_div_iff₀ hr).mpr ?_,(div_le_iff₀ hr).mpr ?_⟩ <;>
        linarith
    · ext i
      fin_cases i
      · change z 0 = z 0 - inner ℝ u z * 0
        ring
      · change 0 = z 1 - inner ℝ u z * 1
        rw [hinner]
        ring
      · change z 2 = z 2 - inner ℝ u z * 0
        ring
  have H := measure_mono (μ := Measure.euclideanHausdorffMeasure 2) hsub
  rw [hG.euclideanHausdorffMeasure_image,EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    hp.measure_preimage hC.nullMeasurableSet,hmC] at H
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem opposite_edges_and_one_direction {m : ℕ} (c : Fin m → Cylinder) {u : Space}
    (hu : ‖u‖ = 1)
    (haxis : ∀ i, ((c i).axis 0 = 0 ∧ ((c i).axis 1 = 0 ∨ (c i).axis 2 = 0)) ∨
      (c i).axis = u ∨ (c i).axis = -u)
    (hc : Covers sheetTet c) : minShadowArea sheetTet / 2 ≤ totalArea c := by
  linarith only [sheetTet_minShadow_upper, third_direction_no_saving c hu haxis hc]



end Problem
