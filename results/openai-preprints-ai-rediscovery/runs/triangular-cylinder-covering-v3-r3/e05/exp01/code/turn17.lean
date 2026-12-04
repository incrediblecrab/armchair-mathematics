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

noncomputable def sheetVec (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]
noncomputable def sheetU (e f : ℝ) := sheetVec 0 (e*Real.sqrt 2) (f*Real.sqrt 2)
noncomputable def sheetV (e f : ℝ) := sheetVec 1 (-e*Real.sqrt 2/2) (f*Real.sqrt 2/2)
noncomputable def sheetO (e f : ℝ) := sheetVec 0 (-e*Real.sqrt 2/2) (-f*Real.sqrt 2/2)
noncomputable def sheetPoint (e f : ℝ) (p : ℝ × ℝ) : Space :=
  p.1 • sheetU e f + p.2 • sheetV e f + sheetO e f

noncomputable def sheetDomain : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ioc (0 : ℝ) 1 ∧ z.2 ∈ Icc (z.1-1) (1-z.1)}

noncomputable def sheetTet : Set Space :=
  {z | |z 1| ≤ Real.sqrt 2*((1+z 0)/2) ∧ |z 2| ≤ Real.sqrt 2*((1-z 0)/2)}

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
  simp only [abs_mul, he,hf,abs_of_nonneg hr,one_mul]
  exact ⟨mul_le_mul_of_nonneg_left hs hr,mul_le_mul_of_nonneg_left hw hr⟩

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

noncomputable def sheetJac (u : Space) (e f : ℝ) : ℝ :=
  e*f*(2*u 0)+f*(Real.sqrt 2*u 1)-e*(Real.sqrt 2*u 2)

lemma sheet_edge_jac {u : Space} (hu : ‖u‖ = 1)
    (hx : u 0 = 0) (hyz : u 1 = 0 ∨ u 2 = 0) {e f : ℝ}
    (he : |e| = 1) (hf : |f| = 1) : 2 ≤ (sheetJac u e f)^2 := by
  have hn := real_inner_self_eq_norm_sq u
  rw [hu,sheet_inner_coords] at hn
  have he2 : e^2 = 1 := by rw [← sq_abs,he]; norm_num
  have hf2 : f^2 = 1 := by rw [← sq_abs,hf]; norm_num
  obtain h | h := hyz <;>
    simp [sheetJac,hx,h,mul_pow,he2,hf2,Real.sq_sqrt] at hn ⊢ <;> nlinarith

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
    _ ≤ ENNReal.ofReal r * ∑ i, volume (S i) := mul_le_mul_right' Hv _
    _ = ∑ i, ENNReal.ofReal r * volume (S i) := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hcharge i)
  have ht : (∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun i _ => (c i).finite_area)
  have H' := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ht).mpr H
  simpa only [ENNReal.toReal_ofReal hr, ENNReal.toReal_sum (fun i _ => (c i).finite_area),
    totalArea,area] using H'

#check Ioc_ae_eq_Icc
#check MeasureTheory.Ioc_ae_eq_Icc
#check MeasureTheory.restrict_congr_set
#check Measure.restrict_congr_set
#check MeasureTheory.lintegral_Icc_eq_lintegral_Ioc
#check MeasureTheory.integral_Icc_eq_integral_Ioc
#check MeasureTheory.measure_congr
#check ENNReal.toReal_mono



end Problem
