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

open Set Filter MeasureTheory Real intervalIntegral

abbrev RidgeXYZ := ℝ × (ℝ × ℝ)
abbrev RidgePlane := ℝ × ℝ

def ridgeBand (x : ℝ) : Set ℝ :=
  {t | x ≤ 2 * |t| ∧ 2 * |t| ≤ 1 + x}

def ridgeRegion (x s w : ℝ) : Prop :=
  s ∈ ridgeBand x ∧ w ∈ ridgeBand (-x)

def ridgeSet : Set RidgeXYZ := {z | ridgeRegion z.1 z.2.1 z.2.2}

def ridgeTetra : Set RidgeXYZ :=
  {z | 2*|z.2.1| ≤ 1+z.1 ∧ 2*|z.2.2| ≤ 1-z.1}

lemma ridgeSet_subset : ridgeSet ⊆ ridgeTetra := by
  intro z hz
  exact ⟨hz.1.2, by simpa only [sub_eq_add_neg] using hz.2.2⟩

lemma ridgeSet_measurable : MeasurableSet ridgeSet := by
  change MeasurableSet
    (({z : RidgeXYZ | z.1 ≤ 2 * |z.2.1|} ∩ {z | 2 * |z.2.1| ≤ 1 + z.1}) ∩
     ({z | -z.1 ≤ 2 * |z.2.2|} ∩ {z | 2 * |z.2.2| ≤ 1 + -z.1}))
  repeat' apply MeasurableSet.inter
  all_goals apply measurableSet_le <;> fun_prop

lemma ridgeBand_volume_nonpos {x : ℝ} (hx : x ≤ 0) :
    volume (ridgeBand x) = ENNReal.ofReal (1 + x) := by
  have he : ridgeBand x = Icc (-((1+x)/2)) ((1+x)/2) := by
    ext t
    change (x ≤ 2 * |t| ∧ 2 * |t| ≤ 1+x) ↔
      -((1+x)/2) ≤ t ∧ t ≤ (1+x)/2
    rw [← abs_le]
    constructor
    · rintro ⟨_, h⟩
      linarith
    · intro h
      constructor <;> linarith [abs_nonneg t]
  rw [he, Real.volume_Icc]
  congr 1
  ring

lemma ridgeBand_volume_nonneg {x : ℝ} (hx : 0 ≤ x) :
    volume (ridgeBand x) = 1 := by
  rcases eq_or_lt_of_le hx with h | hp
  · subst x
    rw [ridgeBand_volume_nonpos le_rfl]
    norm_num
  let L := Icc (-((1+x)/2)) (-(x/2))
  let R := Icc (x/2) ((1+x)/2)
  have he : ridgeBand x = L ∪ R := by
    ext t
    change (x ≤ 2*|t| ∧ 2*|t| ≤ 1+x) ↔
      (-((1+x)/2) ≤ t ∧ t ≤ -(x/2)) ∨ (x/2 ≤ t ∧ t ≤ (1+x)/2)
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      constructor
      · rintro ⟨h₁,h₂⟩
        exact Or.inr ⟨by linarith, by linarith⟩
      · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) <;> constructor <;> linarith
    · rw [abs_of_nonpos ht]
      constructor
      · rintro ⟨h₁,h₂⟩
        exact Or.inl ⟨by linarith, by linarith⟩
      · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) <;> constructor <;> linarith
  have hd : Disjoint L R := by
    apply Set.disjoint_left.mpr
    intro t hL hR
    have hl : t ≤ -(x/2) := hL.2
    have hr : x/2 ≤ t := hR.1
    linarith
  rw [he, measure_union hd (show MeasurableSet R from measurableSet_Icc)]
  dsimp only [L, R]
  rw [Real.volume_Icc, Real.volume_Icc,
    show -(x/2) - -((1+x)/2) = 1/2 by ring,
    show (1+x)/2 - x/2 = 1/2 by ring,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma ridgeBand_volume_le_one (x : ℝ) : volume (ridgeBand x) ≤ 1 := by
  rcases le_total 0 x with hx | hx
  · exact (ridgeBand_volume_nonneg hx).le
  · rw [ridgeBand_volume_nonpos hx, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)

lemma ridgeRegion_edgeS (x w : ℝ) :
    volume {s : ℝ | ridgeRegion x s w} ≤ 1 := by
  apply le_trans _ (ridgeBand_volume_le_one x)
  exact measure_mono (fun _ hs => hs.1)

lemma ridgeRegion_edgeW (x s : ℝ) :
    volume {w : ℝ | ridgeRegion x s w} ≤ 1 := by
  apply le_trans _ (ridgeBand_volume_le_one (-x))
  exact measure_mono (fun _ hw => hw.2)

lemma ridgeRegion_tiltS (q k w : ℝ) :
    volume {x : ℝ | ridgeRegion x (q+k*x) w} ≤ 1 := by
  calc
    _ ≤ volume (Icc (-(2*|w|)) (1-2*|w|)) := by
      apply measure_mono
      intro x hx
      have hw := hx.2
      change -x ≤ 2 * |w| ∧ 2 * |w| ≤ 1 + -x at hw
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    _ = 1 := by
      rw [Real.volume_Icc, show 1-2*|w| - -(2*|w|) = 1 by ring,
        ENNReal.ofReal_one]

lemma ridgeRegion_tiltW (s q k : ℝ) :
    volume {x : ℝ | ridgeRegion x s (q+k*x)} ≤ 1 := by
  calc
    _ ≤ volume (Icc (2*|s|-1) (2*|s|)) := by
      apply measure_mono
      intro x hx
      obtain ⟨h₁,h₂⟩ : x ≤ 2*|s| ∧ 2*|s| ≤ 1+x := hx.1
      exact ⟨by linarith, h₁⟩
    _ = 1 := by
      rw [Real.volume_Icc, show 2*|s| - (2*|s|-1) = 1 by ring,
        ENNReal.ofReal_one]

lemma ridgeBand_product (x : ℝ) :
    volume (ridgeBand x) * volume (ridgeBand (-x)) = ENNReal.ofReal (1 - |x|) := by
  rcases le_total 0 x with hx | hx
  · rw [ridgeBand_volume_nonneg hx, ridgeBand_volume_nonpos (neg_nonpos.mpr hx),
      one_mul, abs_of_nonneg hx, sub_eq_add_neg]
  · rw [ridgeBand_volume_nonpos hx, ridgeBand_volume_nonneg (neg_nonneg.mpr hx),
      mul_one, abs_of_nonpos hx, sub_neg_eq_add]

lemma ridgeRegion_mass :
    (∫⁻ x : ℝ, volume (ridgeBand x) * volume (ridgeBand (-x))) = 1 := by
  simp_rw [ridgeBand_product]
  let f := fun x : ℝ => 1 - |x|
  change (∫⁻ x, ENNReal.ofReal (f x)) = 1
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hlen : (-1 : ℝ) ≤ 1 := by norm_num
  have hval : (∫ x in (-1 : ℝ)..1, f x) = 1 := by
    have hl : (∫ x in (-1 : ℝ)..0, f x) = ∫ x in (-1 : ℝ)..0, 1 + x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
      simp only [f, abs_of_nonpos hx.2, sub_neg_eq_add]
    have hr : (∫ x in (0 : ℝ)..1, f x) = ∫ x in (0 : ℝ)..1, 1 - x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      simp only [f, abs_of_nonneg hx.1]
    have hC (a b : ℝ) : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b :=
      continuous_const.intervalIntegrable a b
    have hI (a b : ℝ) : IntervalIntegrable (fun x : ℝ => x) volume a b :=
      continuous_id.intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-1) 0) (hf.intervalIntegrable 0 1), hl, hr,
      intervalIntegral.integral_add (hC (-1) 0) (hI (-1) 0),
      intervalIntegral.integral_sub (hC 0 1) (hI 0 1)]
    norm_num [intervalIntegral.integral_const, integral_id]
  have hpos : ∀ᵐ x ∂(volume.restrict (Ioc (-1:ℝ) 1)), 0 ≤ f x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := (-1:ℝ)) (b := 1))] with x hx
    exact sub_nonneg.mpr (abs_le.mpr ⟨hx.1.le, hx.2⟩)
  calc
    _ = ∫⁻ x in Ioc (-1:ℝ) 1, ENNReal.ofReal (f x) := by
      rw [← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ Ioc (-1:ℝ) 1
      · simp [hx]
      · have hz : f x ≤ 0 := by
          change 1 - |x| ≤ 0
          rcases le_or_gt x (-1) with h | h
          · rw [abs_of_nonpos (by linarith : x ≤ 0)]
            linarith
          · have h' : 1 < x := lt_of_not_ge (fun hh => hx ⟨h,hh⟩)
            rw [abs_of_nonneg (by linarith : 0 ≤ x)]
            linarith
        simp [hx, ENNReal.ofReal_eq_zero.mpr hz]
    _ = ENNReal.ofReal (∫ x in (-1:ℝ)..1, f x) := by
      rw [intervalIntegral.integral_of_le hlen]
      exact (ofReal_integral_eq_lintegral_ofReal ((hf.intervalIntegrable (-1) 1).1) hpos).symm
    _ = 1 := by rw [hval, ENNReal.ofReal_one]

lemma ridgeSet_volume : volume ridgeSet = 1 := by
  change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) ridgeSet = 1
  rw [Measure.prod_apply ridgeSet_measurable, ← ridgeRegion_mass]
  apply lintegral_congr
  intro x
  change ((volume : Measure ℝ).prod volume) ((ridgeBand x) ×ˢ (ridgeBand (-x))) = _
  rw [Measure.prod_prod]

inductive RidgeDir where
  | edgeS
  | edgeW
  | tiltS (k : ℝ)
  | tiltW (k : ℝ)

def RidgeDir.quotient : RidgeDir → RidgeXYZ → RidgePlane
  | .edgeS, (x,_,w) => (x,w)
  | .edgeW, (x,s,_) => (x,s)
  | .tiltS k, (x,s,w) => (s-k*x,w)
  | .tiltW k, (x,s,w) => (s,w-k*x)

def RidgeDir.chart : RidgeDir → RidgeXYZ → RidgeXYZ
  | .edgeS, (t,x,w) => (x,t,w)
  | .edgeW, (t,x,s) => (x,s,t)
  | .tiltS k, (t,q,w) => (t,q+k*t,w)
  | .tiltW k, (t,s,q) => (t,s,q+k*t)

lemma RidgeDir.quotient_measurable (d : RidgeDir) : Measurable d.quotient := by
  cases d with
  | edgeS => change Measurable (fun z : RidgeXYZ => (z.1,z.2.2)); fun_prop
  | edgeW => change Measurable (fun z : RidgeXYZ => (z.1,z.2.1)); fun_prop
  | tiltS k =>
    change Measurable (fun z : RidgeXYZ => (z.2.1-k*z.1,z.2.2))
    fun_prop
  | tiltW k =>
    change Measurable (fun z : RidgeXYZ => (z.2.1,z.2.2-k*z.1))
    fun_prop

lemma RidgeDir.quotient_chart (d : RidgeDir) (t : ℝ) (p : RidgePlane) :
    d.quotient (d.chart (t,p)) = p := by
  obtain ⟨a,b⟩ := p
  cases d <;> simp [RidgeDir.quotient,RidgeDir.chart]

private lemma ridgeSwap : MeasurePreserving (Prod.swap : RidgePlane → RidgePlane)
    volume volume := by
  refine ⟨measurable_swap, ?_⟩
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply measurable_swap hE]
  change ((volume : Measure ℝ).prod volume) (Prod.swap ⁻¹' E) =
    ((volume : Measure ℝ).prod volume) E
  rw [Measure.prod_apply_symm (measurable_swap hE), Measure.prod_apply hE]
  rfl

lemma ridgeChart_shear (g : ℝ → RidgePlane) (hg : Measurable g) :
    MeasurePreserving (fun z : RidgeXYZ => (z.1, z.2 + g z.1)) volume volume := by
  let L := fun z : RidgeXYZ => (z.1, z.2 + g z.1)
  have hL : Measurable L :=
    measurable_fst.prodMk (measurable_snd.add (hg.comp measurable_fst))
  refine ⟨hL, ?_⟩
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply hL hE]
  change ((volume : Measure ℝ).prod volume) (L ⁻¹' E) =
    ((volume : Measure ℝ).prod volume) E
  rw [Measure.prod_apply (hL hE), Measure.prod_apply hE]
  apply lintegral_congr
  intro t
  change volume ((fun p : RidgePlane => p + g t) ⁻¹' ((Prod.mk t) ⁻¹' E)) =
    volume ((Prod.mk t) ⁻¹' E)
  have hm : MeasurePreserving (fun p : RidgePlane => p + g t) volume volume :=
    measurePreserving_add_right volume (g t)
  have hEt : MeasurableSet ((Prod.mk t) ⁻¹' E) :=
    (measurable_const.prodMk measurable_id) hE
  rw [← Measure.map_apply hm.measurable hEt, hm.map_eq]

lemma RidgeDir.chart_preserving (d : RidgeDir) :
    MeasurePreserving d.chart volume volume := by
  have ha : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ RidgeXYZ) volume volume :=
    volume_preserving_prodAssoc
  have hi : MeasurePreserving (id : ℝ → ℝ) volume volume := MeasurePreserving.id _
  have hs : MeasurePreserving RidgeDir.edgeS.chart volume volume :=
    ha.comp ((ridgeSwap.prod hi).comp ha.symm)
  cases d with
  | edgeS => exact hs
  | edgeW => exact (hi.prod ridgeSwap).comp hs
  | tiltS k =>
    have h := ridgeChart_shear (fun t => (k*t,0)) (by fun_prop)
    convert h using 1
    funext ⟨t,a,b⟩
    change (t,a+k*t,b) = (t,a+k*t,b+0)
    rw [add_zero]
  | tiltW k =>
    have h := ridgeChart_shear (fun t => (0,k*t)) (by fun_prop)
    convert h using 1
    funext ⟨t,a,b⟩
    change (t,a,b+k*t) = (t,a+0,b+k*t)
    rw [add_zero]

lemma RidgeDir.fiber_volume (d : RidgeDir) (p : RidgePlane) :
    volume {t : ℝ | d.chart (t,p) ∈ ridgeSet} ≤ 1 := by
  obtain ⟨a,b⟩ := p
  cases d with
  | edgeS => exact ridgeRegion_edgeS a b
  | edgeW => exact ridgeRegion_edgeW a b
  | tiltS k => exact ridgeRegion_tiltS a k b
  | tiltW k => exact ridgeRegion_tiltW a b k

lemma ridge_marginal (d : RidgeDir) {E : Set RidgePlane} (hE : MeasurableSet E) :
    volume (ridgeSet ∩ d.quotient ⁻¹' E) ≤ volume E := by
  classical
  let C := ridgeSet ∩ d.quotient ⁻¹' E
  have hC : MeasurableSet C := ridgeSet_measurable.inter (d.quotient_measurable hE)
  have hL := d.chart_preserving
  calc
    volume (ridgeSet ∩ d.quotient ⁻¹' E) = volume (d.chart ⁻¹' C) := by
      change volume C = volume (d.chart ⁻¹' C)
      rw [← Measure.map_apply hL.measurable hC, hL.map_eq]
    _ = ∫⁻ p : RidgePlane, volume ((fun t : ℝ => (t,p)) ⁻¹' (d.chart ⁻¹' C)) := by
      exact Measure.prod_apply_symm (hL.measurable hC)
    _ ≤ ∫⁻ p : RidgePlane, E.indicator (fun _ => (1 : ENNReal)) p := by
      apply lintegral_mono
      intro p
      by_cases hp : p ∈ E
      · rw [Set.indicator_of_mem hp]
        refine le_trans (measure_mono ?_) (d.fiber_volume p)
        intro t ht
        exact ht.1
      · have he : ((fun t : ℝ => (t,p)) ⁻¹' (d.chart ⁻¹' C)) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro t ht
          apply hp
          rw [← d.quotient_chart t p]
          exact ht.2
        simp [he,hp]
    _ = volume E := by simp [lintegral_indicator hE]

theorem ridge_scaled_cover {m : ℕ} (d : Fin m → RidgeDir) (E : Fin m → Set RidgePlane)
    (hE : ∀ i, MeasurableSet (E i))
    (hcov : ∀ z ∈ ridgeTetra, ∃ i, (d i).quotient z ∈ E i) :
    (1 : ENNReal) ≤ ∑ i, volume (E i) := by
  calc
    1 = volume ridgeSet := ridgeSet_volume.symm
    _ ≤ volume (⋃ i, ridgeSet ∩ (d i).quotient ⁻¹' E i) := by
      apply measure_mono
      intro z hz
      obtain ⟨i,hi⟩ := hcov z (ridgeSet_subset hz)
      exact Set.mem_iUnion.mpr ⟨i,hz,hi⟩
    _ ≤ ∑' i, volume (ridgeSet ∩ (d i).quotient ⁻¹' E i) := measure_iUnion_le _
    _ = ∑ i, volume (ridgeSet ∩ (d i).quotient ⁻¹' E i) := tsum_fintype _
    _ ≤ _ := Finset.sum_le_sum (fun i _ => ridge_marginal (d i) (hE i))



end Problem
