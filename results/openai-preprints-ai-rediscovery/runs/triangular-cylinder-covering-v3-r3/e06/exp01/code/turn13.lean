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

private abbrev StripeSpace := (ℝ × ℝ) × ℝ

private def stripeBox (h : ℝ) : Set StripeSpace :=
  {p | p.1.1 ∈ Icc 0 h ∧ p.1.2 ∈ Icc 0 h ∧
       p.2 ∈ Icc 0 h ∧ 1-p.1.1-p.1.2-p.2 ∈ Icc 0 h}

private lemma stripeBox_meas (h : ℝ) : MeasurableSet (stripeBox h) := by
  have H (f : StripeSpace → ℝ) (hf : Continuous f) :
      MeasurableSet (f ⁻¹' Icc 0 h) := hf.measurable measurableSet_Icc
  exact (H _ (by fun_prop)).inter ((H _ (by fun_prop)).inter
    ((H _ (by fun_prop)).inter (H _ (by fun_prop))))

private noncomputable def stripeLen (h : ℝ) (p : ℝ × ℝ) : ENNReal := by
  classical
  exact if p.1 ∈ Icc 0 h ∧ p.2 ∈ Icc 0 h then
    ENNReal.ofReal (min h (1-p.1-p.2) - max 0 (1-p.1-p.2-h)) else 0

private lemma stripeLen_meas (h : ℝ) : Measurable (stripeLen h) := by
  classical
  have H : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc 0 h ∧ p.2 ∈ Icc 0 h} :=
    (measurable_fst measurableSet_Icc).inter (measurable_snd measurableSet_Icc)
  exact Measurable.ite H (by fun_prop) measurable_const

private lemma stripeBox_fiber (h : ℝ) (p : ℝ × ℝ) :
    volume (Prod.mk p ⁻¹' stripeBox h) = stripeLen h p := by
  classical
  rcases p with ⟨a,b⟩
  unfold stripeLen
  dsimp only [Prod.fst, Prod.snd]
  by_cases H : a ∈ Icc 0 h ∧ b ∈ Icc 0 h
  · rw [if_pos H, ← Real.volume_Icc]
    congr 1
    ext c
    change (_ ∧ _ ∧ (0 ≤ c ∧ c ≤ h) ∧ (0 ≤ 1-a-b-c ∧ 1-a-b-c ≤ h)) ↔
      max 0 (1-a-b-h) ≤ c ∧ c ≤ min h (1-a-b)
    simp only [H.1,H.2,true_and,max_le_iff,le_min_iff]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
      by linarith, by linarith⟩
  · rw [if_neg H]
    have he : Prod.mk (a,b) ⁻¹' stripeBox h = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun _ hc => H ⟨hc.1,hc.2.1⟩)
    rw [he,measure_empty]

private lemma stripeLen_pair_le (p : ℝ × ℝ) :
    stripeLen 1 p + stripeLen (1/2) p ≤ 1 := by
  classical
  let t := 1-p.1-p.2
  have H (h : ℝ) : stripeLen h p ≤
      ENNReal.ofReal (max 0 (min h t - max 0 (t-h))) := by
    unfold stripeLen
    split_ifs
    · exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · exact bot_le
  refine (add_le_add (H 1) (H (1/2))).trans ?_
  rw [← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _), ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  simp only [min_def,max_def]
  split_ifs <;> linarith

private lemma stripeLen_pair_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b ≤ 1/2) : stripeLen 1 (a,b) + stripeLen (1/2) (a,b) = 1 := by
  classical
  have hh : a ∈ Icc (0:ℝ) (1/2) ∧ b ∈ Icc (0:ℝ) (1/2) :=
    ⟨⟨ha,by linarith⟩,hb,by linarith⟩
  have h1 : a ∈ Icc (0:ℝ) 1 ∧ b ∈ Icc (0:ℝ) 1 :=
    ⟨⟨ha,by linarith⟩,hb,by linarith⟩
  simp only [stripeLen,if_pos h1,if_pos hh]
  rw [min_eq_right (show 1-a-b ≤ 1 by linarith),
    min_eq_left (show 1/2 ≤ 1-a-b by linarith),
    max_eq_left (show 1-a-b-1 ≤ 0 by linarith),
    max_eq_right (show 0 ≤ 1-a-b-1/2 by linarith), sub_zero,
    ← ENNReal.ofReal_add (by linarith) (by linarith),
    show (1-a-b)+(1/2-(1-a-b-1/2)) = 1 by ring, ENNReal.ofReal_one]

private noncomputable def stripeMass : Measure StripeSpace :=
  volume.restrict (stripeBox 1) + volume.restrict (stripeBox (1/2))

private lemma stripeMass_pair (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    stripeMass (Prod.fst ⁻¹' S) =
      ∫⁻ p in S, stripeLen 1 p + stripeLen (1/2) p := by
  have hB : MeasurableSet (Prod.fst ⁻¹' S : Set StripeSpace) := measurable_fst hS
  have F (h : ℝ) : volume ((Prod.fst ⁻¹' S) ∩ stripeBox h) =
      ∫⁻ p in S, stripeLen h p := by
    rw [Measure.volume_eq_prod (ℝ × ℝ) ℝ,
      Measure.prod_apply (hB.inter (stripeBox_meas h)), ← lintegral_indicator hS]
    apply lintegral_congr
    intro p
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp, ← stripeBox_fiber]
      congr 1
      ext z
      change (p ∈ S ∧ (p,z) ∈ stripeBox h) ↔ (p,z) ∈ stripeBox h
      simp only [hp,true_and]
    · rw [Set.indicator_of_notMem hp]
      have he : Prod.mk p ⁻¹' ((Prod.fst ⁻¹' S) ∩ stripeBox h) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun _ hz => hp hz.1)
      rw [he,measure_empty]
  rw [stripeMass, Measure.add_apply, Measure.restrict_apply hB,
    Measure.restrict_apply hB,F,F,lintegral_add_left (stripeLen_meas 1)]

private lemma stripeMass_pair_le (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    stripeMass (Prod.fst ⁻¹' S) ≤ volume S := by
  rw [stripeMass_pair S hS, ← setLIntegral_one S]
  exact lintegral_mono stripeLen_pair_le

private def stripeSym (f : StripeSpace → StripeSpace) : Prop :=
  MeasurePreserving f volume volume ∧ ∀ h, f ⁻¹' stripeBox h = stripeBox h

private lemma stripeSym_comp {f g : StripeSpace → StripeSpace}
    (hf : stripeSym f) (hg : stripeSym g) : stripeSym (f ∘ g) := by
  refine ⟨hf.1.comp hg.1, fun h => ?_⟩
  rw [Set.preimage_comp,hf.2,hg.2]

private lemma stripeSym_apply {f : StripeSpace → StripeSpace}
    (hf : stripeSym f) {S : Set StripeSpace} (hS : MeasurableSet S) :
    stripeMass (f ⁻¹' S) = stripeMass S := by
  have H (h : ℝ) : volume ((f ⁻¹' S) ∩ stripeBox h) = volume (S ∩ stripeBox h) := by
    calc
      _ = volume (f ⁻¹' (S ∩ stripeBox h)) := by rw [Set.preimage_inter,hf.2]
      _ = _ := hf.1.measure_preimage (hS.inter (stripeBox_meas h)).nullMeasurableSet
  simp only [stripeMass, Measure.add_apply, Measure.restrict_apply (hf.1.measurable hS),
    Measure.restrict_apply hS,H]

private def stripeAB (p : StripeSpace) : StripeSpace := ((p.1.2,p.1.1),p.2)
private def stripeBC (p : StripeSpace) : StripeSpace := ((p.1.1,p.2),p.1.2)
private def stripeCD (p : StripeSpace) : StripeSpace := (p.1,1-p.1.1-p.1.2-p.2)

private lemma stripeAB_sym : stripeSym stripeAB := by
  constructor
  · exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  · intro h
    ext ⟨⟨a,b⟩,c⟩
    change (_ ∧ _ ∧ _ ∧ 1-b-a-c ∈ Icc 0 h) ↔ (_ ∧ _ ∧ _ ∧ 1-a-b-c ∈ Icc 0 h)
    rw [show 1-b-a-c = 1-a-b-c by ring]
    tauto

private lemma stripeBC_sym : stripeSym stripeBC := by
  constructor
  · let V := (volume : Measure ℝ)
    have A := measurePreserving_prodAssoc V V V
    have B := (MeasurePreserving.id V).prod (Measure.measurePreserving_swap (μ := V) (ν := V))
    exact (MeasurePreserving.symm MeasurableEquiv.prodAssoc A).comp (B.comp A)
  · intro h
    ext ⟨⟨a,b⟩,c⟩
    change (_ ∧ _ ∧ _ ∧ 1-a-c-b ∈ Icc 0 h) ↔ (_ ∧ _ ∧ _ ∧ _)
    rw [show 1-a-c-b = 1-a-b-c by ring]
    tauto

private lemma stripeCD_sym : stripeSym stripeCD := by
  constructor
  · apply (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).skew_product
      (g := fun p : ℝ × ℝ => fun c : ℝ => 1-p.1-p.2-c)
    · change Measurable (fun p : StripeSpace => 1-p.1.1-p.1.2-p.2)
      fun_prop
    · filter_upwards with p
      exact ((measurePreserving_add_left (volume : Measure ℝ) (1-p.1-p.2)).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))).map_eq
  · intro h
    ext ⟨⟨a,b⟩,c⟩
    change (_ ∧ _ ∧ _ ∧ 1-a-b-(1-a-b-c) ∈ Icc 0 h) ↔ (_ ∧ _ ∧ _ ∧ _)
    rw [show 1-a-b-(1-a-b-c) = c by ring]
    tauto

private def stripeOpp := stripeBC ∘ stripeCD ∘ stripeAB ∘ stripeBC

private lemma stripeOpp_sym : stripeSym stripeOpp :=
  stripeSym_comp stripeBC_sym (stripeSym_comp stripeCD_sym (stripeSym_comp stripeAB_sym stripeBC_sym))

private lemma stripeOpp_fst (p : StripeSpace) :
    (stripeOpp p).1 = (p.2,1-p.1.1-p.1.2-p.2) := by
  rcases p with ⟨⟨a,b⟩,c⟩
  change (c,1-c-a-b) = (c,1-a-b-c)
  congr 1
  ring

private lemma stripeOpp_mass (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    stripeMass ((fun p : StripeSpace => (p.2,1-p.1.1-p.1.2-p.2)) ⁻¹' S) =
      stripeMass (Prod.fst ⁻¹' S) := by
  have H := stripeSym_apply stripeOpp_sym (measurable_fst hS)
  change stripeMass ((fun p => (stripeOpp p).1) ⁻¹' S) = stripeMass (Prod.fst ⁻¹' S) at H
  simpa only [stripeOpp_fst] using H

private def stripeChart (p : ℝ × ℝ) : ℝ × ℝ := (1-p.1-p.2,p.1)

private lemma stripeChart_preserves : MeasurePreserving stripeChart volume volume := by
  have H : MeasurePreserving (fun p : ℝ × ℝ => (p.1,1-p.1-p.2)) volume volume := by
    apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun a b : ℝ => 1-a-b)
    · change Measurable (fun p : ℝ × ℝ => 1-p.1-p.2)
      fun_prop
    · filter_upwards with a
      exact ((measurePreserving_add_left (volume : Measure ℝ) (1-a)).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))).map_eq
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).comp H

private lemma stripeMass_X_le (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    stripeMass ((fun p : StripeSpace => (p.1.1+p.1.2,p.2)) ⁻¹' S) ≤ volume S := by
  have hm := stripeChart_preserves.measurable hS
  calc
    _ = stripeMass ((fun p : StripeSpace => (p.2,1-p.1.1-p.1.2-p.2)) ⁻¹'
        (stripeChart ⁻¹' S)) := by
      congr 1
      ext p
      change (p.1.1+p.1.2,p.2) ∈ S ↔ (1-p.2-(1-p.1.1-p.1.2-p.2),p.2) ∈ S
      ring_nf
    _ = stripeMass (Prod.fst ⁻¹' (stripeChart ⁻¹' S)) := stripeOpp_mass _ hm
    _ ≤ volume (stripeChart ⁻¹' S) := stripeMass_pair_le _ hm
    _ = _ := stripeChart_preserves.measure_preimage hS.nullMeasurableSet

private def stripeTriangle : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioc 0 (1/2) ∧ p.2 ∈ Ico 0 (1/2-p.1)}

private lemma stripeTriangle_meas : MeasurableSet stripeTriangle := by
  have H : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioc 0 (1/2 : ℝ)} :=
    measurable_fst measurableSet_Ioc
  have H₀ : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have H₁ : MeasurableSet {p : ℝ × ℝ | p.2 < 1/2-p.1} :=
    measurableSet_lt measurable_snd (measurable_const.sub measurable_fst)
  exact H.inter (H₀.inter H₁)

private lemma stripeTriangle_volume : volume stripeTriangle = ENNReal.ofReal (1/8) := by
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply stripeTriangle_meas]
  have F : ∀ a : ℝ, volume (Prod.mk a ⁻¹' stripeTriangle) =
      (Ioc (0:ℝ) (1/2)).indicator (fun a => ENNReal.ofReal (1/2-a)) a := by
    intro a
    by_cases ha : a ∈ Ioc (0:ℝ) (1/2)
    · rw [indicator_of_mem ha]
      have h : Prod.mk a ⁻¹' stripeTriangle = Ico 0 (1/2-a) := by
        ext t
        change (_ ∧ _) ↔ _
        simp only [ha,true_and]
      rw [h,Real.volume_Ico,sub_zero]
    · rw [indicator_of_notMem ha]
      have h : Prod.mk a ⁻¹' stripeTriangle = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun x hx => ha hx.1)
      rw [h,measure_empty]
  simp_rw [F]
  rw [lintegral_indicator measurableSet_Ioc]
  have H₀ : IntervalIntegrable (fun _ : ℝ => (1/2:ℝ)) volume 0 (1/2) :=
    continuous_const.intervalIntegrable _ _
  have H₁ : IntervalIntegrable (fun a : ℝ => a) volume 0 (1/2) :=
    continuous_id.intervalIntegrable _ _
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) (1/2))] (fun a : ℝ => 1/2-a) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := 0) (b := 1/2))] with a ha using sub_nonneg.mpr ha.2
  rw [← ofReal_integral_eq_lintegral_ofReal (H₀.sub H₁).1 hn,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2),
    intervalIntegral.integral_sub H₀ H₁, intervalIntegral.integral_const, integral_id]
  norm_num [smul_eq_mul]

private lemma stripeMass_lower : ENNReal.ofReal (1/4) ≤ stripeMass univ := by
  let A : Set StripeSpace := Prod.fst ⁻¹' stripeTriangle
  let B : Set StripeSpace :=
    (fun p => (p.2,1-p.1.1-p.1.2-p.2)) ⁻¹' stripeTriangle
  have hpair : stripeMass A = volume stripeTriangle := by
    rw [show A = Prod.fst ⁻¹' stripeTriangle by rfl, stripeMass_pair _ stripeTriangle_meas,
      ← setLIntegral_one stripeTriangle]
    apply setLIntegral_congr_fun stripeTriangle_meas
    intro p hp
    exact stripeLen_pair_eq hp.1.1.le hp.2.1 (by linarith [hp.2.2])
  have hopp : stripeMass B = volume stripeTriangle :=
    (stripeOpp_mass _ stripeTriangle_meas).trans hpair
  have hd : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    have H := hp.2.2
    have J := hq.2.2
    change p.1.2 < 1/2-p.1.1 at H
    change 1-p.1.1-p.1.2-p.2 < 1/2-p.2 at J
    linarith
  have hm : MeasurableSet B :=
    (show Continuous (fun p : StripeSpace => (p.2,1-p.1.1-p.1.2-p.2)) by
      fun_prop).measurable stripeTriangle_meas
  calc
    ENNReal.ofReal (1/4) = ENNReal.ofReal (1/8) + ENNReal.ofReal (1/8) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    _ = stripeMass A + stripeMass B := by rw [hpair,hopp,stripeTriangle_volume]
    _ = stripeMass (A ∪ B) := (measure_union hd hm).symm
    _ ≤ _ := measure_mono (subset_univ _)

theorem folded_tetrahedron_four_stripes
    (C X U V : Set (ℝ × ℝ)) (hC : MeasurableSet C) (hX : MeasurableSet X)
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hcover : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c ≤ 1 →
      (a,b) ∈ C ∨ (a+b,c) ∈ X ∨ (a,c) ∈ U ∨ (b,c) ∈ V) :
    ENNReal.ofReal (1/4) ≤ volume C + (volume X + (volume U + volume V)) := by
  let A : Set StripeSpace := Prod.fst ⁻¹' C
  let B : Set StripeSpace := (fun p => (p.1.1+p.1.2,p.2)) ⁻¹' X
  let F : Set StripeSpace := (fun p => (p.1.1,p.2)) ⁻¹' U
  let G : Set StripeSpace := (fun p => (p.1.2,p.2)) ⁻¹' V
  have hsub : stripeBox (1/2) ⊆ stripeBox 1 := by
    have L : Icc (0:ℝ) (1/2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
    exact fun _ hp => ⟨L hp.1,L hp.2.1,L hp.2.2.1,L hp.2.2.2⟩
  have hs : stripeMass univ = stripeMass (stripeBox 1) := by
    simp only [stripeMass, Measure.add_apply, Measure.restrict_apply_univ,
      Measure.restrict_apply (stripeBox_meas 1), inter_self, inter_eq_right.mpr hsub]
  have hc : stripeBox 1 ⊆ A ∪ (B ∪ (F ∪ G)) := by
    intro p hp
    exact hcover _ _ _ hp.1.1 hp.2.1.1 hp.2.2.1.1 (by linarith [hp.2.2.2.1])
  have hu : stripeMass F ≤ volume U :=
    (stripeSym_apply stripeBC_sym (measurable_fst hU)).le.trans (stripeMass_pair_le U hU)
  have hv : stripeMass G ≤ volume V :=
    (stripeSym_apply (stripeSym_comp stripeBC_sym stripeAB_sym) (measurable_fst hV)).le.trans
      (stripeMass_pair_le V hV)
  calc
    _ ≤ stripeMass (stripeBox 1) := hs ▸ stripeMass_lower
    _ ≤ stripeMass (A ∪ (B ∪ (F ∪ G))) := measure_mono hc
    _ ≤ stripeMass A + (stripeMass B + (stripeMass F + stripeMass G)) := by
      exact (measure_union_le _ _).trans (add_le_add le_rfl
        ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))))
    _ ≤ _ := add_le_add (stripeMass_pair_le C hC)
      (add_le_add (stripeMass_X_le X hX) (add_le_add hu hv))



end Problem
