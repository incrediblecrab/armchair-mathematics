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
theorem fiberMass_threeDirectionObstruction :
    ∃ f : Fin 3 → ℝ, (∀ i, f i ∈ Icc (0 : ℝ) 1) ∧
      1 ≤ ∑ i, (3 * f i - 2 * f i * Real.sqrt (f i)) ∧
      (∑ i, f i) < 1 / 2 := by
  refine ⟨fun _ => 4 / 25, fun _ => ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hs : Real.sqrt (4 / 25 : ℝ) = 2 / 5 := by
      rw [show (4 / 25 : ℝ) = (2 / 5 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)]
    norm_num [hs, Finset.sum_const]
  · norm_num

namespace SliceReduction

private theorem reflect_bounds {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (hab : a < b) (hx : x ∈ Icc a b) :
    f a + f b ≤ f x + f (a + b - x) ∧
      f x + f (a + b - x) ≤ 2 * f ((a + b) / 2) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hd : 0 < b - a := sub_pos.mpr hab
  let p := (x - a) / (b - a)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have hp' : p ≤ 1 := (div_le_one hd).2 (by linarith [hx.2])
  have he : p * (b - a) = x - a := div_mul_cancel₀ _ hd.ne'
  have h₁ := hf.2 ha hb (sub_nonneg.mpr hp') hp (show 1 - p + p = 1 by ring)
  have h₂ := hf.2 hb ha (sub_nonneg.mpr hp') hp (show 1 - p + p = 1 by ring)
  have hx₁ : (1 - p) * a + p * b = x := by linarith only [he]
  have hx₂ : (1 - p) * b + p * a = a + b - x := by linarith only [he]
  simp only [smul_eq_mul, hx₁, hx₂] at h₁ h₂
  refine ⟨by linarith only [h₁, h₂], ?_⟩
  have hy : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := hf.2 hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul,
    show (1 / 2 : ℝ) * x + 1 / 2 * (a + b - x) = (a + b) / 2 by ring] at h
  linarith only [h]

private theorem reflected_integral {f : ℝ → ℝ} {a b : ℝ}
    (hi : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x => f (a + b - x)) volume a b ∧
    (∫ x in a..b, f x + f (a + b - x)) = 2 * (∫ x in a..b, f x) := by
  have ea : a + b - a = b := by ring
  have eb : a + b - b = a := by ring
  have hr : IntervalIntegrable (fun x => f (a + b - x)) volume a b := by
    simpa only [ea, eb] using (hi.comp_sub_left (a + b)).symm
  refine ⟨hr, ?_⟩
  rw [intervalIntegral.integral_add hi hr,
    intervalIntegral.integral_comp_sub_left f (a + b), eb, ea]
  ring

private theorem lower_integral {f q : ℝ → ℝ} {a b : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (hab : a < b)
    (hi : IntervalIntegrable q volume a b) (h : ∀ x ∈ Icc a b, f x ≤ q x) :
    (b - a) * (f a + f b) ≤ 2 * (∫ x in a..b, q x) := by
  obtain ⟨hr, he⟩ := reflected_integral hi
  have hl := intervalIntegral.integral_mono_on hab.le
    (continuous_const.intervalIntegrable a b) (hi.add hr)
    (fun x hx => ((reflect_bounds hf hab hx).1).trans
      (add_le_add (h x hx) (h _ ⟨by linarith [hx.2], by linarith [hx.1]⟩)))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, he] using hl

private theorem upper_integral {f : ℝ → ℝ} {a b : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (hab : a < b)
    (hi : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x) ≤ (b - a) * f ((a + b) / 2) := by
  obtain ⟨hr, he⟩ := reflected_integral hi
  have hu := intervalIntegral.integral_mono_on hab.le (hi.add hr)
    (continuous_const.intervalIntegrable a b)
    (fun x hx => (reflect_bounds hf hab hx).2)
  simp only [intervalIntegral.integral_const, smul_eq_mul, he] at hu
  linarith only [hu]

theorem profile_budget {ι : Type*} [Nonempty ι] {w : ι → ℝ → ℝ} {q : ℝ → ℝ}
    {a b A : ℝ} (hab : a < b) (hw : ∀ i, ConcaveOn ℝ (Icc a b) (w i))
    (hn : ∀ i t, 0 ≤ w i t) (hi : ∀ i, IntervalIntegrable (w i) volume a b)
    (hA : ∀ i, A ≤ ∫ t in a..b, w i t)
    (hq : Integrable q) (hs : ∀ t ∈ Icc a b, (⨅ i, w i t) ≤ q t) :
    A / 2 ≤ ∫ t in a..b, q t := by
  let g (t : ℝ) := ⨅ i, w i t
  have gn (t : ℝ) : 0 ≤ g t := le_ciInf (fun i => hn i t)
  have gw (i : ι) (t : ℝ) : g t ≤ w i t :=
    ciInf_le (show BddBelow (range (fun j => w j t)) from
      ⟨0, by rintro _ ⟨j, rfl⟩; exact hn j t⟩) i
  have hg : ConcaveOn ℝ (Icc a b) g := by
    refine ⟨convex_Icc a b, ?_⟩
    intro x hx y hy c d hc hd hcd
    apply le_ciInf
    intro i
    exact (add_le_add (mul_le_mul_of_nonneg_left (gw i x) hc)
      (mul_le_mul_of_nonneg_left (gw i y) hd)).trans ((hw i).2 hx hy hc hd hcd)
  let m := (a + b) / 2
  have hm : A / (b - a) ≤ g m := by
    apply le_ciInf
    intro i
    apply (div_le_iff₀ (sub_pos.mpr hab)).2
    simpa only [m, mul_comm (w i ((a + b) / 2)) (b - a)] using
      (hA i).trans (upper_integral (hw i) hab (hi i))
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have sl : Icc a m ⊆ Icc a b := fun _ hx => ⟨hx.1, hx.2.trans hmb.le⟩
  have sr : Icc m b ⊆ Icc a b := fun _ hx => ⟨ham.le.trans hx.1, hx.2⟩
  have il : IntervalIntegrable q volume a m := hq.intervalIntegrable
  have ir : IntervalIntegrable q volume m b := hq.intervalIntegrable
  have hl := lower_integral (hg.subset sl (convex_Icc a m)) ham il
    (fun x hx => hs x (sl hx))
  have hu := lower_integral (hg.subset sr (convex_Icc m b)) hmb ir
    (fun x hx => hs x (sr hx))
  have e := intervalIntegral.integral_add_adjacent_intervals il ir
  nlinarith only [hl, hu, e, (div_le_iff₀ (sub_pos.mpr hab)).1 hm,
    mul_nonneg (sub_nonneg.mpr ham.le) (gn a), mul_nonneg (sub_nonneg.mpr hmb.le) (gn b)]

private theorem fiber_compact {S : Set (ℝ × ℝ)} (hS : IsCompact S) (t : ℝ) :
    IsCompact (Prod.mk t ⁻¹' S) := by
  apply (hS.image continuous_snd).of_isClosed_subset
  · exact hS.isClosed.preimage (continuous_const.prodMk continuous_id)
  · intro y hy
    exact ⟨(t, y), hy, rfl⟩

private theorem fiber_convex {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) (t : ℝ) :
    Convex ℝ (Prod.mk t ⁻¹' S) := by
  intro x hx y hy c d hc hd hcd
  have he : c • (t, x) + d • (t, y) = (t, c • x + d • y) := by
    apply Prod.ext
    · change c * t + d * t = t
      rw [← add_mul, hcd, one_mul]
    · rfl
  change (t, c • x + d • y) ∈ S
  rw [← he]
  exact hS hx hy hc hd hcd

private theorem fiber_interval {S : Set (ℝ × ℝ)} (hk : IsCompact S)
    (hc : Convex ℝ S) {t : ℝ} (ht : t ∈ Prod.fst '' S) :
    ∃ l r : ℝ, l ≤ r ∧ Prod.mk t ⁻¹' S = Icc l r := by
  rcases ht with ⟨⟨t, y⟩, hy, rfl⟩
  have hn : (Prod.mk t ⁻¹' S).Nonempty := ⟨y, hy⟩
  obtain ⟨l, hl⟩ := (fiber_compact hk t).exists_isLeast hn
  obtain ⟨r, hr⟩ := (fiber_compact hk t).exists_isGreatest hn
  refine ⟨l, r, hl.2 hr.1, Subset.antisymm (fun x hx => ⟨hl.2 hx, hr.2 hx⟩) ?_⟩
  exact (fiber_convex hc t).ordConnected.out hl.1 hr.1

private theorem width_concave {S : Set (ℝ × ℝ)} (hk : IsCompact S)
    (hS : Convex ℝ S) {a b : ℝ} (hproj : Icc a b ⊆ Prod.fst '' S) :
    ConcaveOn ℝ (Icc a b) (fun t => volume.real (Prod.mk t ⁻¹' S)) := by
  refine ⟨convex_Icc a b, ?_⟩
  intro t ht u hu c d hc hd hcd
  let v : ℝ := c • t + d • u
  have hv : v ∈ Icc a b := convex_Icc a b ht hu hc hd hcd
  obtain ⟨l, r, hlr, h₁⟩ := fiber_interval hk hS (hproj ht)
  obtain ⟨p, q, hpq, h₂⟩ := fiber_interval hk hS (hproj hu)
  obtain ⟨j, k, hjk, h₃⟩ := fiber_interval hk hS (hproj hv)
  have mix {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc p q) :
      c • x + d • y ∈ Icc j k := by
    have hx' : x ∈ Prod.mk t ⁻¹' S := h₁.symm ▸ hx
    have hy' : y ∈ Prod.mk u ⁻¹' S := h₂.symm ▸ hy
    rw [← h₃]
    exact hS (show (t, x) ∈ S from hx') (show (u, y) ∈ S from hy') hc hd hcd
  have hL := (mix (show l ∈ Icc l r from ⟨le_rfl, hlr⟩)
    (show p ∈ Icc p q from ⟨le_rfl, hpq⟩)).1
  have hR := (mix (show r ∈ Icc l r from ⟨hlr, le_rfl⟩)
    (show q ∈ Icc p q from ⟨hpq, le_rfl⟩)).2
  change c * volume.real (Prod.mk t ⁻¹' S) + d * volume.real (Prod.mk u ⁻¹' S) ≤
    volume.real (Prod.mk v ⁻¹' S)
  rw [h₁, h₂, h₃]
  simp only [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hpq), ENNReal.toReal_ofReal (sub_nonneg.mpr hjk)]
  simp only [smul_eq_mul] at hL hR
  linarith only [hL, hR]

private theorem fiber_fubini {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) :
    Integrable (fun t => volume.real (Prod.mk t ⁻¹' S)) ∧
    (∫ t : ℝ, volume.real (Prod.mk t ⁻¹' S)) = volume.real S := by
  classical
  let F : ℝ × ℝ → ℝ := S.indicator 1
  have hf : Integrable F ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    exact (integrable_indicator_iff hS).2 (integrableOn_const (C := (1 : ℝ)) hfin)
  have e (t : ℝ) : (∫ y : ℝ, F (t, y)) = volume.real (Prod.mk t ⁻¹' S) := by
    have ef : (fun y => F (t, y)) = (Prod.mk t ⁻¹' S).indicator (1 : ℝ → ℝ) := by
      funext y
      by_cases h : (t, y) ∈ S <;> simp [F, Set.indicator, Set.mem_preimage, h]
    rw [ef]
    exact integral_indicator_one (hS.preimage (measurable_const.prodMk measurable_id))
  constructor
  · simpa only [e] using hf.integral_prod_left
  · calc
      _ = ∫ t : ℝ, ∫ y : ℝ, F (t, y) := by simp only [e]
      _ = ∫ z, F z ∂(volume : Measure ℝ).prod volume := (integral_prod F hf).symm
      _ = volume.real S := by
        rw [← Measure.volume_eq_prod ℝ ℝ]
        exact integral_indicator_one hS

theorem planar_area_half_of_slice_bound {ι : Type*} [Nonempty ι]
    {a b A : ℝ} (hab : a < b) (S : ι → Set (ℝ × ℝ))
    (hk : ∀ i, IsCompact (S i)) (hc : ∀ i, Convex ℝ (S i))
    (hp : ∀ i, Prod.fst '' S i = Icc a b) (hA : ∀ i, A ≤ volume.real (S i))
    {n : ℕ} (B : Fin n → Set (ℝ × ℝ)) (hm : ∀ j, MeasurableSet (B j))
    (hf : ∀ j, volume (B j) ≠ ⊤)
    (hs : ∀ t ∈ Icc a b, (⨅ i, volume.real (Prod.mk t ⁻¹' S i)) ≤
      ∑ j, volume.real (Prod.mk t ⁻¹' B j)) :
    A / 2 ≤ ∑ j, volume.real (B j) := by
  classical
  let w (i : ι) (t : ℝ) := volume.real (Prod.mk t ⁻¹' S i)
  let q (t : ℝ) := ∑ j, volume.real (Prod.mk t ⁻¹' B j)
  have fw (i : ι) : Integrable (w i) ∧ (∫ t, w i t) = volume.real (S i) :=
    fiber_fubini (hk i).isClosed.measurableSet (hk i).measure_lt_top.ne
  have ew (i : ι) : (∫ t in a..b, w i t) = volume.real (S i) := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans (fw i).2
    intro t ht
    have e : Prod.mk t ⁻¹' S i = ∅ := by
      apply Subset.antisymm _ (empty_subset _)
      intro y hy
      exact (ht ((hp i) ▸ (show t ∈ Prod.fst '' S i from ⟨(t,y), hy, rfl⟩))).elim
    simp [w, e, Measure.real]
  have sum_fub (s : Finset (Fin n)) :
      Integrable (fun t => ∑ j ∈ s, volume.real (Prod.mk t ⁻¹' B j)) ∧
      (∫ t : ℝ, ∑ j ∈ s, volume.real (Prod.mk t ⁻¹' B j)) = ∑ j ∈ s, volume.real (B j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have h := fiber_fubini (hm j) (hf j)
      simp only [Finset.sum_insert hj]
      exact ⟨h.1.add ih.1, by rw [integral_add h.1 ih.1, h.2, ih.2]⟩
  have iq : Integrable q := (sum_fub Finset.univ).1
  have h := profile_budget (w := w) (q := q) hab
    (fun i => width_concave (hk i) (hc i) (hp i).ge)
    (fun _ _ => ENNReal.toReal_nonneg) (fun i => (fw i).1.intervalIntegrable)
    (fun i => (hA i).trans_eq (ew i).symm) iq hs
  calc
    A / 2 ≤ ∫ t in a..b, q t := h
    _ ≤ ∫ t : ℝ, q t := by
      rw [intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc]
      apply integral_mono (iq.indicator measurableSet_Ioc) iq
      intro x
      by_cases hx : x ∈ Ioc a b
      · simp [hx]
      · simpa [hx] using
          (show 0 ≤ q x from Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg))
    _ = ∑ j, volume.real (B j) := (sum_fub Finset.univ).2

end SliceReduction



end Problem
