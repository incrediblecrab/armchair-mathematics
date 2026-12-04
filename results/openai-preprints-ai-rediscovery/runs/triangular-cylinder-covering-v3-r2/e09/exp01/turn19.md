```lean
open scoped ENNReal

namespace BipyramidOverlap

def bary (z : ℝ × ℝ) : Fin 3 → ℝ := ![z.1, z.2, 1-z.1-z.2]

def equator : Set (ℝ × ℝ) := {z | ∀ i, 0 ≤ bary z i}

def poleShadow (p : Fin 3 → ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ t ∈ Icc (0 : ℝ) 1, ∀ i, t*p i ≤ bary z i}

def edgeFan (a b : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc a 0 ∧ z.2 ∈ Icc ((z.1/a)*b) (1-z.1/a+(z.1/a)*b)}

def fanChart (i : Fin 3) (z : ℝ × ℝ) : ℝ × ℝ :=
  ![z, z.swap, (1-z.1-z.2,z.1)] i

private def second (i : Fin 3) : Fin 3 := ![1,0,0] i
private def third (i : Fin 3) : Fin 3 := ![2,2,1] i

private noncomputable def fanPiece (p : Fin 3 → ℝ) (i : Fin 3) : Set (ℝ × ℝ) :=
  if p i < 0 then fanChart i ⁻¹' edgeFan (p i) (p (second i)) else ∅

theorem visible_edge_cover (p x : Fin 3 → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : ∀ i, t*p i ≤ x i)
    (hout : ∃ i, x i < 0) :
    ∃ i, p i < 0 ∧ ∃ s ∈ Icc (0 : ℝ) 1,
      x i = s*p i ∧ ∀ j, s*p j ≤ x j := by
  classical
  let N := Finset.univ.filter (fun i => x i < 0)
  have memN (i : Fin 3) : i ∈ N ↔ x i < 0 := by simp [N]
  obtain ⟨i₀,hi₀⟩ := hout
  have hn : N.Nonempty := ⟨i₀, (memN _).mpr hi₀⟩
  have negP (i : Fin 3) (hi : i ∈ N) : p i < 0 := by
    by_contra! h
    exact (not_lt_of_ge ((mul_nonneg ht h).trans (hx i))) ((memN _).mp hi)
  let ratio := fun i : Fin 3 => (-x i)/(-p i)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image N ratio hn
  have hp := negP i hi
  have hs : 0 ≤ ratio i := div_nonneg (by linarith [(memN _).mp hi]) (by linarith)
  have hst : ratio i ≤ t := (div_le_iff₀ (neg_pos.mpr hp)).mpr (by linarith [hx i])
  refine ⟨i, hp, ratio i, ⟨hs,hst.trans ht'⟩, ?_, ?_⟩
  · have H : ratio i * (-p i) = -x i := div_mul_cancel₀ _ (neg_ne_zero.mpr hp.ne)
    linarith only [H]
  · intro j
    by_cases hj : j ∈ N
    · have H := (div_le_iff₀ (neg_pos.mpr (negP j hj))).mp (hmax j hj)
      linarith only [H]
    · have hpos : 0 ≤ x j := le_of_not_gt (fun h => hj ((memN _).mpr h))
      rcases le_total (p j) 0 with h | h
      · exact (mul_nonpos_of_nonneg_of_nonpos hs h).trans hpos
      · exact (mul_le_mul_of_nonneg_right hst h).trans (hx j)

theorem edgeFan_measurable (a b : ℝ) : MeasurableSet (edgeFan a b) := by
  change MeasurableSet ((Prod.fst ⁻¹' Icc a (0 : ℝ)) ∩
    ({z : ℝ × ℝ | (z.1/a)*b ≤ z.2} ∩ {z | z.2 ≤ 1-z.1/a+(z.1/a)*b}))
  exact (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_le (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop)))

theorem edgeFan_area (a b : ℝ) (ha : a < 0) :
    volume (edgeFan a b) = ENNReal.ofReal ((-a)/2) := by
  have fiber (z : ℝ) : volume (Prod.mk z ⁻¹' edgeFan a b) =
      (Icc a 0).indicator (fun z => ENNReal.ofReal (1-z/a)) z := by
    by_cases hz : z ∈ Icc a 0
    · rw [indicator_of_mem hz]
      have he : Prod.mk z ⁻¹' edgeFan a b = Icc ((z/a)*b) (1-z/a+(z/a)*b) := by
        ext y
        exact and_iff_right hz
      rw [he, Real.volume_Icc]
      congr 1
      ring
    · have he : Prod.mk z ⁻¹' edgeFan a b = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun _ hy => hz hy.1)
      rw [he, measure_empty, indicator_of_notMem hz]
  have hi : IntegrableOn (fun z : ℝ => 1-z/a) (Icc a 0) volume :=
    (by fun_prop : Continuous (fun z : ℝ => 1-z/a)).continuousOn.integrableOn_compact isCompact_Icc
  have hn : ∀ᵐ z ∂volume.restrict (Icc a 0), 0 ≤ 1-z/a := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc a 0) measurableSet_Icc] with z hz
    have H : (-z)/(-a) ≤ 1 := (div_le_iff₀ (neg_pos.mpr ha)).mpr (by linarith [hz.1])
    simpa only [neg_div_neg_eq, sub_nonneg] using H
  have hv : (∫ z in Icc a 0, 1-z/a) = (-a)/2 := by
    have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a 0 := intervalIntegrable_const
    have hd : IntervalIntegrable (fun z : ℝ => z/a) volume a 0 :=
      (by fun_prop : Continuous (fun z : ℝ => z/a)).intervalIntegrable _ _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.le,
      intervalIntegral.integral_sub hc hd, intervalIntegral.integral_const,
      intervalIntegral.integral_div, integral_id]
    simp only [smul_eq_mul]
    field_simp [ha.ne] <;> ring
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply (edgeFan_measurable a b)]
  simp_rw [fiber]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hi hn, hv]

theorem fanChart_area (i : Fin 3) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    volume (fanChart i ⁻¹' S) = volume S := by
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact Measure.measurePreserving_swap
  have flip (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
      volume ((fun z : ℝ × ℝ => (z.1,1-z.1-z.2)) ⁻¹' B) = volume B := by
    have hm : Measurable (fun z : ℝ × ℝ => (z.1,1-z.1-z.2)) := by fun_prop
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply (hB.preimage hm), Measure.prod_apply hB]
    apply lintegral_congr
    intro x
    have ref : MeasurePreserving (fun y : ℝ => (1-x)-y) volume volume :=
      Measure.measurePreserving_sub_left volume (1-x)
    exact ref.measure_preimage (hB.preimage (by fun_prop : Measurable (Prod.mk x))).nullMeasurableSet
  fin_cases i
  · rfl
  · exact hsw.measure_preimage hS.nullMeasurableSet
  · change volume ((fun z : ℝ × ℝ => (z.1,1-z.1-z.2)) ⁻¹' (Prod.swap ⁻¹' S)) = volume S
    exact (flip _ (hS.preimage hsw.measurable)).trans (hsw.measure_preimage hS.nullMeasurableSet)

theorem equator_area : volume equator = ENNReal.ofReal (1/2 : ℝ) := by
  have hneg : MeasurePreserving (fun x : ℝ => -x) volume volume := by
    have H : MeasurePreserving (fun x : ℝ => (0 : ℝ)-x) volume volume :=
      Measure.measurePreserving_sub_left volume 0
    simpa only [zero_sub] using H
  have href : MeasurePreserving (fun z : ℝ × ℝ => (-z.1,z.2)) volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    have hid : MeasurePreserving (id : ℝ → ℝ) volume volume := ⟨measurable_id, Measure.map_id⟩
    exact hneg.prod hid
  have he : equator = (fun z : ℝ × ℝ => (-z.1,z.2)) ⁻¹' edgeFan (-1) 0 := by
    ext z
    change (∀ i, 0 ≤ bary z i) ↔
      ((-1 : ℝ) ≤ -z.1 ∧ -z.1 ≤ 0) ∧
        (-z.1/(-1))*0 ≤ z.2 ∧ z.2 ≤ 1-(-z.1/(-1))+(-z.1/(-1))*0
    simp only [neg_div_neg_eq, div_one, mul_zero, add_zero]
    constructor
    · intro H
      have hx : 0 ≤ z.1 := H 0
      have hy : 0 ≤ z.2 := H 1
      have hz : 0 ≤ 1-z.1-z.2 := H 2
      exact ⟨⟨by linarith, by linarith⟩, hy, by linarith⟩
    · rintro ⟨⟨_,hx⟩,hy,hz⟩ i
      fin_cases i
      · change 0 ≤ z.1
        linarith
      · exact hy
      · change 0 ≤ 1-z.1-z.2
        linarith
  rw [he, href.measure_preimage (edgeFan_measurable _ _).nullMeasurableSet,
    edgeFan_area _ _ (by norm_num)]
  norm_num

theorem two_pole_shadow_area (p q : Fin 3 → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    volume (poleShadow p ∪ poleShadow q) ≤
      ENNReal.ofReal ((1 + ∑ i, max (-p i) 0 + ∑ i, max (-q i) 0)/2) := by
  classical
  have perm (P : Fin 3 → ℝ) (i : Fin 3) :
      P i + P (second i) + P (third i) = ∑ j, P j := by
    fin_cases i <;> simp [second, third, Fin.sum_univ_three] <;> ring
  have cover (P : Fin 3 → ℝ) (H : ∑ i, P i = 1) :
      poleShadow P ⊆ equator ∪ ⋃ i, fanPiece P i := by
    rintro z ⟨t, ht, htP⟩
    by_cases hz : z ∈ equator
    · exact Or.inl hz
    · change ¬ ∀ i, 0 ≤ bary z i at hz
      push_neg at hz
      obtain ⟨i, hi, s, hs, hsi, hrest⟩ := visible_edge_cover P (bary z) t ht.1 ht.2 htP hz
      refine Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)
      rw [fanPiece, if_pos hi]
      change fanChart i z ∈ edgeFan (P i) (P (second i))
      have hc : fanChart i z = (bary z i, bary z (second i)) := by
        fin_cases i <;> rfl
      have hsum : ∑ j, bary z j = 1 := by simp [Fin.sum_univ_three, bary]
      have hratio : bary z i / P i = s := (div_eq_iff hi.ne).mpr hsi
      rw [hc]
      change bary z i ∈ Icc (P i) 0 ∧
        bary z (second i) ∈ Icc ((bary z i / P i)*P (second i))
          (1 - bary z i / P i + (bary z i / P i)*P (second i))
      rw [hratio]
      have hlow := mul_le_mul_of_nonpos_right hs.2 hi.le
      have hup := mul_nonpos_of_nonneg_of_nonpos hs.1 hi.le
      have hP := (perm P i).trans H
      have hzsum := (perm (bary z) i).trans hsum
      refine ⟨⟨by linarith only [hsi,hlow], by linarith only [hsi,hup]⟩, hrest _, ?_⟩
      nlinarith only [hsi, hzsum, hrest (third i), congrArg (fun u : ℝ => s*u) hP]
  have cost (P : Fin 3 → ℝ) (i : Fin 3) :
      volume (fanPiece P i) = ENNReal.ofReal (max (-P i) 0 / 2) := by
    rcases lt_or_ge (P i) 0 with hi | hi
    · rw [fanPiece, if_pos hi, fanChart_area _ _ (edgeFan_measurable _ _), edgeFan_area _ _ hi,
        max_eq_left (neg_nonneg.mpr hi.le)]
    · simp [fanPiece, not_lt.mpr hi, max_eq_right (neg_nonpos.mpr hi)]
  have sumcost (P : Fin 3 → ℝ) : volume (⋃ i, fanPiece P i) ≤
      ENNReal.ofReal ((∑ i, max (-P i) 0)/2) := by
    calc
      _ ≤ ∑ i, volume (fanPiece P i) := measure_iUnion_fintype_le _ _
      _ = _ := by
        simp_rw [cost]
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have sub : poleShadow p ∪ poleShadow q ⊆
      (equator ∪ ⋃ i, fanPiece p i) ∪ ⋃ i, fanPiece q i := by
    intro z hz
    rcases hz with h | h
    · exact Or.inl (cover p hp h)
    · rcases cover q hq h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  calc
    _ ≤ _ := measure_mono sub
    _ ≤ volume (equator ∪ ⋃ i, fanPiece p i) + volume (⋃ i, fanPiece q i) :=
      measure_union_le _ _
    _ ≤ (volume equator + volume (⋃ i, fanPiece p i)) + volume (⋃ i, fanPiece q i) :=
      add_le_add (measure_union_le _ _) le_rfl
    _ ≤ (volume equator + ENNReal.ofReal ((∑ i, max (-p i) 0)/2)) +
        ENNReal.ofReal ((∑ i, max (-q i) 0)/2) :=
      add_le_add (add_le_add le_rfl (sumcost p)) (sumcost q)
    _ = _ := by
      rw [equator_area, ← ENNReal.ofReal_add (by norm_num) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

noncomputable def posSum (a : Fin 3 → ℝ) : ℝ := ∑ i, max (a i) 0

-- This is the same F as in the overlap tent, in the same area chart.
theorem shadow_le_tent_index (a b : Fin 3 → ℝ) (h k : ℝ)
    (hh : 0 < h) (hk : 0 < k)
    (ha : ∑ i, a i = 1/h) (hb : ∑ i, b i = -1/k) :
    volume (poleShadow (fun i => h*a i) ∪ poleShadow (fun i => -k*b i)) ≤
      ENNReal.ofReal ((h*posSum a + k*posSum b)/2) := by
  have hp : ∑ i, h*a i = 1 := by rw [← Finset.mul_sum, ha]; field_simp
  have hq : ∑ i, -k*b i = 1 := by rw [← Finset.mul_sum, hb]; field_simp
  have eA (i : Fin 3) : h*a i + max (-(h*a i)) 0 = h * max (a i) 0 := by
    rcases le_total 0 (a i) with hi | hi
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr (mul_nonneg hh.le hi)), add_zero]
    · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hh.le hi))]
      ring
  have eB (i : Fin 3) : max (-(-k*b i)) 0 = k * max (b i) 0 := by
    rw [neg_mul, neg_neg]
    rcases le_total 0 (b i) with hi | hi
    · rw [max_eq_left hi, max_eq_left (mul_nonneg hk.le hi)]
    · rw [max_eq_right hi, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hk.le hi), mul_zero]
  have HA : 1 + ∑ i, max (-(h*a i)) 0 = h*posSum a := by
    calc
      _ = ∑ i, (h*a i + max (-(h*a i)) 0) := by rw [Finset.sum_add_distrib, hp]
      _ = _ := by simp only [eA, posSum, Finset.mul_sum]
  have HB : (∑ i, max (-(-k*b i)) 0) = k*posSum b := by
    simp only [eB, posSum, Finset.mul_sum]
  simpa only [HA, HB] using two_pole_shadow_area _ _ hp hq

end BipyramidOverlap
```
