```lean
open scoped ENNReal

noncomputable def incidentCost (B : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ((fun q : ℝ × ℝ => (q.1, q.1 * q.2)) ⁻¹' B).indicator
    (fun q => ENNReal.ofReal q.1) p

theorem incidentCost_measurable {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    Measurable (incidentCost B) := by
  apply Measurable.indicator
  · fun_prop
  · apply hB.preimage
    fun_prop

theorem incidentCost_integral {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    (∫⁻ p, incidentCost B p) ≤ volume B := by
  rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ (incidentCost_measurable hB).aemeasurable,
    Measure.prod_apply hB]
  apply lintegral_mono
  intro x
  let S := Prod.mk x ⁻¹' B
  have hS : MeasurableSet S := hB.preimage (by fun_prop)
  have he : (fun y : ℝ => incidentCost B (x,y)) =
      ((fun y : ℝ => x*y) ⁻¹' S).indicator (fun _ => ENNReal.ofReal x) := by
    funext y
    by_cases h : (x,x*y) ∈ B <;> simp [incidentCost, S, Set.indicator, h]
  change (∫⁻ y : ℝ, incidentCost B (x,y)) ≤ volume S
  rw [he, lintegral_indicator (hS.preimage (by fun_prop)), setLIntegral_const]
  by_cases hx : 0 < x
  · rw [Real.volume_preimage_mul_left (ne_of_gt hx), abs_of_pos (inv_pos.mpr hx),
      ← mul_assoc, ← ENNReal.ofReal_mul hx.le, mul_inv_cancel₀ (ne_of_gt hx)]
    simp
  · simp [ENNReal.ofReal_of_nonpos (le_of_not_gt hx)]

theorem incidentCost_integral_swap {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    (∫⁻ p : ℝ × ℝ, incidentCost B p.swap) ≤ volume B := by
  have he : (∫⁻ p : ℝ × ℝ, incidentCost B p.swap) = ∫⁻ p, incidentCost B p := by
    rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod_swap]
  rw [he]
  exact incidentCost_integral hB

theorem incidentSheet_height {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    max 0 (x+y-1) ≤ x*y ∧ x*y ≤ min x y := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  constructor
  · apply max_le (mul_nonneg hx0 hy0)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)]
  · apply le_min
    · nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hy1)]
    · nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hx1)]

def incidentLayers : Set (ℝ × (ℝ × ℝ)) :=
  {q | q.2.1 ∈ Icc q.1 1 ∧ q.2.2 ∈ Icc q.1 1}

theorem incidentLayers_measurable : MeasurableSet incidentLayers := by
  change MeasurableSet (({q : ℝ × (ℝ × ℝ) | q.1 ≤ q.2.1} ∩ {q | q.2.1 ≤ 1}) ∩
    ({q | q.1 ≤ q.2.2} ∩ {q | q.2.2 ≤ 1}))
  apply MeasurableSet.inter <;> apply MeasurableSet.inter <;> apply measurableSet_le <;> fun_prop

noncomputable def incidentLevelMeasure : Measure ℝ := volume.restrict (Icc (0:ℝ) (1/2))

theorem incidentLayers_mass :
    (incidentLevelMeasure.prod volume) incidentLayers = ENNReal.ofReal (7/24:ℝ) := by
  rw [Measure.prod_apply incidentLayers_measurable]
  calc
    _ = ∫⁻ s : ℝ in Icc (0:ℝ) (1/2), ENNReal.ofReal ((1-s)^2) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (s := Icc (0:ℝ) (1/2)) measurableSet_Icc] with s hs
      change volume ((Icc s 1) ×ˢ (Icc s 1)) = ENNReal.ofReal ((1-s)^2)
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc, pow_two,
        ENNReal.ofReal_mul (by linarith [hs.2] : 0 ≤ 1-s)]
    _ = _ := by
      have hi : IntegrableOn (fun s : ℝ => (1-s)^2) (Icc (0:ℝ) (1/2)) :=
        (show Continuous (fun s : ℝ => (1-s)^2) by fun_prop).integrableOn_Icc
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall (fun s => sq_nonneg (1-s))),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
      rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s^2) 1, integral_pow]
      norm_num

theorem incidentGraph_area (X Y Z : Set (ℝ × ℝ))
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hZ : MeasurableSet Z)
    (cover : ∀ x y : ℝ, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 →
      (x,x*y) ∈ X ∨ (y,x*y) ∈ Y ∨ (x,y) ∈ Z) :
    ENNReal.ofReal (7/24:ℝ) ≤ volume X + volume Y + ENNReal.ofReal (1/2:ℝ) * volume Z := by
  letI : SFinite incidentLevelMeasure := by unfold incidentLevelMeasure; infer_instance
  let F : ℝ × ℝ → ℝ≥0∞ := Z.indicator (fun _ => ENNReal.ofReal (1/2:ℝ))
  have hswap : Measurable (fun p : ℝ × ℝ => incidentCost Y p.swap) :=
    (incidentCost_measurable hY).comp (by fun_prop)
  have hsum : Measurable (fun p : ℝ × ℝ => incidentCost X p + incidentCost Y p.swap) :=
    (incidentCost_measurable hX).add hswap
  have hF : (∫⁻ p, F p) = ENNReal.ofReal (1/2:ℝ) * volume Z :=
    (lintegral_indicator hZ _).trans (setLIntegral_const _ _)
  rw [← incidentLayers_mass, Measure.prod_apply_symm incidentLayers_measurable]
  calc
    _ ≤ ∫⁻ p : ℝ × ℝ, incidentCost X p + incidentCost Y p.swap + F p := by
      apply lintegral_mono
      intro p
      let S := ((fun s : ℝ => (s,p)) ⁻¹' incidentLayers) ∩ Icc 0 (1/2)
      change volume.restrict (Icc (0:ℝ) (1/2)) ((fun s : ℝ => (s,p)) ⁻¹' incidentLayers) ≤ _
      rw [Measure.restrict_apply (incidentLayers_measurable.preimage (by fun_prop))]
      change volume S ≤ _
      have bound {t : ℝ} (ht : S ⊆ Icc 0 t) : volume S ≤ ENNReal.ofReal t :=
        (measure_mono ht).trans_eq (by simp [Real.volume_Icc])
      by_cases hn : S.Nonempty
      · obtain ⟨s, hs⟩ := hn
        have hx : p.1 ∈ Icc (0:ℝ) 1 := ⟨hs.2.1.trans hs.1.1.1, hs.1.1.2⟩
        have hy : p.2 ∈ Icc (0:ℝ) 1 := ⟨hs.2.1.trans hs.1.2.1, hs.1.2.2⟩
        rcases cover _ _ hx hy with hh | hh | hh
        · have hb := bound (t := p.1) (fun u hu => ⟨hu.2.1, hu.1.1.1⟩)
          have hc : volume S ≤ incidentCost X p := by
            simpa [incidentCost, Set.indicator, hh] using hb
          simpa using add_le_add (add_le_add hc (show 0 ≤ incidentCost Y p.swap from bot_le))
            (show 0 ≤ F p from bot_le)
        · have hb := bound (t := p.2) (fun u hu => ⟨hu.2.1, hu.1.2.1⟩)
          have hc : volume S ≤ incidentCost Y p.swap := by
            simpa [incidentCost, Set.indicator, mul_comm p.2 p.1, hh] using hb
          simpa using add_le_add (add_le_add (show 0 ≤ incidentCost X p from bot_le) hc)
            (show 0 ≤ F p from bot_le)
        · have hb := bound (t := 1/2) (fun u hu => hu.2)
          have hc : volume S ≤ F p := by simpa [F, Set.indicator, hh] using hb
          simpa using add_le_add (show 0 ≤ incidentCost X p + incidentCost Y p.swap from bot_le) hc
      · simp [Set.not_nonempty_iff_eq_empty.mp hn]
    _ = (∫⁻ p, incidentCost X p) + (∫⁻ p : ℝ × ℝ, incidentCost Y p.swap) + ∫⁻ p, F p := by
      rw [lintegral_add_left hsum F, lintegral_add_left (incidentCost_measurable hX)
        (fun p : ℝ × ℝ => incidentCost Y p.swap)]
    _ ≤ _ := add_le_add (add_le_add (incidentCost_integral hX) (incidentCost_integral_swap hY)) hF.le

theorem incidentSheet_area (X Y Z : Set (ℝ × ℝ))
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hZ : MeasurableSet Z)
    (cover : ∀ x y z : ℝ, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 →
      max 0 (x+y-1) ≤ z → z ≤ min x y → (x,z) ∈ X ∨ (y,z) ∈ Y ∨ (x,y) ∈ Z) :
    ENNReal.ofReal (7/24:ℝ) ≤ volume X + volume Y + ENNReal.ofReal (1/2:ℝ) * volume Z := by
  apply incidentGraph_area X Y Z hX hY hZ
  intro x y hx hy
  exact cover x y (x*y) hx hy (incidentSheet_height hx hy).1 (incidentSheet_height hx hy).2

theorem incidentSheet_real_bound {a b c : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (h : ENNReal.ofReal (7/24:ℝ) ≤ a + b + ENNReal.ofReal (1/2:ℝ) * c) :
    (7/24:ℝ) ≤ a.toReal + b.toReal + c.toReal / 2 := by
  have hab := ENNReal.add_ne_top.mpr ⟨ha,hb⟩
  have hmc := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top : ENNReal.ofReal (1/2:ℝ) ≠ ⊤) hc
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hab,hmc⟩) h
  rw [ENNReal.toReal_add hab hmc, ENNReal.toReal_add ha hb, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 7/24)] at hh
  linarith

theorem incidentSheet_affine_cost (a b c d D u v w : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d) (hD : 0 < D)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (huD : u ≤ D) (hvD : v ≤ D) (hwD : w ≤ 2*D)
    (h : 7/24 ≤ a + b + c/2) :
    7*d/(24*D) ≤ d/u*a + d/v*b + d/w*c := by
  calc
    7*d/(24*D) = d/D*(7/24) := by field_simp
    _ ≤ d/D*(a+b+c/2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = d/D*a + d/D*b + d/(2*D)*c := by field_simp
    _ ≤ _ := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hd.le hu huD) ha)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hd.le hv hvD) hb))
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hd.le hw hwD) hc)

theorem incidentSheet_mem_affine {K : Set Space} (hK : Convex ℝ K) {o a b c : Space}
    (ho : o ∈ K) (ha : o+a ∈ K) (hb : o+b ∈ K) (hc : o+a+b+c ∈ K)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    o + x • a + y • b + (x*y) • c ∈ K := by
  have h0 := hK ho ha (sub_nonneg.mpr hx.2) hx.1 (by ring : 1-x+x=1)
  have h1 := hK hb hc (sub_nonneg.mpr hx.2) hx.1 (by ring : 1-x+x=1)
  have hh := hK h0 h1 (sub_nonneg.mpr hy.2) hy.1 (by ring : 1-y+y=1)
  convert hh using 1 <;> module

theorem incidentSheet_transverse_preimage (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h0 : M 0 2 = 0) (h1 : M 1 2 = 0) (hm : M.det ≠ 0)
    (B : Set VoxelPlane) (hB : MeasurableSet B) :
    let N : Matrix (Fin 2) (Fin 2) ℝ := M.submatrix Fin.castSucc Fin.castSucc
    volume (N.toLin' ⁻¹' B) = ENNReal.ofReal (|M 2 2| / |M.det|) * volume B := by
  intro N
  have he : M.det = N.det * M 2 2 := by
    rw [Matrix.det_fin_two, Matrix.det_fin_three]
    change _ = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * M 2 2
    rw [h0,h1]
    ring
  have hp : N.det * M 2 2 ≠ 0 := he ▸ hm
  obtain ⟨hn,hz⟩ := mul_ne_zero_iff.mp hp
  rw [voxel_preimage_volume N B hB hn]
  have hratio : |N.det⁻¹| = |M 2 2| / |M.det| := by
    rw [he, abs_inv, abs_mul]
    field_simp [abs_ne_zero.mpr hn, abs_ne_zero.mpr hz]
  rw [hratio]

theorem incidentPlane_isometry_area (f : EuclideanSpace ℝ (Fin 2) → Space)
    (hf : Isometry f) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Measure.euclideanHausdorffMeasure 2 (f '' S) = volume S := by
  rw [hf.euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

theorem incidentTrimmed_mass :
    (1/8:ℝ)*(1-1/8)^2 + (∫ s : ℝ in (1/8:ℝ)..(1/2:ℝ), (1-s)^2) = 71/256 := by
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s^2) 1, integral_pow]
  norm_num

private theorem incident_abs_product (k t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |k*t| ≤ |k| := by
  rw [abs_mul, abs_of_nonneg ht.1]
  simpa using mul_le_mul_of_nonneg_left ht.2 (abs_nonneg k)

theorem incidentTilt_edge {x y b c m : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : 1/8 ≤ y) (hm0 : 0 ≤ m) (hm : m ≤ y) (h : |b| + |c| ≤ 1/128) :
    (12/13:ℝ)*m*(1+|b|+2*|c|) ≤ y + b*x - c := by
  have hcost : 1+|b|+2*|c| ≤ 65/64 := by linarith [abs_nonneg b]
  have hw := mul_le_mul_of_nonneg_left hcost hm0
  have he : -(1/128:ℝ) ≤ b*x-c := by
    linarith [incident_abs_product b x hx, neg_abs_le (b*x), le_abs_self c]
  nlinarith only [hw, hm, hy, he]

theorem incidentTilt_vertical {x y a b m : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hm0 : 0 ≤ m) (hm : m ≤ 1/2) (h : |a| + |b| ≤ 1/128) :
    (12/13:ℝ)*m*(|a|+|b|+2) ≤ 1-a*y-b*x := by
  have hcost : |a|+|b|+2 ≤ 257/128 := by linarith
  have hw := mul_le_mul_of_nonneg_left hcost hm0
  have herr := (add_le_add ((le_abs_self (a*y)).trans (incident_abs_product a y hy))
    ((le_abs_self (b*x)).trans (incident_abs_product b x hx))).trans h
  nlinarith only [hw, hm, herr]

theorem incidentTilt_secant (x₀ y₀ x₁ y₁ a b c t : ℝ) (hx : x₁-x₀=t*a)
    (hy : y₁-y₀=t*b) (hz : x₁*y₁-x₀*y₀=t*c) :
    t*(c-a*((y₁+y₀)/2)-b*((x₁+x₀)/2))=0 := by
  calc
    _ = (x₁*y₁-x₀*y₀) - (x₁-x₀)*((y₁+y₀)/2) - (y₁-y₀)*((x₁+x₀)/2) := by
      rw [hx,hy,hz]
      ring
    _ = 0 := by ring

theorem incidentTilt_strict_margin :
    (1/4:ℝ) < 213/832 ∧ (12/13:ℝ)*(71/256) = 213/832 := by norm_num
```
