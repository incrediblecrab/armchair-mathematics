```lean
open scoped ENNReal

namespace BipyramidOverlap

theorem footprint_mass_le_shift {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K R : Set (X × ℝ)) (W : Set X)
    (hK : MeasurableSet K) (hR : MeasurableSet R) (hW : MeasurableSet W)
    (hRK : R ⊆ K) (hRW : ∀ z ∈ R, z.1 ∈ W)
    (hsec : ∀ x : X, ∃ l u : ℝ, Prod.mk x ⁻¹' K = Icc l u)
    (s : ℝ) (hs : 0 ≤ s) :
    (μ.prod volume) R ≤ ENNReal.ofReal s * μ W +
      (μ.prod volume) (K ∩ (fun z : X × ℝ => (z.1, z.2+s)) ⁻¹' K) := by
  classical
  let D := K ∩ (fun z : X × ℝ => (z.1, z.2+s)) ⁻¹' K
  have hD : MeasurableSet D := hK.inter (hK.preimage (by fun_prop))
  let charge := W.indicator (fun _ => ENNReal.ofReal s)
  have hc : Measurable charge := measurable_const.indicator hW
  have bound (x : X) :
      volume (Prod.mk x ⁻¹' R) ≤ charge x + volume (Prod.mk x ⁻¹' D) := by
    by_cases hx : x ∈ W
    · obtain ⟨l,u,he⟩ := hsec x
      have key (t : ℝ) : (x,t) ∈ K ↔ t ∈ Icc l u := Set.ext_iff.mp he t
      have hsub : Prod.mk x ⁻¹' R ⊆ Ioc (u-s) u ∪ Prod.mk x ⁻¹' D := by
        intro t ht
        have hkt : (x,t) ∈ K := hRK ht
        obtain ⟨hl,hu⟩ := (key t).mp hkt
        by_cases hup : t+s ≤ u
        · exact Or.inr ⟨hkt, (key (t+s)).mpr ⟨by linarith,hup⟩⟩
        · exact Or.inl ⟨by linarith,hu⟩
      calc
        _ ≤ volume (Ioc (u-s) u ∪ Prod.mk x ⁻¹' D) := measure_mono hsub
        _ ≤ volume (Ioc (u-s) u) + volume (Prod.mk x ⁻¹' D) := measure_union_le _ _
        _ = _ := by simp [charge, hx, Real.volume_Ioc, show u-(u-s)=s by ring]
    · have he : Prod.mk x ⁻¹' R = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun t ht => hx (hRW (x,t) ht)
      simp [he]
  change (μ.prod volume) R ≤ ENNReal.ofReal s * μ W + (μ.prod volume) D
  rw [Measure.prod_apply hR, Measure.prod_apply hD]
  calc
    _ ≤ ∫⁻ x, charge x + volume (Prod.mk x ⁻¹' D) ∂μ := lintegral_mono bound
    _ = _ := by
      rw [lintegral_add_left hc]
      simp [charge, lintegral_indicator hW]

-- The barycentric chart has equator area 1/2. F is the oblique shadow
-- in equator-area units. The same W is charged for all heights.
theorem one_footprint_no_gap {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (K R : Set (X × ℝ)) (W : Set X)
    (hK : MeasurableSet K) (hR : MeasurableSet R) (hW : MeasurableSet W)
    (hwfin : μ W ≠ ⊤) (hRK : R ⊆ K) (hRW : ∀ z ∈ R, z.1 ∈ W)
    (hsec : ∀ x : X, ∃ l u : ℝ, Prod.mk x ⁻¹' K = Icc l u)
    (F saved S : ℝ) (hF : 0 < F)
    (g : ℝ → ℝ) (hg : (∫ t : ℝ, (g t)^2) = 1/24)
    (hprofile : ∀ t : ℝ, μ ((fun x : X => (x,t)) ⁻¹'
      (K ∩ (fun z : X × ℝ => (z.1, z.2+1/(2*F))) ⁻¹' K)) ≤
        ENNReal.ofReal ((g t)^2/2))
    (hstrip : saved - 2*(μ.prod volume).real R ≤ 5/24)
    (hcost : 1-2*saved ≤ S) :
    (1/2 : ℝ) ≤ S + 2*μ.real W/F := by
  let s := 1/(2*F)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  let D := K ∩ (fun z : X × ℝ => (z.1, z.2+s)) ⁻¹' K
  have hD : MeasurableSet D := hK.inter (hK.preimage (by fun_prop))
  have hi : Integrable (fun t : ℝ => (g t)^2) volume := by
    by_contra hn
    rw [integral_undef hn] at hg
    norm_num at hg
  have hg' : (∫⁻ t : ℝ, ENNReal.ofReal ((g t)^2/2)) =
      ENNReal.ofReal (1/48 : ℝ) := by
    have hn : ∀ᵐ t : ℝ ∂volume, 0 ≤ (g t)^2/2 :=
      Filter.Eventually.of_forall fun t => by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const 2) hn, integral_div, hg]
    norm_num
  have hswap : MeasurePreserving (Prod.swap : ℝ × X → X × ℝ)
      (volume.prod μ) (μ.prod volume) := Measure.measurePreserving_swap
  have hd : (μ.prod volume) D ≤ ENNReal.ofReal (1/48 : ℝ) := by
    calc
      _ = (volume.prod μ) (Prod.swap ⁻¹' D) :=
        (hswap.measure_preimage hD.nullMeasurableSet).symm
      _ = ∫⁻ t : ℝ, μ (Prod.mk t ⁻¹' (Prod.swap ⁻¹' D)) :=
        Measure.prod_apply (hD.preimage hswap.measurable)
      _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal ((g t)^2/2) := lintegral_mono hprofile
      _ = _ := hg'
  have hw : 0 ≤ μ.real W := ENNReal.toReal_nonneg
  have hw' : ENNReal.ofReal (μ.real W) = μ W := ENNReal.ofReal_toReal hwfin
  have H := footprint_mass_le_shift μ K R W hK hR hW hRK hRW hsec s hs
  have H' : (μ.prod volume) R ≤ ENNReal.ofReal (s*μ.real W+1/48) := by
    calc
      _ ≤ ENNReal.ofReal s * μ W + (μ.prod volume) D := H
      _ ≤ ENNReal.ofReal s * μ W + ENNReal.ofReal (1/48 : ℝ) := add_le_add le_rfl hd
      _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg hs hw) (by norm_num), ENNReal.ofReal_mul hs, hw']
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top H'
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  change (μ.prod volume).real R ≤ s*μ.real W+1/48 at hb
  have he : 4*(s*μ.real W) = 2*μ.real W/F := by dsimp [s]; ring
  linarith only [hb,hstrip,hcost,he]

end BipyramidOverlap
```
