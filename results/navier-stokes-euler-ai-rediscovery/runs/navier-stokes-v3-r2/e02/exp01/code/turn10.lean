import Mathlib

namespace Problem

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

noncomputable
def divR (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin 3))

structure AdmissibleInit (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ u₀
  div_free : ∀ x, divR u₀ x = 0
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

structure AdmissibleForce
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiffOn ℝ ∞ (↿f) (Set.univ ×ˢ Set.Ici 0)
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ∀ t ≥ 0,
    ‖iteratedFDerivWithin ℝ m (↿f) (Set.univ ×ˢ Set.Ici 0) (x, t)‖ ≤ C / (1 + ‖x‖ + t) ^ K

structure NSGlobalSol (nu : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  equation : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      nu • Δ (v · t) x - gradient (p · t) x + f x t
  div_free : ∀ x, ∀ t ≥ 0, divR (v · t) x = 0
  initial_condition : ∀ x, v x 0 = u₀ x
  velocity_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Set.Ici 0)
  pressure_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)
  square_integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  bounded_energy : ∃ E : ℝ, ∀ t ≥ 0, (∫ x : EuclideanSpace ℝ (Fin 3), ‖v x t‖ ^ 2) < E

def P : Prop :=
  ∀ nu : ℝ, nu > 0 →
    ∀ (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)),
    AdmissibleInit u₀ → AdmissibleForce f → ∃ v p, NSGlobalSol nu u₀ f v p


-- from e01/library/l01
private abbrev V := EuclideanSpace ℝ (Fin 3)

private theorem compact_decay (u : V → V) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (m : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u x‖ ≤ C / (1 + ‖x‖) ^ K := by
  let g := iteratedFDeriv ℝ m u
  have hg : Continuous g := hu.continuous_iteratedFDeriv (by simp)
  have hcg : HasCompactSupport g := hc.iteratedFDeriv m
  have hpow (x : V) : 0 < (1 + ‖x‖) ^ K :=
    Real.rpow_pos_of_pos (by positivity) _
  have hweight : Continuous (fun x : V => (1 + ‖x‖) ^ K) := by
    apply Continuous.rpow_const (by fun_prop)
    exact fun x => Or.inl (ne_of_gt (by positivity))
  obtain ⟨C, hC⟩ := hcg.bddAbove_image (hg.norm.mul hweight).continuousOn
  refine ⟨max 0 C, fun x => (le_div_iff₀ (hpow x)).mpr ?_⟩
  change ‖g x‖ * (1 + ‖x‖) ^ K ≤ max 0 C
  by_cases hx : x ∈ tsupport g
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_right ..)
  · simp [image_eq_zero_of_notMem_tsupport hx]

private noncomputable def curlAtom (F : V → ℝ) (a b : V) (x : V) : V :=
  (fderiv ℝ F x a) • b - (fderiv ℝ F x b) • a

private theorem curlAtom_init (F : V → ℝ) (a b : V)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    AdmissibleInit (curlAtom F a b) ∧ HasCompactSupport (curlAtom F a b) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ F) := by
    first
    | exact hF.fderiv_right (by simp)
    | exact (contDiff_infty_iff_fderiv.mp hF).2
    | exact?
  have hp (q : V) : ContDiff ℝ ∞ (fun x => fderiv ℝ F x q) :=
    (ContinuousLinearMap.apply ℝ ℝ q).contDiff.comp hD
  have hU : ContDiff ℝ ∞ (curlAtom F a b) :=
    ((hp a).smul contDiff_const).sub ((hp b).smul contDiff_const)
  have hcU : HasCompactSupport (curlAtom F a b) := by
    apply IsCompact.of_isClosed_subset (hc.fderiv ℝ) (isClosed_tsupport _)
    apply closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    apply subset_closure
    intro hz
    exact hx (by simp [curlAtom, hz])
  refine ⟨⟨hU, ?_, compact_decay _ hU hcU⟩, hcU⟩
  intro x
  let D := fderiv ℝ (fderiv ℝ F) x
  let L (q : V) : V →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ q).comp D
  have hL (q : V) : HasFDerivAt (fun y => fderiv ℝ F y q) (L q) x :=
    (ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp x
      (hD.differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (curlAtom F a b)
      ((L a).smulRight b - (L b).smulRight a) x :=
    ((hL a).smul_const b).sub ((hL b).smul_const a)
  unfold divR
  rw [h.fderiv]
  change (LinearMap.trace ℝ V)
    (((L a : V →ₗ[ℝ] ℝ).smulRight b) - ((L b : V →ₗ[ℝ] ℝ).smulRight a)) = 0
  rw [map_sub, LinearMap.trace_smulRight, LinearMap.trace_smulRight, sub_eq_zero]
  have hs : IsSymmSndFDerivAt ℝ F x :=
    hF.contDiffAt.isSymmSndFDerivAt (by
      simp [minSmoothness] <;>
        first | infer_instance | exact ⟨inferInstance, rfl⟩ | exact ⟨inferInstance⟩ | exact?)
  exact hs b a

private theorem add_init {u v : V → V}
    (hu : AdmissibleInit u ∧ HasCompactSupport u)
    (hv : AdmissibleInit v ∧ HasCompactSupport v) :
    AdmissibleInit (u + v) ∧ HasCompactSupport (u + v) := by
  have hs : ContDiff ℝ ∞ (u + v) := hu.1.smooth.add hv.1.smooth
  have hc : HasCompactSupport (u + v) := hu.2.add hv.2
  refine ⟨⟨hs, ?_, compact_decay _ hs hc⟩, hc⟩
  intro x
  have hdu := hu.1.smooth.differentiable (by simp) x
  have hdv := hv.1.smooth.differentiable (by simp) x
  unfold divR
  rw [fderiv_add hdu hdv]
  change (LinearMap.trace ℝ V)
    ((fderiv ℝ u x : V →ₗ[ℝ] V) + (fderiv ℝ v x : V →ₗ[ℝ] V)) = 0
  rw [map_add]
  change divR u x + divR v x = 0
  rw [hu.1.div_free x, hv.1.div_free x, add_zero]

private theorem cutoffCurl_init (χ F G H : V → ℝ) (a b c : V)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) :
    AdmissibleInit
      (curlAtom (χ * F) c b + curlAtom (χ * G) a c + curlAtom (χ * H) b a) := by
  have atom (q : V → ℝ) (hq : ContDiff ℝ ∞ q) (i j : V) :
      AdmissibleInit (curlAtom (χ * q) i j) ∧ HasCompactSupport (curlAtom (χ * q) i j) :=
    curlAtom_init _ _ _ (hχ.mul hq) (show HasCompactSupport (χ • q) from hc.smul_right)
  exact (add_init (add_init (atom F hF c b) (atom G hG a c)) (atom H hH b a)).1

private theorem small_time_of_dissipation {y : ℝ → ℝ} {T D θ : ℝ}
    (hT : 0 < T) (hy₀ : ∀ x, 0 ≤ y x)
    (hy : IntervalIntegrable y volume 0 (2 * T))
    (hD : (∫ x in (0 : ℝ)..(2 * T), y x) ≤ D) (hsmall : D / T < θ / 2) :
    ∃ s ∈ Icc T (2 * T), y s < θ / 2 := by
  have h₂ : T ≤ 2 * T := by linarith
  have h₀₂ : 0 ≤ 2 * T := hT.le.trans h₂
  have hy' : IntervalIntegrable y volume T (2 * T) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h₂]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h₀₂).mp hy).mono_set
      (fun x hx => ⟨hT.le.trans_lt hx.1, hx.2⟩)
  by_contra hn
  have hlo (x : ℝ) (hx : x ∈ Icc T (2 * T)) : θ / 2 ≤ y x :=
    le_of_not_gt (fun h => hn ⟨x, hx, h⟩)
  have hc := intervalIntegral.integral_mono_on h₂
    (intervalIntegrable_const (c := θ / 2)) hy' hlo
  rw [intervalIntegral.integral_const, smul_eq_mul] at hc
  have hm := intervalIntegral.integral_mono_interval hT.le h₂ (le_refl (2 * T))
    (Filter.Eventually.of_forall hy₀) hy
  nlinarith [hc.trans (hm.trans hD), (div_lt_iff₀ hT).mp hsmall]

private theorem barrier_of_integrated_bound {y : ℝ → ℝ} {s t θ B : ℝ}
    (hst : s ≤ t) (hs : y s < θ / 2) (hB : B < θ / 2)
    (hy : ContinuousOn y (Icc s t))
    (hinc : ∀ b ∈ Icc s t, (∀ a ∈ Ioo s b, y a < θ) → y b - y s ≤ B) :
    y t < θ := by
  by_contra! ht
  let A := Icc s t ∩ y ⁻¹' Ici θ
  have hclosed : IsClosed A := hy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hc : IsCompact A := isCompact_Icc.of_isClosed_subset hclosed (fun _ hx => hx.1)
  have hne : A.Nonempty := ⟨t, ⟨hst, le_rfl⟩, ht⟩
  obtain ⟨b, hb, hmin⟩ := hc.exists_isLeast hne
  have hb₁ : b ∈ Icc s t := hb.1
  have hb₂ : θ ≤ y b := hb.2
  have hlow (a : ℝ) (ha : a ∈ Ioo s b) : y a < θ := by
    by_contra! h
    have haA : a ∈ A := ⟨⟨ha.1.le, ha.2.le.trans hb₁.2⟩, h⟩
    exact ha.2.not_ge (hmin haA)
  linarith [hinc b hb₁ hlow]

private theorem enstrophy_increment {y dy q : ℝ → ℝ} {T s b θ : ℝ}
    (hTs : T ≤ s) (hsb : s ≤ b)
    (hy : ContinuousOn y (Icc s b))
    (hder : ∀ a ∈ Ioo s b, HasDerivAt y (dy a) a)
    (hi : IntervalIntegrable dy volume s b)
    (hq : IntegrableOn q (Ioi T)) (hq₀ : ∀ x ∈ Ioi T, 0 ≤ q x)
    (hdiff : ∀ a ∈ Ioo s b, y a < θ → dy a ≤ q a)
    (hlo : ∀ a ∈ Ioo s b, y a < θ) :
    y b - y s ≤ ∫ x in Ioi T, q x := by
  have hsub : Ioc s b ⊆ Ioi T := fun _ ha => hTs.trans_lt ha.1
  have hqi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hsb).mpr (hq.mono_set hsub)
  have heq : Ioo s b =ᵐ[volume] Icc s b := Ioo_ae_eq_Icc
  have hmem : ∀ᵐ x ∂volume.restrict (Icc s b), x ∈ Ioo s b := by
    rw [← Measure.restrict_congr_set heq]
    exact ae_restrict_mem measurableSet_Ioo
  have hle : dy ≤ᵐ[volume.restrict (Icc s b)] q := by
    filter_upwards [hmem] with x hx using hdiff x hx (hlo x hx)
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi T)] q := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))]
      with x hx using hq₀ x hx
  calc
    y b - y s = ∫ x in s..b, dy x :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsb hy hder hi).symm
    _ ≤ ∫ x in s..b, q x := intervalIntegral.integral_mono_ae_restrict hsb hi hqi hle
    _ = ∫ x in Ioc s b, q x := intervalIntegral.integral_of_le hsb
    _ ≤ ∫ x in Ioi T, q x :=
      setIntegral_mono_set hq hnon (Filter.Eventually.of_forall fun x hx => hsub hx)

private theorem late_enstrophy_control {y dy q : ℝ → ℝ} {T R D θ : ℝ}
    (hT : 0 < T) (hR : 2 * T < R)
    (hy₀ : ∀ x, 0 ≤ y x) (hyi : IntervalIntegrable y volume 0 (2 * T))
    (hD : (∫ x in (0 : ℝ)..(2 * T), y x) ≤ D) (havg : D / T < θ / 2)
    (hy : ContinuousOn y (Ico T R))
    (hd : ∀ a ∈ Ioo T R, HasDerivAt y (dy a) a)
    (hdi : ∀ s b : ℝ, T ≤ s → s ≤ b → b < R → IntervalIntegrable dy volume s b)
    (hq : IntegrableOn q (Ioi T)) (hq₀ : ∀ x ∈ Ioi T, 0 ≤ q x)
    (htail : (∫ x in Ioi T, q x) < θ / 2)
    (hdiff : ∀ a ∈ Ioo T R, y a < θ → dy a ≤ q a) :
    ∃ s ∈ Icc T (2 * T), y s < θ / 2 ∧
      ∀ t ∈ Ico s R, y t ≤ y s + (∫ x in Ioi T, q x) := by
  obtain ⟨s, hs, hsθ⟩ := small_time_of_dissipation hT hy₀ hyi hD havg
  refine ⟨s, hs, hsθ, ?_⟩
  have inc (b : ℝ) (hsb : s ≤ b) (hb : b < R) (hlo : ∀ a ∈ Ioo s b, y a < θ) :
      y b - y s ≤ ∫ x in Ioi T, q x := by
    have sub (a : ℝ) (ha : a ∈ Ioo s b) : a ∈ Ioo T R :=
      ⟨hs.1.trans_lt ha.1, ha.2.trans hb⟩
    exact enstrophy_increment hs.1 hsb
      (hy.mono fun a ha => ⟨hs.1.trans ha.1, ha.2.trans_lt hb⟩)
      (fun a ha => hd a (sub a ha)) (hdi s b hs.1 hsb hb) hq hq₀
      (fun a ha => hdiff a (sub a ha)) hlo
  have no_cross (t : ℝ) (ht : t ∈ Ico s R) : y t < θ :=
    barrier_of_integrated_bound ht.1 hsθ htail
      (hy.mono fun a ha => ⟨hs.1.trans ha.1, ha.2.trans_lt ht.2⟩)
      (fun b hb => inc b hb.1 (hb.2.trans_lt ht.2))
  intro t ht
  have h := inc t ht.1 ht.2 (fun a ha => no_cross a ⟨ha.1.le, ha.2.trans ht.2⟩)
  linarith



end Problem
