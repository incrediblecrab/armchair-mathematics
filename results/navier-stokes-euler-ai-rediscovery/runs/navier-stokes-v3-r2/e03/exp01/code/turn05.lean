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

private theorem loop_param_deriv {F D : ℝ → ℝ → ℝ} {a s b : ℝ}
    (hs : s ∈ Ioo a b)
    (hF : ∀ z ∈ Ioo a b, ContinuousOn (F z) (Icc 0 1))
    (hD : ContinuousOn (fun q : ℝ × ℝ => D q.1 q.2) (Icc a b ×ˢ Icc 0 1))
    (hd : ∀ z ∈ Ioo a b, ∀ u ∈ Icc 0 1, HasDerivAt (fun w => F w u) (D z u) z) :
    HasDerivAt (fun z => ∫ u in (0:ℝ)..1, F z u) (∫ u in (0:ℝ)..1, D s u) s := by
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
  have intSlice {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) : Integrable g μ := by
    have hg' : ContinuousOn g (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
    exact (hg'.intervalIntegrable (μ := volume)).1
  have hn := Ioo_mem_nhds hs.1 hs.2
  have hθ : ∀ᵐ u ∂μ, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hm : ∀ᶠ z in nhds s, AEStronglyMeasurable (F z) μ := by
    filter_upwards [hn] with z hz
    exact (intSlice (hF z hz)).aestronglyMeasurable
  have hDs : ContinuousOn (D s) (Icc 0 1) := by
    have hmap : Continuous (fun u : ℝ => (s, u)) := by fun_prop
    exact hD.comp hmap.continuousOn (fun u hu => ⟨⟨hs.1.le, hs.2.le⟩, hu⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hD.norm
  have hbound : ∀ᵐ u ∂μ, ∀ z ∈ Ioo a b, ‖D z u‖ ≤ M := by
    filter_upwards [hθ] with u hu
    intro z hz
    exact hM ⟨(z, u), ⟨⟨hz.1.le, hz.2.le⟩, ⟨hu.1.le, hu.2⟩⟩, rfl⟩
  have hdiff : ∀ᵐ u ∂μ, ∀ z ∈ Ioo a b, HasDerivAt (fun w => F w u) (D z u) z := by
    filter_upwards [hθ] with u hu
    exact fun z hz => hd z hz u ⟨hu.1.le, hu.2⟩
  have hMi : Integrable (fun _ : ℝ => M) μ := intSlice continuousOn_const
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (intSlice (hF s hs)) (intSlice hDs).aestronglyMeasurable hbound hMi hdiff).2
  simpa only [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1), μ] using hh

private theorem loop_laplacian_bound {B Q : ℝ → V} {M length : ℝ}
    (hB : Continuous B) (hQ : Continuous Q) (hM : 0 ≤ M)
    (hBbound : ∀ u ∈ Icc 0 1, ‖B u‖ ≤ M)
    (hLen : (∫ u in (0:ℝ)..1, ‖Q u‖) ≤ length) :
    |∫ u in (0:ℝ)..1, inner ℝ (B u) (Q u)| ≤ M * length := by
  have hi : Continuous (fun u => inner ℝ (B u) (Q u)) := by fun_prop
  have hq : Continuous (fun u => M * ‖Q u‖) := continuous_const.mul hQ.norm
  calc
    |∫ u in (0:ℝ)..1, inner ℝ (B u) (Q u)| ≤
        ∫ u in (0:ℝ)..1, ‖inner ℝ (B u) (Q u)‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ u in (0:ℝ)..1, M * ‖Q u‖ := by
      apply intervalIntegral.integral_mono_on zero_le_one (hi.norm.intervalIntegrable ..)
        (hq.intervalIntegrable ..)
      intro u hu
      exact (abs_real_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_right (hBbound u hu) (norm_nonneg _))
    _ = M * ∫ u in (0:ℝ)..1, ‖Q u‖ := intervalIntegral.integral_const_mul ..
    _ ≤ M * length := mul_le_mul_of_nonneg_left hLen hM

#check intervalIntegral.integral_eq_sub_of_hasDerivAt
#check HasDerivAt.prodMk
#check HasFDerivAt.prodMk
#check ContDiffAt.isSymmSndFDerivAt
#check InnerProductSpace.toDual_apply_apply



end Problem
