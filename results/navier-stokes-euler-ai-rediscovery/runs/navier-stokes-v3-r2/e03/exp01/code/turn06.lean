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

private abbrev LoopPar := ℝ × ℝ
private abbrev timeDir : LoopPar := (1, 0)
private abbrev labelDir : LoopPar := (0, 1)

private noncomputable def loopD (C : LoopPar → V) (i z : LoopPar) : V :=
  fderiv ℝ C z i

private theorem loopD_smooth {C : LoopPar → V} (hC : ContDiff ℝ ∞ C) (i : LoopPar) :
    ContDiff ℝ ∞ (loopD C i) :=
  (ContinuousLinearMap.apply ℝ V i).contDiff.comp (hC.fderiv_right (by simp))

private theorem loop_time {C : LoopPar → V} (hC : ContDiff ℝ ∞ C) (s u : ℝ) :
    HasDerivAt (fun t => C (t,u)) (loopD C timeDir (s,u)) s :=
  ((hC.differentiable (by simp) (s,u)).hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s u))

private theorem loop_label {C : LoopPar → V} (hC : ContDiff ℝ ∞ C) (s u : ℝ) :
    HasDerivAt (fun w => C (s,w)) (loopD C labelDir (s,u)) u :=
  ((hC.differentiable (by simp) (s,u)).hasFDerivAt).comp_hasDerivAt u
    ((hasDerivAt_const u s).prodMk (hasDerivAt_id u))

private theorem loopD_comm {C : LoopPar → V} (hC : ContDiff ℝ ∞ C) (i j z : LoopPar) :
    loopD (loopD C i) j z = loopD (loopD C j) i z := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ C) := hC.fderiv_right (by simp)
  have he (k : LoopPar) : HasFDerivAt (loopD C k)
      ((ContinuousLinearMap.apply ℝ V k).comp (fderiv ℝ (fderiv ℝ C) z)) z :=
    (ContinuousLinearMap.apply ℝ V k).hasFDerivAt.comp z
      (hd.differentiable (by simp) z).hasFDerivAt
  change fderiv ℝ (loopD C i) z j = fderiv ℝ (loopD C j) z i
  rw [(he i).fderiv, (he j).fderiv]
  have hs : IsSymmSndFDerivAt ℝ C z :=
    hC.contDiffAt.isSymmSndFDerivAt (by
      simp [minSmoothness] <;> first | infer_instance | exact ⟨inferInstance, rfl⟩)
  exact hs j i

private theorem closed_loop_kinetic {C : LoopPar → V} (hC : ContDiff ℝ ∞ C)
    (hclosed : ∀ t : ℝ, C (t,1) = C (t,0)) (s : ℝ) :
    (∫ u in (0:ℝ)..1, inner ℝ (loopD C timeDir (s,u))
      (loopD (loopD C labelDir) timeDir (s,u))) = 0 := by
  let W := fun u : ℝ => loopD C timeDir (s,u)
  let Z := fun u : ℝ => loopD (loopD C timeDir) labelDir (s,u)
  have hw (u : ℝ) : HasDerivAt W (Z u) u := loop_label (loopD_smooth hC _) s u
  have hk (u : ℝ) : HasDerivAt (fun a => inner ℝ (W a) (W a) / 2)
      (inner ℝ (W u) (Z u)) u := by
    convert (((hw u).inner ℝ (hw u)).div_const 2) using 1
    rw [real_inner_comm (W u) (Z u)]
    ring
  have hcut : W 1 = W 0 := by
    have hh := (loop_time hC s 1).deriv
    rw [show (fun t : ℝ => C (t,1)) = (fun t : ℝ => C (t,0)) from funext hclosed,
      (loop_time hC s 0).deriv] at hh
    exact hh.symm
  have hwc : Continuous W := (loopD_smooth hC timeDir).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hzc : Continuous Z := (loopD_smooth (loopD_smooth hC timeDir) labelDir).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hkc : Continuous (fun u => inner ℝ (W u) (Z u)) := by fun_prop
  simp_rw [loopD_comm hC labelDir timeDir]
  change (∫ u in (0:ℝ)..1, inner ℝ (W u) (Z u)) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hk u)
    (hkc.intervalIntegrable ..), hcut, sub_self]

private theorem closed_loop_pressure {C : LoopPar → V} (hC : ContDiff ℝ ∞ C)
    (s : ℝ) (hclosed : C (s,1) = C (s,0)) {p : V → ℝ} (hp : ContDiff ℝ ∞ p) :
    (∫ u in (0:ℝ)..1, inner ℝ (gradient p (C (s,u))) (loopD C labelDir (s,u))) = 0 := by
  let F := fun u : ℝ => p (C (s,u))
  let D := fun u : ℝ => inner ℝ (gradient p (C (s,u))) (loopD C labelDir (s,u))
  have hd (u : ℝ) : HasDerivAt F (D u) u := by
    exact (hp.differentiable (by simp) _).hasGradientAt.hasFDerivAt.comp_hasDerivAt u
      (loop_label hC s u)
  have hF : ContDiff ℝ ∞ F :=
    hp.comp (hC.comp (contDiff_const.prodMk contDiff_id))
  have hD : Continuous D := by
    have he : D = deriv F := funext (fun u => (hd u).deriv.symm)
    rw [he]
    exact (hF.deriv (by simp)).continuous
  change (∫ u in (0:ℝ)..1, D u) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hD.intervalIntegrable ..)]
  simp [F, hclosed]



end Problem
