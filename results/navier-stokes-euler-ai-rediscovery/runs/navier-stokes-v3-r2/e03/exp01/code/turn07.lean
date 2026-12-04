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

private theorem material_velocity_deriv {v : V → ℝ → V} {q : ℝ → V} {s : ℝ}
    (hv : DifferentiableAt ℝ (↿v) (q s, s))
    (hq : HasDerivAt q (v (q s) s) s) :
    HasDerivAt (fun t => v (q t) t)
      (deriv (v (q s) ·) s + fderiv ℝ (v · s) (q s) (v (q s) s)) s := by
  let L := fderiv ℝ (↿v) (q s, s)
  have hL : HasFDerivAt (↿v) L (q s, s) := hv.hasFDerivAt
  have ht : HasDerivAt (v (q s) ·) (L (0, 1)) s :=
    hL.comp_hasDerivAt s ((hasDerivAt_const s (q s)).prodMk (hasDerivAt_id s))
  let I := (ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] ℝ)
  have hi : HasFDerivAt (fun x : V => (x, s)) I (q s) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const ..)
  have hx : HasFDerivAt (v · s) (L.comp I) (q s) := hL.comp (q s) hi
  have hpath : HasDerivAt (fun t => v (q t) t) (L (v (q s) s, 1)) s :=
    hL.comp_hasDerivAt s (hq.prodMk (hasDerivAt_id s))
  rw [ht.deriv, hx.fderiv]
  change HasDerivAt _ (L (0, 1) + L (v (q s) s, 0)) s
  rw [← map_add]
  simpa using hpath

private theorem unforced_path_deriv {v : V → ℝ → V} {p : V → ℝ → ℝ}
    {q : ℝ → V} {s : ℝ} (hs : 0 < s)
    (hv : DifferentiableAt ℝ (↿v) (q s, s))
    (hq : HasDerivAt q (v (q s) s) s)
    (heq : derivWithin (v (q s) ·) (Ici 0) s + fderiv ℝ (v · s) (q s) (v (q s) s) =
      Δ (v · s) (q s) - gradient (p · s) (q s)) :
    HasDerivAt (fun t => v (q t) t) (Δ (v · s) (q s) - gradient (p · s) (q s)) s := by
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hs)] at heq
  rw [← heq]
  exact material_velocity_deriv hv hq

private theorem solution_path_deriv {u₀ : V → V} {v : V → ℝ → V} {p : V → ℝ → ℝ}
    (h : NSGlobalSol 1 u₀ (fun _ _ => 0) v p) {q : ℝ → V} {s : ℝ} (hs : 0 < s)
    (hq : HasDerivAt q (v (q s) s) s) :
    HasDerivAt (fun t => v (q t) t) (Δ (v · s) (q s) - gradient (p · s) (q s)) s := by
  have hn : univ ×ˢ Ici (0 : ℝ) ∈ nhds (q s, s) :=
    prod_mem_nhds Filter.univ_mem (Ici_mem_nhds hs)
  apply unforced_path_deriv hs ((h.velocity_smooth.contDiffAt hn).differentiableAt (by simp)) hq
  simpa using h.equation (q s) s hs.le

private theorem gradient_loop_integral {q Q : ℝ → V} {p : V → ℝ}
    (hq : ContDiff ℝ ∞ q) (hQ : ∀ u, HasDerivAt q (Q u) u)
    (hp : ContDiff ℝ ∞ p) (hcut : q 1 = q 0) :
    IntervalIntegrable (fun u => inner ℝ (gradient p (q u)) (Q u)) volume 0 1 ∧
    (∫ u in (0:ℝ)..1, inner ℝ (gradient p (q u)) (Q u)) = 0 := by
  let F := fun u => p (q u)
  let D := fun u => inner ℝ (gradient p (q u)) (Q u)
  have hd (u : ℝ) : HasDerivAt F (D u) u :=
    (hp.differentiable (by simp) _).hasGradientAt.hasFDerivAt.comp_hasDerivAt u (hQ u)
  have hF : ContDiff ℝ ∞ F := hp.comp hq
  have hdf : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hD : Continuous D := by
    rw [show D = deriv F from funext (fun u => (hd u).deriv.symm)]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hdf.continuous
  refine ⟨hD.intervalIntegrable .., ?_⟩
  change (∫ u in (0:ℝ)..1, D u) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hD.intervalIntegrable ..)]
  simp [F, hcut]



end Problem
