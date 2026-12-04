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

private theorem core_halfSq_fderiv (u : V) :
    HasFDerivAt (fun z : V => ‖z‖ ^ 2 / 2) (innerSL ℝ u) u := by
  have h : HasFDerivAt (fun z : V => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
    convert (hasFDerivAt_id (𝕜 := ℝ) u).norm_sq using 1 <;>
      first | rfl | (ext z; simp [two_smul, two_mul] <;> rfl)
  let B : ℝ →L[ℝ] ℝ := (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hh := B.hasFDerivAt.comp u h
  convert hh using 1
  · ext z; simp [B, div_eq_inv_mul]
  · ext z; simp [B] <;> ring

private theorem core_div_smul {q : V → ℝ} {w : V → V} (x : V)
    (hq : DifferentiableAt ℝ q x) (hw : DifferentiableAt ℝ w x) :
    divR (fun y => q y • w y) x =
      q x * divR w x + fderiv ℝ q x (w x) := by
  change LinearMap.trace ℝ V (fderiv ℝ (q • w) x : V →ₗ[ℝ] V) = _
  rw [(hq.hasFDerivAt.smul hw.hasFDerivAt).fderiv]
  let L := (fderiv ℝ w x : V →ₗ[ℝ] V)
  let Q := (fderiv ℝ q x : V →ₗ[ℝ] ℝ)
  change LinearMap.trace ℝ V (q x • L + Q.smulRight (w x)) = _
  simp [map_add, map_smul, LinearMap.trace_smulRight, L, Q, divR, add_comm]

private theorem core_transport_div {w : V → V} {p : V → ℝ} (x : V)
    (hw : DifferentiableAt ℝ w x) (hp : DifferentiableAt ℝ p x)
    (hz : divR w x = 0) :
    divR (fun y => (‖w y‖ ^ 2 / 2 + p y) • w y) x =
      inner ℝ (w x) (fderiv ℝ w x (w x) + gradient p x) := by
  let q : V → ℝ := fun y => ‖w y‖ ^ 2 / 2 + p y
  have hq : HasFDerivAt q ((innerSL ℝ (w x)).comp (fderiv ℝ w x) + fderiv ℝ p x) x :=
    ((core_halfSq_fderiv (w x)).comp x hw.hasFDerivAt).add hp.hasFDerivAt
  change divR (fun y => q y • w y) x = _
  rw [core_div_smul x hq.differentiableAt hw, hz, mul_zero, zero_add, hq.fderiv,
    inner_add_right]
  change inner ℝ (w x) (fderiv ℝ w x (w x)) + fderiv ℝ p x (w x) =
    inner ℝ (w x) (fderiv ℝ w x (w x)) + inner ℝ (w x) (gradient p x)
  apply congrArg (_ + ·)
  calc
    fderiv ℝ p x (w x) = inner ℝ (gradient p x) (w x) :=
      (congrArg (fun l : V →L[ℝ] ℝ => l (w x))
        ((InnerProductSpace.toDual ℝ V).apply_symm_apply (fderiv ℝ p x))).symm
    _ = _ := real_inner_comm _ _

private theorem core_energy_transport {ν : ℝ} {u₀ : V → V} {f v : V → ℝ → V}
    {p : V → ℝ → ℝ} (h : NSGlobalSol ν u₀ f v p) (x : V) (t : ℝ) (ht : 0 ≤ t) :
    derivWithin (fun s => ‖v x s‖ ^ 2 / 2) (Ici 0) t +
      divR (fun y => (‖v y t‖ ^ 2 / 2 + p y t) • v y t) x =
      inner ℝ (v x t) (ν • Δ (v · t) x + f x t) := by
  have hs : ∀ (y : V) (_ : y ∈ (univ : Set V)), (y, t) ∈ (univ : Set V) ×ˢ Ici 0 :=
    fun y _ => ⟨mem_univ y, ht⟩
  have hvs : ContDiffOn ℝ ∞ (v · t) univ :=
    h.velocity_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) hs
  have hps : ContDiffOn ℝ ∞ (p · t) univ :=
    h.pressure_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) hs
  have hvt : ContDiffOn ℝ ∞ (v x ·) (Ici 0) :=
    h.velocity_smooth.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun s hst => ⟨mem_univ x, hst⟩)
  have he := (core_halfSq_fderiv (v x t)).comp_hasDerivWithinAt t
    ((hvt.differentiableOn (by simp) t ht).hasDerivWithinAt)
  have htime : derivWithin (fun s => ‖v x s‖ ^ 2 / 2) (Ici 0) t =
      inner ℝ (v x t) (derivWithin (v x ·) (Ici 0) t) := by
    apply he.derivWithin
    first | exact uniqueDiffOn_Ici 0 t ht | exact uniqueDiffOn_Ici t ht | exact?
  rw [htime, core_transport_div x ((contDiffOn_univ.mp hvs).differentiable (by simp) x)
    ((contDiffOn_univ.mp hps).differentiable (by simp) x) (h.div_free x t ht)]
  have heq := congrArg (inner ℝ (v x t)) (h.equation x t ht)
  simp only [inner_add_right, inner_sub_right] at heq ⊢
  linarith

example (w : V → V) (x : V) : Δ w x = Δ w x := by
  conv_lhs =>
    unfold Laplacian.laplacian
    unfold instLaplacian
  trace_state
  rfl



end Problem
