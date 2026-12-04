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
      first | rfl | (ext z; simp [two_smul])
  let B : ℝ →L[ℝ] ℝ := (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hh := B.hasFDerivAt.comp u h
  convert hh using 1
  · ext z; simp [B, div_eq_inv_mul]
  · ext z; simp [B]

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
      inner ℝ (v x t) (derivWithin (v x ·) (Ici 0) t) :=
    he.derivWithin (uniqueDiffOn_Ici 0 t ht)
  rw [htime, core_transport_div x ((contDiffOn_univ.mp hvs).differentiable (by simp) x)
    ((contDiffOn_univ.mp hps).differentiable (by simp) x) (h.div_free x t ht)]
  have heq := congrArg (inner ℝ (v x t)) (h.equation x t ht)
  simp only [inner_add_right, inner_sub_right] at heq ⊢
  linarith

private theorem core_halfSq_hessian (w : V → V) (hw : ContDiff ℝ ∞ w) (x b : V) :
    (fderiv ℝ (fderiv ℝ (fun y => ‖w y‖ ^ 2 / 2)) x b) b =
      ‖fderiv ℝ w x b‖ ^ 2 + inner ℝ (w x) ((fderiv ℝ (fderiv ℝ w) x b) b) := by
  let D := fderiv ℝ w
  have hd (y : V) := (hw.differentiable (by simp) y).hasFDerivAt
  have hg : fderiv ℝ (fun y => ‖w y‖ ^ 2 / 2) =
      fun y => (innerSL ℝ (w y)).comp (D y) := by
    funext y
    exact ((core_halfSq_fderiv (w y)).comp y (hd y)).fderiv
  have hD : ContDiff ℝ ∞ D := hw.fderiv_right (by simp)
  have hA : HasFDerivAt (fun y => innerSL ℝ (w y)) ((innerSL ℝ).comp (D x)) x :=
    (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).hasFDerivAt.comp x (hd x)
  have hp := hA.clm_comp ((hD.differentiable (by simp) x).hasFDerivAt)
  rw [hg, hp.fderiv]
  change inner ℝ (w x) ((fderiv ℝ D x b) b) + inner ℝ (D x b) (D x b) = _
  rw [real_inner_self_eq_norm_sq, add_comm]

private theorem core_lap_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : V → F) (x : V) :
    Δ w x = ∑ i, (fderiv ℝ (fderiv ℝ w) x ((stdOrthonormalBasis ℝ V) i))
      ((stdOrthonormalBasis ℝ V) i) := by
  classical
  simp [Laplacian.laplacian, tensorIteratedFDerivTwo, canonicalCovariantTensor, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rfl

private theorem core_halfSq_lap (w : V → V) (hw : ContDiff ℝ ∞ w) (x : V) :
    (Δ (fun y : V => (‖w y‖ ^ 2 / 2 : ℝ)) : V → ℝ) x =
      (∑ i, ‖fderiv ℝ w x ((stdOrthonormalBasis ℝ V) i)‖ ^ 2) +
        inner ℝ (w x) (Δ w x) := by
  classical
  rw [core_lap_eq, core_lap_eq w]
  simp_rw [core_halfSq_hessian w hw]
  rw [Finset.sum_add_distrib]
  exact congrArg (_ + ·) (map_sum (innerSL ℝ (w x)) _ _).symm

private noncomputable def core_d (b : V) (q : V → ℝ) (x : V) := fderiv ℝ q x b

private theorem core_ds (b : V) {q : V → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (core_d b q) :=
  (ContinuousLinearMap.apply ℝ ℝ b).contDiff.comp (hq.fderiv_right (by simp))

private theorem core_dc (b : V) {q : V → ℝ} (hc : HasCompactSupport q) :
    HasCompactSupport (core_d b q) := by
  refine IsCompact.of_isClosed_subset (hc.fderiv ℝ) (isClosed_tsupport _) ?_
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  apply subset_closure
  intro hz
  exact hx (by simp [core_d, hz])

private theorem core_hi {l z : V → ℝ} (hl : Continuous l) (hz : Continuous z)
    (hlc : HasCompactSupport l) : Integrable (fun x => l x * z x) :=
  (hl.mul hz).integrable_of_hasCompactSupport hlc.mul_right

private theorem core_ibp (q g : V → ℝ) (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (hg : ContDiff ℝ ∞ g) (b : V) :
    (∫ x, q x * core_d b g x) = -(∫ x, core_d b q x * g x) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact core_hi (core_ds b hq).continuous hg.continuous (core_dc b hc)
  · exact core_hi hq.continuous (core_ds b hg).continuous hc
  · exact core_hi hq.continuous hg.continuous hc
  · exact fun x _ => hq.differentiable (by simp) x
  · exact fun x _ => hg.differentiable (by simp) x

private theorem core_lap_eq_d (g : V → ℝ) (hg : ContDiff ℝ ∞ g) (x : V) :
    Δ g x = ∑ i, core_d ((stdOrthonormalBasis ℝ V) i)
      (core_d ((stdOrthonormalBasis ℝ V) i) g) x := by
  rw [core_lap_eq]
  apply Finset.sum_congr rfl
  intro i _
  let b := (stdOrthonormalBasis ℝ V) i
  have hd : HasFDerivAt (core_d b g)
      ((ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x
      (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x).hasFDerivAt
  exact (congrArg (fun L : V →L[ℝ] ℝ => L b) hd.fderiv).symm

private theorem core_test_lap (q g : V → ℝ) (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (hg : ContDiff ℝ ∞ g) :
    (∫ x, q x * Δ g x) = ∫ x, Δ q x * g x := by
  classical
  let B := stdOrthonormalBasis ℝ V
  have move (b : V) :
      (∫ x, q x * core_d b (core_d b g) x) = ∫ x, core_d b (core_d b q) x * g x := by
    rw [core_ibp q (core_d b g) hq hc (core_ds b hg) b,
      core_ibp (core_d b q) g (core_ds b hq) (core_dc b hc) hg b, neg_neg]
  simp_rw [core_lap_eq_d g hg, core_lap_eq_d q hq, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i, ∫ x, q x * core_d (B i) (core_d (B i) g) x := by
      apply integral_finsetSum
      intro i _
      exact core_hi hq.continuous (core_ds _ (core_ds _ hg)).continuous hc
    _ = ∑ i, ∫ x, core_d (B i) (core_d (B i) q) x * g x :=
      Finset.sum_congr rfl fun i _ => move (B i)
    _ = _ := by
      symm
      apply integral_finsetSum
      intro i _
      exact core_hi (core_ds _ (core_ds _ hq)).continuous hg.continuous
        (core_dc _ (core_dc _ hc))

private theorem core_div_coords {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℝ V) (w : V → V) (hw : ContDiff ℝ ∞ w) (x : V) :
    divR w x = ∑ i, core_d (B i) (fun y => (B.coord i).toContinuousLinearMap (w y)) x := by
  unfold divR
  rw [LinearMap.trace_eq_matrix_trace ℝ B]
  change (∑ i, LinearMap.toMatrix B B (fderiv ℝ w x : V →ₗ[ℝ] V) i i) = _
  apply Finset.sum_congr rfl
  intro i _
  let L := (B.coord i).toContinuousLinearMap
  have h : HasFDerivAt (fun y => L (w y)) (L.comp (fderiv ℝ w x)) x :=
    L.hasFDerivAt.comp x ((hw.differentiable (by simp)) x).hasFDerivAt
  rw [LinearMap.toMatrix_apply, core_d, h.fderiv] <;> rfl

private theorem core_test_div (q : V → ℝ) (w : V → V) (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (hw : ContDiff ℝ ∞ w) :
    (∫ x, q x * divR w x) = -(∫ x, fderiv ℝ q x (w x)) := by
  classical
  let B := (stdOrthonormalBasis ℝ V).toBasis
  let l := fun i => (B.coord i).toContinuousLinearMap
  let c := fun i (x : V) => l i (w x)
  have hs (i) : ContDiff ℝ ∞ (c i) := (l i).contDiff.comp hw
  have hdiv (x : V) : divR w x = ∑ i, core_d (B i) (c i) x := core_div_coords B w hw x
  have hact (x : V) : fderiv ℝ q x (w x) = ∑ i, core_d (B i) q x * c i x := by
    calc
      _ = fderiv ℝ q x (∑ i, B.repr (w x) i • B i) :=
        congrArg (fun z => fderiv ℝ q x z) (B.sum_repr (w x)).symm
      _ = _ := by
        change _ = ∑ i, fderiv ℝ q x (B i) * B.repr (w x) i
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        first
        | simpa only [map_smul, smul_eq_mul] using
            (mul_comm (B.repr (w x) i) (fderiv ℝ q x (B i)))
        | rw [map_smul]; exact mul_comm _ _
        | simp [mul_comm]
  calc
    _ = ∑ i, ∫ x, q x * core_d (B i) (c i) x := by
      simp_rw [hdiv, Finset.mul_sum]
      apply integral_finsetSum
      intro i _
      exact core_hi hq.continuous (core_ds _ (hs i)).continuous hc
    _ = ∑ i, -(∫ x, core_d (B i) q x * c i x) :=
      Finset.sum_congr rfl fun i _ => core_ibp q (c i) hq hc (hs i) (B i)
    _ = _ := by
      rw [Finset.sum_neg_distrib]
      simp_rw [hact]
      apply congrArg Neg.neg
      symm
      apply integral_finsetSum
      intro i _
      exact core_hi (core_ds _ hq).continuous (hs i).continuous (core_dc _ hc)

private theorem core_pressure_constant (q : V → ℝ) (w : V → V) (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (hw : ContDiff ℝ ∞ w) (hz : ∀ x, divR w x = 0)
    (a : ℝ) : (∫ x, a * fderiv ℝ q x (w x)) = 0 := by
  have h := core_test_div q w hq hc hw
  simp [hz] at h
  rw [integral_const_mul, show (∫ x, fderiv ℝ q x (w x)) = 0 by simpa [eq_comm] using h,
    mul_zero]

private theorem core_balance_test (q e : V → ℝ) (W : V → V) (Y g : V → ℝ)
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) (he : ContDiff ℝ ∞ e)
    (hW : ContDiff ℝ ∞ W) (hY : Continuous Y)
    (hbal : ∀ x, g x = Δ e x - divR W x - Y x) :
    (∫ x, q x * g x) = (∫ x, Δ q x * e x) + (∫ x, fderiv ℝ q x (W x)) -
      ∫ x, q x * Y x := by
  classical
  let B := (stdOrthonormalBasis ℝ V).toBasis
  have hL : Continuous (fun x => Δ e x) := by
    simp_rw [core_lap_eq_d e he]
    first
    | exact continuous_finsetSum _ (fun i _ => (core_ds _ (core_ds _ he)).continuous)
    | exact continuous_finset_sum _ (fun i _ => (core_ds _ (core_ds _ he)).continuous)
    | fun_prop (disch := exact (core_ds _ (core_ds _ he)).continuous)
  have hD : Continuous (fun x => divR W x) := by
    simp_rw [core_div_coords B W hW]
    have hs (i) := (core_ds (B i) ((B.coord i).toContinuousLinearMap.contDiff.comp hW)).continuous
    first
    | exact continuous_finsetSum _ (fun i _ => hs i)
    | exact continuous_finset_sum _ (fun i _ => hs i)
    | fun_prop (disch := apply hs)
  have ha := core_hi hq.continuous hL hc
  have hb := core_hi hq.continuous hD hc
  have hd := core_hi hq.continuous hY hc
  calc
    _ = ∫ x, (q x * Δ e x - q x * divR W x) - q x * Y x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hbal x]
      ring
    _ = _ := by
      rw [integral_sub (ha.sub hb) hd, integral_sub ha hb, core_test_lap q e hq hc he,
        core_test_div q W hq hc hW, sub_neg_eq_add]

private theorem core_local_energy_slice {u₀ : V → V} {v : V → ℝ → V} {p : V → ℝ → ℝ}
    (h : NSGlobalSol 1 u₀ (fun _ _ => 0) v p) (t : ℝ) (ht : 0 ≤ t)
    (q : V → ℝ) (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    (∫ x, q x * derivWithin (fun s => ‖v x s‖ ^ 2 / 2) (Ici 0) t) =
      (∫ x, Δ q x * (‖v x t‖ ^ 2 / 2)) +
      (∫ x, fderiv ℝ q x ((‖v x t‖ ^ 2 / 2 + p x t) • v x t)) -
      ∫ x, q x * ∑ i, ‖fderiv ℝ (v · t) x ((stdOrthonormalBasis ℝ V) i)‖ ^ 2 := by
  classical
  let w : V → V := (v · t)
  let e : V → ℝ := fun x => ‖w x‖ ^ 2 / 2
  let W : V → V := fun x => (e x + p x t) • w x
  let B := stdOrthonormalBasis ℝ V
  let Y : V → ℝ := fun x => ∑ i, ‖fderiv ℝ w x (B i)‖ ^ 2
  have hs : ∀ (y : V) (_ : y ∈ (univ : Set V)), (y, t) ∈ (univ : Set V) ×ˢ Ici 0 :=
    fun y _ => ⟨mem_univ y, ht⟩
  have hw : ContDiff ℝ ∞ w := contDiffOn_univ.mp
    (h.velocity_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) hs)
  have hp : ContDiff ℝ ∞ (p · t) := contDiffOn_univ.mp
    (h.pressure_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) hs)
  have he : ContDiff ℝ ∞ e := by
    change ContDiff ℝ ∞ (fun x => ‖w x‖ ^ 2 / 2)
    first
    | fun_prop
    | have hi : ContDiff ℝ ∞ (fun x => inner ℝ (w x) (w x)) :=
        ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).contDiff.comp hw).clm_apply hw
      simpa only [real_inner_self_eq_norm_sq, div_eq_mul_inv] using
        (show ContDiff ℝ ∞ (fun x => inner ℝ (w x) (w x) * (2 : ℝ)⁻¹) from
          hi.mul contDiff_const)
  have hW : ContDiff ℝ ∞ W := (he.add hp).smul hw
  have hY : Continuous Y := by
    have H (i : Fin (Module.finrank ℝ V)) :
        Continuous (fun x => ‖fderiv ℝ w x (B i)‖ ^ 2) :=
      (((ContinuousLinearMap.apply ℝ V (B i)).continuous.comp
        (hw.fderiv_right (m := ∞) (by simp)).continuous).norm.pow 2)
    unfold Y
    first
    | exact continuous_finsetSum _ (fun i _ => H i)
    | exact continuous_finset_sum _ (fun i _ => H i)
    | fun_prop (disch := apply H)
  refine core_balance_test q e W Y _ hq hc he hW hY ?_
  intro x
  have ht' := core_energy_transport h x t ht
  change derivWithin (fun s => ‖v x s‖ ^ 2 / 2) (Ici 0) t + divR W x =
    inner ℝ (w x) ((1 : ℝ) • Δ w x + 0) at ht'
  simp only [one_smul, add_zero] at ht'
  have hv := core_halfSq_lap w hw x
  change Δ e x = Y x + inner ℝ (w x) (Δ w x) at hv
  change derivWithin (fun s => ‖v x s‖ ^ 2 / 2) (Ici 0) t = Δ e x - divR W x - Y x
  linarith only [ht', hv]



end Problem
