import Mathlib

namespace Problem

open ContDiff Set MeasureTheory

noncomputable
def divR (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin 3))

structure AdmissibleInit (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  cinf : ContDiff ℝ ∞ u₀
  solenoidal : ∀ x, divR u₀ x = 0
  rapid_decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

structure EulerGlobalSol
    (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  equation : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      -gradient (p · t) x
  incompressible : ∀ x, ∀ t ≥ 0, divR (v · t) x = 0
  init : ∀ x, v x 0 = u₀ x
  v_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Set.Ici 0)
  p_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)
  square_integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  bounded_energy : ∃ E : ℝ, ∀ t ≥ 0, (∫ x : EuclideanSpace ℝ (Fin 3), ‖v x t‖ ^ 2) < E

def P : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    AdmissibleInit u₀ → ∃ v p, EulerGlobalSol u₀ v p


open MeasureTheory

private abbrev SimSpace := EuclideanSpace ℝ (Fin 3)

private theorem sim_dilate_integral (f : SimSpace → ℝ) {k : ℝ} (hk : 0 < k) :
    (∫ x : SimSpace, f (k • x)) = (k ^ (3 : ℕ))⁻¹ * ∫ x, f x := by
  let d : SimSpace ≃ₜ SimSpace := {
    toFun := fun x => k • x
    invFun := fun x => k⁻¹ • x
    left_inv := fun x => by simp [smul_smul, hk.ne']
    right_inv := fun x => by simp [smul_smul, hk.ne']
    continuous_toFun := continuous_const.smul continuous_id
    continuous_invFun := continuous_const.smul continuous_id }
  have hm : MeasurableEmbedding (fun x : SimSpace => k • x) :=
    d.toMeasurableEquiv.measurableEmbedding
  calc
    _ = ∫ y, f y ∂Measure.map (fun x : SimSpace => k • x) volume :=
      (hm.integral_map f).symm
    _ = _ := by
      rw [Measure.map_addHaar_smul volume hk.ne', integral_smul_measure]
      simp [SimSpace, finrank_euclideanSpace, abs_of_pos hk, smul_eq_mul]

theorem similarity_energy_dilation (U : SimSpace → SimSpace) (A : ℝ)
    {k : ℝ} (hk : 0 < k) :
    (∫ x : SimSpace, ‖A • U (k • x)‖ ^ 2) =
      (A ^ 2 * (k ^ (3 : ℕ))⁻¹) * ∫ y, ‖U y‖ ^ 2 := by
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_const_mul, sim_dilate_integral (fun y => ‖U y‖ ^ 2) hk, mul_assoc]

private theorem similarity_derivative (U : SimSpace → SimSpace) (A k : ℝ) (x e : SimSpace)
    (hU : DifferentiableAt ℝ U (k • x)) :
    fderiv ℝ (fun y => A • U (k • y)) x e =
      (A * k) • fderiv ℝ U (k • x) e := by
  have hd : HasFDerivAt (fun y => A • U (k • y))
      (A • (fderiv ℝ U (k • x)).comp (k • ContinuousLinearMap.id ℝ SimSpace)) x :=
    (hU.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul k)).const_smul A
  rw [hd.fderiv]
  simp [smul_smul]

private noncomputable def simHelDensity (U : SimSpace → SimSpace) (x : SimSpace) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let d := fderiv ℝ U x
  U x 0 * (d (e 1) 2 - d (e 2) 1) +
  U x 1 * (d (e 2) 0 - d (e 0) 2) +
  U x 2 * (d (e 0) 1 - d (e 1) 0)

private theorem similarity_helicity_density (U : SimSpace → SimSpace) (A k : ℝ)
    (x : SimSpace) (hU : DifferentiableAt ℝ U (k • x)) :
    simHelDensity (fun y => A • U (k • y)) x = A^2 * k * simHelDensity U (k • x) := by
  have hd (e : SimSpace) := similarity_derivative U A k x e hU
  simp only [simHelDensity, hd, PiLp.smul_apply, smul_eq_mul]
  ring

theorem similarity_helicity_dilation (U : SimSpace → SimSpace) (hU : Differentiable ℝ U)
    (A : ℝ) {k : ℝ} (hk : 0 < k) :
    (∫ x : SimSpace, simHelDensity (fun y => A • U (k • y)) x) =
      (A ^ 2 * k * (k ^ (3 : ℕ))⁻¹) * ∫ y, simHelDensity U y := by
  have hd (x : SimSpace) := similarity_helicity_density U A k x (hU _)
  simp_rw [hd]
  rw [integral_const_mul, sim_dilate_integral (simHelDensity U) hk, mul_assoc (A ^ 2 * k)]

private theorem similarity_factors (a b : ℝ) {s : ℝ} (hs : 0 < s) :
    (s ^ (-a)) ^ (2 : ℕ) * ((s ^ (-b)) ^ (3 : ℕ))⁻¹ = s ^ (3*b - 2*a) ∧
    (s ^ (-a)) ^ (2 : ℕ) * s ^ (-b) * ((s ^ (-b)) ^ (3 : ℕ))⁻¹ =
      s ^ (2*b - 2*a) := by
  have hp (q : ℝ) (n : ℕ) : (s ^ q) ^ n = s ^ (q * (n : ℝ)) := by
    rw [Real.rpow_mul hs.le, Real.rpow_natCast]
  simp only [hp, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
  constructor <;> apply congrArg (fun z : ℝ => s ^ z) <;> push_cast <;> ring



end Problem
