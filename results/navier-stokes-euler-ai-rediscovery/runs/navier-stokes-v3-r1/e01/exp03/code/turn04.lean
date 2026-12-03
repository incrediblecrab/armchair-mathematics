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


namespace VortexScreen

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev H : Set (V × ℝ) := Set.univ ×ˢ Set.Ici 0

noncomputable def skew (D : (V × ℝ) →L[ℝ] V) (a b : V) : ℝ :=
  inner ℝ (D (a, 0)) b - inner ℝ (D (b, 0)) a

theorem skew_bound (D : (V × ℝ) →L[ℝ] V) (a b : V) :
    |skew D a b| ≤ 2 * ‖D‖ * ‖a‖ * ‖b‖ := by
  have hpair (z : V) : ‖(z, (0 : ℝ))‖ = ‖z‖ := by simp [Prod.norm_def]
  have hterm (u w : V) :
      |inner ℝ (D (u, 0)) w| ≤ ‖D‖ * ‖u‖ * ‖w‖ := by
    calc
      _ ≤ ‖D (u, 0)‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa only [hpair] using D.le_opNorm (u, (0 : ℝ))) (norm_nonneg w)
  calc
    |skew D a b| ≤ |inner ℝ (D (a, 0)) b| + |inner ℝ (D (b, 0)) a| := by
      simpa only [skew, sub_eq_add_neg, abs_neg] using
        (abs_add_le (inner ℝ (D (a, 0)) b) (-inner ℝ (D (b, 0)) a))
    _ ≤ ‖D‖ * ‖a‖ * ‖b‖ + ‖D‖ * ‖b‖ * ‖a‖ := add_le_add (hterm a b) (hterm b a)
    _ = _ := by ring

theorem force_bound {f : V → ℝ → V} (hf : AdmissibleForce f) (a b : V) :
    ∃ B : ℝ, ∀ x : V, ∀ t : ℝ, 0 ≤ t →
      |skew (fderivWithin ℝ (↿f) H (x, t)) a b| ≤ B := by
  obtain ⟨C, hC⟩ := hf.decay 1 0
  refine ⟨2 * C * ‖a‖ * ‖b‖, ?_⟩
  intro x t ht
  have hs : UniqueDiffOn ℝ H := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  have hx : (x, t) ∈ H := ⟨Set.mem_univ _, ht⟩
  have hD : ‖fderivWithin ℝ (↿f) H (x, t)‖ ≤ C := by
    rw [← norm_iteratedFDerivWithin_one (↿f) (hs (x, t) hx)]
    simpa [H] using hC x t ht
  exact (skew_bound _ a b).trans (by gcongr)

theorem pressure_deriv {q : V → ℝ} (hq : ContDiff ℝ 2 q) (x : V) :
    HasFDerivAt (gradient q)
      ((InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ q) x)) x := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ q) := hq.fderiv_right (by norm_num)
  exact (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
    x ((h1.differentiable (by norm_num) x).hasFDerivAt)

theorem pressure_symm {q : V → ℝ} (hq : ContDiff ℝ 2 q) (x a b : V) :
    inner ℝ (fderiv ℝ (gradient q) x a) b =
      inner ℝ (fderiv ℝ (gradient q) x b) a := by
  have hsymm : IsSymmSndFDerivAt ℝ q x :=
    hq.contDiffAt.isSymmSndFDerivAt (by norm_num)
  rw [(pressure_deriv hq x).fderiv]
  change (InnerProductSpace.toDual ℝ V
      ((InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (fderiv ℝ q) x a))) b =
    (InnerProductSpace.toDual ℝ V
      ((InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (fderiv ℝ q) x b))) a
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hsymm a b

noncomputable def liftSpace : V →L[ℝ] V × ℝ :=
  (ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] ℝ)

theorem slice_deriv {f : V → ℝ → V} (hf : AdmissibleForce f)
    (x : V) (t : ℝ) (ht : 0 ≤ t) :
    HasFDerivAt (fun z : V => f z t)
      ((fderivWithin ℝ (↿f) H (x, t)).comp liftSpace) x := by
  have hx : (x, t) ∈ H := ⟨Set.mem_univ _, ht⟩
  have hD : HasFDerivWithinAt (↿f) (fderivWithin ℝ (↿f) H (x, t)) H (x, t) :=
    (hf.smooth.differentiableOn (by norm_num) _ hx).hasFDerivWithinAt
  have hp : HasFDerivAt (fun z : V => (z, t)) liftSpace x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hm : Set.MapsTo (fun z : V => (z, t)) Set.univ H :=
    fun z _ => ⟨Set.mem_univ _, ht⟩
  have hh := hD.comp (f := fun z : V => (z, t)) x hp.hasFDerivWithinAt hm
  exact hasFDerivWithinAt_univ.mp hh

theorem scaled_skew {f : V → ℝ → V} (hf : AdmissibleForce f)
    {q : V → ℝ} (hq : ContDiff ℝ 2 q) (c d t : ℝ) (ht : 0 ≤ t) {R : V → V}
    (hR : R = fun z => c • (f (d • z) t - gradient q (d • z))) (y a b : V) :
    inner ℝ (fderiv ℝ R y a) b - inner ℝ (fderiv ℝ R y b) a =
      (c * d) * skew (fderivWithin ℝ (↿f) H (d • y, t)) a b := by
  let D := fderivWithin ℝ (↿f) H (d • y, t)
  let G := fderiv ℝ (gradient q) (d • y)
  have hf' : HasFDerivAt (fun z : V => f z t) (D.comp liftSpace) (d • y) :=
    slice_deriv hf _ t ht
  have hq' : HasFDerivAt (gradient q) G (d • y) :=
    (pressure_deriv hq _).differentiableAt.hasFDerivAt
  have hd : HasFDerivAt (fun z : V => d • z) (d • ContinuousLinearMap.id ℝ V) y :=
    (hasFDerivAt_id y).const_smul d
  have hcomp := ((hf'.sub hq').comp (f := fun z : V => d • z) y hd).const_smul c
  have hres : HasFDerivAt R
      (c • ((D.comp liftSpace - G).comp (d • ContinuousLinearMap.id ℝ V))) y := by
    rw [hR]
    exact hcomp
  have hact (u : V) : fderiv ℝ R y u = (c * d) • (D (u, 0) - G u) := by
    rw [hres.fderiv]
    change c • ((D.comp liftSpace - G) (d • u)) = _
    rw [map_smul, smul_smul] <;> rfl
  have hsymm : inner ℝ (G a) b = inner ℝ (G b) a := pressure_symm hq _ _ _
  change _ = (c * d) * skew D a b
  simp only [hact, real_inner_smul_left, inner_sub_left, skew]
  rw [hsymm]
  ring

theorem squeeze (r B T : ℝ) (hT : 0 < T)
    (h : ∀ s : ℝ, 0 < s → s < T → |r| ≤ s ^ 2 * B) : r = 0 := by
  by_contra hr
  have hr' : 0 < |r| := abs_pos.mpr hr
  have hd : 0 < |B| + 1 := by positivity
  let s := min (min (T / 2) 1) (|r| / (|B| + 1))
  have hs : 0 < s := lt_min (lt_min (by linarith) zero_lt_one) (div_pos hr' hd)
  have hsT : s < T :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hs1 : s ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hsr : s * (|B| + 1) ≤ |r| := (le_div_iff₀ hd).mp (min_le_right _ _)
  have hsq : s ^ 2 ≤ s := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have hb : s ^ 2 * B ≤ s * |B| :=
    (mul_le_mul_of_nonneg_left (le_abs_self B) (sq_nonneg s)).trans
      (mul_le_mul_of_nonneg_right hsq (abs_nonneg B))
  linarith [h s hs hsT]

theorem profile_screen {f : V → ℝ → V} (hf : AdmissibleForce f)
    {T : ℝ} (hT : 0 < T) {R : V → V}
    (hbalance : ∀ s : ℝ, 0 < s → s < T → ∃ q : V → ℝ, ContDiff ℝ 2 q ∧
      R = fun z => (s * Real.sqrt s) •
        (f (Real.sqrt s • z) (T - s) - gradient q (Real.sqrt s • z))) (y a b : V) :
    inner ℝ (fderiv ℝ R y a) b = inner ℝ (fderiv ℝ R y b) a := by
  obtain ⟨B, hB⟩ := force_bound hf a b
  apply sub_eq_zero.mp
  apply squeeze _ B T hT
  intro s hs hsT
  obtain ⟨q, hq, hR⟩ := hbalance s hs hsT
  have heq := scaled_skew hf hq (s * Real.sqrt s) (Real.sqrt s) (T - s)
    (sub_nonneg.mpr hsT.le) hR y a b
  have hd : s * Real.sqrt s * Real.sqrt s = s ^ 2 := by
    rw [mul_assoc, ← sq, Real.sq_sqrt hs.le, sq]
  rw [heq, hd, abs_mul, abs_of_nonneg (sq_nonneg s)]
  exact mul_le_mul_of_nonneg_left (hB _ _ (sub_nonneg.mpr hsT.le)) (sq_nonneg s)

end VortexScreen



end Problem
