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

-- library carried over from navier-stokes-v3-r1

-- from e01/library/l00
namespace Problem

open ContDiff Set InnerProductSpace MeasureTheory

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)

theorem force_slice_pointwise {f : Space3 → ℝ → Space3} (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 ≤ t →
      ‖f x t‖ ≤ C / (1 + t)^3 / (1 + ‖x‖)^3 := by
  obtain ⟨C, hC⟩ := hf.decay 0 6
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x t ht
  have h₀ : ‖(↿f) (x,t)‖ ≤ C / (1 + ‖x‖ + t) ^ (6 : ℝ) := by
    simpa using hC x t ht
  change ‖f x t‖ ≤ C / (1 + ‖x‖ + t) ^ (6 : ℝ) at h₀
  rw [Real.rpow_ofNat] at h₀
  have h₁ : 1 + t ≤ 1 + ‖x‖ + t := by linarith [norm_nonneg x]
  have h₂ : 1 + ‖x‖ ≤ 1 + ‖x‖ + t := by linarith
  have hd : (1 + t)^3 * (1 + ‖x‖)^3 ≤ (1 + ‖x‖ + t)^6 := calc
    _ ≤ (1 + ‖x‖ + t)^3 * (1 + ‖x‖ + t)^3 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3)
        (pow_le_pow_left₀ (by positivity) h₂ 3) (by positivity) (by positivity)
    _ = _ := by ring
  calc
    ‖f x t‖ ≤ C / (1 + ‖x‖ + t)^6 := h₀
    _ ≤ max C 0 / (1 + ‖x‖ + t)^6 :=
      div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 / ((1 + t)^3 * (1 + ‖x‖)^3) :=
      div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hd
    _ = _ := by rw [div_div]

theorem force_slice_continuous {f : Space3 → ℝ → Space3}
    (hf : AdmissibleForce f) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x => f x t) := by
  have hm : MapsTo (fun x : Space3 => (x, t)) univ (univ ×ˢ Ici 0) :=
    fun x _ => ⟨mem_univ x, ht⟩
  exact continuousOn_univ.mp (hf.smooth.continuousOn.comp (by fun_prop) hm)

private noncomputable def spatialWeight (x : Space3) : ℝ := ((1 + ‖x‖)^3)⁻¹

private theorem spatialWeight_nonneg (x : Space3) : 0 ≤ spatialWeight x := by
  unfold spatialWeight
  positivity

private theorem spatialWeight_memLp : MemLp spatialWeight 2 := by
  have hw : Continuous spatialWeight := by
    have h : Continuous (fun x : Space3 => (1 + ‖x‖)^3) := by fun_prop
    exact h.inv₀ (fun x => by dsimp; positivity)
  apply (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).2
  have hi : Integrable (fun x : Space3 => (1 + ‖x‖) ^ (-(6 : ℝ))) :=
    integrable_one_add_norm (by norm_num [Space3])
  refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
  change (1 + ‖x‖) ^ (-(6 : ℝ)) = ‖spatialWeight x‖^2
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, Real.norm_eq_abs,
    abs_of_nonneg (spatialWeight_nonneg x)]
  unfold spatialWeight
  rw [inv_pow, ← pow_mul]

set_option maxHeartbeats 2000000 in
theorem force_slice_L2_bound {f : Space3 → ℝ → Space3} (hf : AdmissibleForce f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t, 0 ≤ t →
      MemLp (fun x => f x t) 2 ∧
      (eLpNorm (fun x => f x t) 2).toReal ≤ A / (1+t)^3 := by
  obtain ⟨C, hC, hbound⟩ := force_slice_pointwise hf
  let W : ℝ := (eLpNorm spatialWeight 2).toReal
  refine ⟨C * W, mul_nonneg hC ENNReal.toReal_nonneg, ?_⟩
  intro t ht
  let c : ℝ := C / (1+t)^3
  have hc : 0 ≤ c := div_nonneg hC (by positivity)
  have hmajor : ∀ᵐ x ∂volume, ‖f x t‖ ≤ ‖(c • spatialWeight) x‖ :=
    Filter.Eventually.of_forall fun x => by
      change ‖f x t‖ ≤ ‖c * spatialWeight x‖
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (spatialWeight_nonneg x))]
      simpa only [c, spatialWeight, div_eq_mul_inv] using hbound x t ht
  have hg : MemLp (c • spatialWeight) 2 volume := spatialWeight_memLp.const_smul c
  have hfmeas := (force_slice_continuous hf ht).aestronglyMeasurable (μ := volume)
  refine ⟨hg.mono hfmeas hmajor, ?_⟩
  calc
    _ ≤ (eLpNorm (c • spatialWeight) 2 volume).toReal :=
      ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (eLpNorm_mono_ae hmajor)
    _ = c * W := by
      rw [eLpNorm_const_smul, ENNReal.toReal_mul]
      simp [W, Real.norm_eq_abs, abs_of_nonneg hc]
    _ = _ := by change C / (1+t)^3 * W = C * W / (1+t)^3; ring

theorem scalar_energy_bound {A : ℝ} (hA : 0 ≤ A) {E : ℝ → ℝ}
    (hn : ∀ t ≥ 0, 0 ≤ E t) (hc : ContinuousOn E (Ici 0))
    (hd : ∀ t > 0, DifferentiableAt ℝ E t)
    (he : ∀ t > 0, deriv E t ≤ 2 * (A / (1+t)^3) * Real.sqrt (E t)) :
    ∀ t ≥ 0, 1 + E t ≤ (1 + E 0) * Real.exp (A / 2) := by
  let B : ℝ → ℝ := fun t => (A / 2) / (1+t)^2
  let F : ℝ → ℝ := fun t => (1 + E t) * Real.exp (B t)
  have hB (x : ℝ) (hx : 0 ≤ x) : HasDerivAt B (-(A / (1+x)^3)) x := by
    have hp : 0 < 1 + x := by linarith
    have hden := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
    change HasDerivAt (fun s : ℝ => 1 + s) ((0 : ℝ) + 1) x at hden
    rw [zero_add] at hden
    have hq := (hasDerivAt_const x (A / 2)).div (hden.pow 2) (pow_ne_zero 2 hp.ne')
    change HasDerivAt B _ x at hq
    convert hq using 1 <;> first
      | rfl
      | (try norm_num [Pi.pow_apply]) <;> field_simp [hp.ne'] <;> ring
  have hF (x : ℝ) (hx : 0 < x) :
      HasDerivAt F (Real.exp (B x) * (deriv E x - A / (1+x)^3 * (1 + E x))) x := by
    have hu := (hasDerivAt_const x (1 : ℝ)).add (hd x hx).hasDerivAt
    change HasDerivAt (fun s : ℝ => 1 + E s) (0 + deriv E x) x at hu
    rw [zero_add] at hu
    have hprod := hu.mul ((Real.hasDerivAt_exp (B x)).comp x (hB x hx.le))
    change HasDerivAt F _ x at hprod
    convert hprod using 1 <;> first
      | rfl
      | (try dsimp only [Function.comp_apply]) <;> ring
  have hcB : ContinuousOn B (Ici 0) :=
    fun x hx => (hB x hx).continuousAt.continuousWithinAt
  have hcF : ContinuousOn F (Ici 0) :=
    (continuousOn_const.add hc).mul (Real.continuous_exp.comp_continuousOn hcB)
  have hanti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hcF
    · intro x hx
      rw [interior_Ici] at hx
      exact (hF x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 0 < x := hx
      rw [(hF x hx').deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      apply sub_nonpos.mpr
      have hs : 2 * Real.sqrt (E x) ≤ 1 + E x := by
        nlinarith [Real.sq_sqrt (hn x hx'.le), sq_nonneg (Real.sqrt (E x) - 1)]
      calc
        deriv E x ≤ 2 * (A / (1+x)^3) * Real.sqrt (E x) := he x hx'
        _ = A / (1+x)^3 * (2 * Real.sqrt (E x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  intro t ht
  have hexp : 1 ≤ Real.exp (B t) := calc
    1 = Real.exp 0 := Real.exp_zero.symm
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [B]; positivity)
  calc
    1 + E t ≤ F t := by
      simpa only [F, mul_one] using
        mul_le_mul_of_nonneg_left hexp (show 0 ≤ 1 + E t by linarith [hn t ht])
    _ ≤ F 0 := hanti (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr ht) ht
    _ = _ := by simp [F, B]

noncomputable def kineticEnergy (v : Space3 → ℝ → Space3) (t : ℝ) : ℝ :=
  ∫ x : Space3, ‖v x t‖ ^ 2

theorem bounded_energy_of_energy_inequality {f v : Space3 → ℝ → Space3}
    (hf : AdmissibleForce f)
    (hc : ContinuousOn (kineticEnergy v) (Ici 0))
    (hd : ∀ t > 0, DifferentiableAt ℝ (kineticEnergy v) t)
    (he : ∀ t > 0, deriv (kineticEnergy v) t ≤
      2 * (eLpNorm (fun x => f x t) 2).toReal * Real.sqrt (kineticEnergy v t)) :
    ∃ M : ℝ, ∀ t ≥ 0, (∫ x : Space3, ‖v x t‖ ^ 2) < M := by
  obtain ⟨A, hA, hforce⟩ := force_slice_L2_bound hf
  have hn (t : ℝ) (_ht : 0 ≤ t) : 0 ≤ kineticEnergy v t := by
    unfold kineticEnergy
    exact integral_nonneg fun x => sq_nonneg _
  have heA (t : ℝ) (ht : 0 < t) :
      deriv (kineticEnergy v) t ≤ 2 * (A / (1+t)^3) * Real.sqrt (kineticEnergy v t) :=
    (he t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hforce t ht.le).2 (by norm_num)) (Real.sqrt_nonneg _))
  refine ⟨(1 + kineticEnergy v 0) * Real.exp (A / 2), ?_⟩
  intro t ht
  change kineticEnergy v t < _
  linarith only [scalar_energy_bound hA hn hc hd heA t ht]

end Problem

open ContDiff Set Filter InnerProductSpace MeasureTheory
open scoped Laplacian RealInnerProductSpace

private abbrev MatV := EuclideanSpace ℝ (Fin 3)

private theorem mat_interior {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : MatV × ℝ → B} (h : ContDiffOn ℝ ∞ F (univ ×ˢ Ici 0))
    {s : ℝ} (hs : 0 < s) (y : MatV) : ContDiffAt ℝ ∞ F (y, s) := by
  apply h.contDiffAt
  exact prod_mem_nhds (by simp) (Ici_mem_nhds hs)

private theorem mat_spatial {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : MatV × ℝ → B) {y : MatV} {s : ℝ}
    (h : DifferentiableAt ℝ F (y, s)) (d : MatV) :
    fderiv ℝ (fun w => F (w, s)) y d = fderiv ℝ F (y, s) (d, 0) := by
  have hi : HasFDerivAt (fun w : MatV => w) (ContinuousLinearMap.id ℝ MatV) y :=
    hasFDerivAt_id _
  have hc : HasFDerivAt (fun _ : MatV => s) (0 : MatV →L[ℝ] ℝ) y :=
    hasFDerivAt_const _ _
  have hj : HasFDerivAt (fun w : MatV => (w, s))
      ((ContinuousLinearMap.id ℝ MatV).prod (0 : MatV →L[ℝ] ℝ)) y := hi.prodMk hc
  exact congrArg (fun L : MatV →L[ℝ] B => L d) (h.hasFDerivAt.comp y hj).fderiv

private theorem mat_diffD {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : MatV × ℝ → B} {z : MatV × ℝ} (h : ContDiffAt ℝ ∞ F z) :
    DifferentiableAt ℝ (fderiv ℝ F) z := by
  have h' : ContDiffAt ℝ 1 (fderiv ℝ F) z := h.fderiv_right (by norm_num)
  exact h'.differentiableAt (by norm_num)

private theorem mat_symm {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] {F : MatV × ℝ → B} {z : MatV × ℝ}
    (h : ContDiffAt ℝ ∞ F z) (k l : MatV × ℝ) :
    fderiv ℝ (fderiv ℝ F) z k l = fderiv ℝ (fderiv ℝ F) z l k := by
  have hh : IsSymmSndFDerivAt ℝ F z := h.isSymmSndFDerivAt (by norm_num)
  exact hh k l

private theorem mat_prod {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {a : ℝ → A} {b : ℝ → B} {da : A} {db : B} {s : ℝ}
    (ha : HasDerivAt a da s) (hb : HasDerivAt b db s) :
    HasDerivAt (fun r => (a r, b r)) (da, db) s := ha.prodMk hb

private theorem mat_chain {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : A → B} {L : A →L[ℝ] B} {z : A} {c : ℝ → A} {d : A} {s : ℝ}
    (h : HasFDerivAt F L z) (hc : HasDerivAt c d s) (hb : c s = z) :
    HasDerivAt (fun r => F (c r)) (L d) s := by
  subst z
  exact h.comp_hasDerivAt s hc

private theorem mat_apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {L : ℝ → A →L[ℝ] B} {L' : A →L[ℝ] B} {w : ℝ → A} {w' : A} {s : ℝ}
    (hL : HasDerivAt L L' s) (hw : HasDerivAt w w' s) :
    HasDerivAt (fun r => L r (w r)) (L' (w s) + L s w') s := by
  simpa only [add_comm] using hL.clm_apply hw

private noncomputable abbrev matTest (e : MatV) : MatV →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ MatV e

private theorem matTest_gradient (g : MatV → ℝ) (e y : MatV) :
    matTest e (gradient g y) = fderiv ℝ g y e := by
  change ⟪e, gradient g y⟫_ℝ = _
  rw [real_inner_comm]
  change (InnerProductSpace.toDual ℝ MatV
    ((InnerProductSpace.toDual ℝ MatV).symm (fderiv ℝ g y))) e = _
  simp

set_option maxHeartbeats 2000000 in
theorem NSGlobalSol.material_vorticity_pair {ν : ℝ} {u₀ : MatV → MatV}
    {f v : MatV → ℝ → MatV} {p : MatV → ℝ → ℝ}
    (h : NSGlobalSol ν u₀ f v p) {t : ℝ} (ht : 0 < t)
    (X : ℝ → MatV) (hX : HasDerivAt X (v (X t) t) t) (a b : MatV) :
    let L := fderiv ℝ (v · t) (X t)
    let G := fun y => ν • Δ (v · t) y + f y t
    let dG := fun (d e : MatV) =>
      deriv (fun r : ℝ => ⟪e, G (X t + r • d)⟫_ℝ) 0
    HasDerivAt (fun r =>
      ⟪b, fderiv ℝ (v · r) (X r) a⟫_ℝ - ⟪a, fderiv ℝ (v · r) (X r) b⟫_ℝ)
      (dG a b - dG b a + ⟪a, L (L b)⟫_ℝ - ⟪b, L (L a)⟫_ℝ) t := by
  let x := X t
  let z := (x, t)
  let u := v x t
  let F : MatV × ℝ → MatV := ↿v
  let Q : MatV × ℝ → ℝ := ↿p
  let D := fderiv ℝ F
  let J := fderiv ℝ Q
  let H := fderiv ℝ D z
  let K := fderiv ℝ J z
  let L := fderiv ℝ (v · t) x
  let G := fun y => ν • Δ (v · t) y + f y t
  let dg := fun (d e : MatV) => deriv (fun r : ℝ => matTest e (G (x + r • d))) 0
  have regF {s : ℝ} (hs : 0 < s) (y : MatV) : ContDiffAt ℝ ∞ F (y, s) :=
    mat_interior (F := F) h.velocity_smooth hs y
  have regQ (y : MatV) : ContDiffAt ℝ ∞ Q (y, t) :=
    mat_interior (F := Q) h.pressure_smooth ht y
  have space {s : ℝ} (hs : 0 < s) (y d : MatV) :
      fderiv ℝ (v · s) y d = D (y, s) (d, 0) :=
    mat_spatial F ((regF hs y).differentiableAt (by norm_num)) d
  have time (y : MatV) : derivWithin (v y) (Ici 0) t = D (y, t) (0, 1) := by
    have hc : HasDerivAt (fun r : ℝ => (y, r)) (0, 1) t :=
      mat_prod (hasDerivAt_const _ _) (hasDerivAt_id _)
    have hv : HasDerivAt (v y) (D (y, t) (0, 1)) t :=
      mat_chain ((regF ht y).differentiableAt (by norm_num)).hasFDerivAt hc rfl
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
    exact hv.deriv
  have split (e y : MatV) :
      matTest e (G y) = matTest e (D (y, t) (v y t, 1)) + J (y, t) (e, 0) := by
    have hm : G y = D (y, t) (v y t, 1) + gradient (p · t) y := by
      calc
        G y = (ν • Δ (v · t) y - gradient (p · t) y + f y t) +
            gradient (p · t) y := by dsimp only [G]; abel
        _ = _ := by
          rw [← h.equation y t ht.le, time y, space ht y (v y t), ← map_add]
          change D (y, t) (0 + v y t, (1 : ℝ) + 0) + _ = _
          simp only [zero_add, add_zero]
    rw [hm, map_add, matTest_gradient]
    exact congrArg (fun w => matTest e (D (y, t) (v y t, 1)) + w)
      (mat_spatial Q ((regQ y).differentiableAt (by norm_num)) e)
  have hF : HasFDerivAt F (D z) z :=
    ((regF ht x).differentiableAt (by norm_num)).hasFDerivAt
  have hD : HasFDerivAt D H z := (mat_diffD (regF ht x)).hasFDerivAt
  have hJ : HasFDerivAt J K z := (mat_diffD (regQ x)).hasFDerivAt
  have line_calc (d e : MatV) :
      dg d e = matTest e (H (d, 0) (u, 1)) + matTest e (L (L d)) +
        K (d, 0) (e, 0) := by
    let l := fun r : ℝ => x + r • d
    have h0 : l 0 = x := by simp [l]
    have hl : HasDerivAt l d 0 := by
      have hd : HasDerivAt (fun r : ℝ => r • d) d 0 := by
        first
        | simpa using (hasDerivAt_id (0 : ℝ)).smul_const d
        | simpa using (hasDerivAt_id (0 : ℝ)).smul (hasDerivAt_const (0 : ℝ) d)
      have hh := (hasDerivAt_const (0 : ℝ) x).add hd
      change HasDerivAt l ((0 : MatV) + d) 0 at hh
      rwa [zero_add] at hh
    have hc : HasDerivAt (fun r => (l r, t)) (d, 0) 0 :=
      mat_prod hl (hasDerivAt_const _ _)
    have hb : (l 0, t) = z := by simp [h0, z]
    have hv : HasDerivAt (fun r => v (l r) t) (L d) 0 := by
      rw [show L d = D z (d, 0) from space ht x d]
      exact mat_chain hF hc hb
    have hdv : HasDerivAt (fun r => (v (l r) t, (1 : ℝ))) (L d, 0) 0 :=
      mat_prod hv (hasDerivAt_const _ _)
    have hDL : HasDerivAt (fun r => D (l r, t)) (H (d, 0)) 0 := mat_chain hD hc hb
    have hJL : HasDerivAt (fun r => J (l r, t)) (K (d, 0)) 0 := mat_chain hJ hc hb
    have hM := mat_apply hDL hdv
    have hP := mat_apply hJL
      (show HasDerivAt (fun _ : ℝ => (e, (0 : ℝ))) 0 (0 : ℝ) from hasDerivAt_const _ _)
    have hsum := ((matTest e).hasFDerivAt.comp_hasDerivAt 0 hM).add hP
    have heq : (fun r : ℝ => matTest e (G (l r))) =
        fun r : ℝ => matTest e (D (l r, t) (v (l r) t, 1)) + J (l r, t) (e, 0) :=
      funext fun r => split e (l r)
    have hdg : dg d e =
        matTest e (H (d, 0) (v (l 0) t, 1) + D (l 0, t) (L d, 0)) +
          (K (d, 0) (e, 0) + J (l 0, t) 0) := by
      change deriv (fun r : ℝ => matTest e (G (l r))) 0 = _
      rw [heq]
      exact hsum.deriv
    simpa only [h0, map_add, map_zero, add_zero,
      show L (L d) = D (x, t) (L d, 0) from space ht x (L d)] using hdg
  have hpath : HasDerivAt (fun r => (X r, r)) (u, 1) t :=
    mat_prod hX (hasDerivAt_id _)
  have obs (d e : MatV) :
      HasDerivAt (fun r => matTest e (fderiv ℝ (v · r) (X r) d))
        (matTest e (H (u, 1) (d, 0))) t := by
    have hDX : HasDerivAt (fun r => D (X r, r)) (H (u, 1)) t :=
      mat_chain hD hpath rfl
    have hd := mat_apply hDX
      (show HasDerivAt (fun _ : ℝ => (d, (0 : ℝ))) 0 t from hasDerivAt_const _ _)
    have hd' : HasDerivAt (fun r => D (X r, r) (d, 0)) (H (u, 1) (d, 0)) t := by
      simpa only [map_zero, add_zero] using hd
    have hh : HasDerivAt (fun r => matTest e (D (X r, r) (d, 0)))
        (matTest e (H (u, 1) (d, 0))) t := by
      first
      | exact mat_chain (A := MatV) (B := ℝ) (F := fun w => matTest e w)
          (L := matTest e) (matTest e).hasFDerivAt hd' rfl
      | exact (matTest e).hasFDerivAt.comp_hasDerivAt t hd'
      | have hp : HasDerivAt (fun _ : ℝ => matTest e) (0 : MatV →L[ℝ] ℝ) t :=
          hasDerivAt_const _ _
        simpa only [ContinuousLinearMap.zero_apply, zero_add] using
          mat_apply (A := MatV) (B := ℝ) hp hd'
    apply hh.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with r hr
    rw [space hr (X r) d]
  have hsH (d : MatV) : H (u, 1) (d, 0) = H (d, 0) (u, 1) :=
    mat_symm (regF ht x) _ _
  have hsK : K (a, 0) (b, 0) = K (b, 0) (a, 0) := mat_symm (regQ x) _ _
  have rate : dg a b - dg b a + matTest a (L (L b)) - matTest b (L (L a)) =
      matTest b (H (u, 1) (a, 0)) - matTest a (H (u, 1) (b, 0)) := by
    rw [line_calc a b, line_calc b a, hsH a, hsH b, hsK]
    ring
  change HasDerivAt _ (dg a b - dg b a + matTest a (L (L b)) - matTest b (L (L a))) t
  rw [rate]
  exact (obs a b).sub (obs b a)

private theorem mat_weighted_budget {s T c : ℝ} (hst : s ≤ T) (hc : 0 < c)
    {W R B : ℝ → ℝ} (hW : ∀ r ∈ Icc s T, HasDerivAt W (R r) r)
    (hB : Continuous B)
    (hbound : ∀ r ∈ Icc s T, (T-r)^2 * (c * (W r)^2 - R r) ≤ B r) :
    (T-s)^2 * W s ≤ (T-s)/c + ∫ r in s..T, B r := by
  let Q := fun r : ℝ => ∫ z in s..r, B z
  have hQ (r : ℝ) : HasDerivAt Q (B r) r := by
    dsimp only [Q]
    first
    | exact (hB.integral_hasStrictDerivAt s r).hasDerivAt
    | exact hB.integral_hasDerivAt s r
    | apply intervalIntegral.integral_hasDerivAt_right
      · exact hB.intervalIntegrable _ _
      · first
        | exact hB.stronglyMeasurable.stronglyMeasurableAtFilter _ _
        | exact hB.aestronglyMeasurable.stronglyMeasurableAtFilter
        | exact hB.aestronglyMeasurable.stronglyMeasurableAtFilter _
        | exact hB.stronglyMeasurableAtFilter _ _
        | exact?
      · exact hB.continuousAt
  let F := fun r : ℝ => (T-r)^2 * W r + Q r + r/c
  have hF (r : ℝ) (hr : r ∈ Icc s T) :
      HasDerivAt F ((T-r)^2 * R r - 2*(T-r)*W r + B r + 1/c) r := by
    have hl := (hasDerivAt_const r T).sub (hasDerivAt_id r)
    change HasDerivAt (fun y : ℝ => T-y) (0-1) r at hl
    have hd := ((((hl.pow 2).mul (hW r hr)).add (hQ r)).add ((hasDerivAt_id r).div_const c))
    convert hd using 1 <;> first | rfl | (simp [F] <;> ring)
  have hm : MonotoneOn F (Icc s T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s T)
    · exact fun r hr => (hF r hr).continuousAt.continuousWithinAt
    · intro r hr
      exact (hF r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(hF r (interior_subset hr)).deriv]
      have heq : (T-r)^2 * R r - 2*(T-r)*W r + B r + 1/c =
          (B r - (T-r)^2 * (c * (W r)^2 - R r)) + (c*(T-r)*W r - 1)^2/c := by
        field_simp [hc.ne'] <;> ring
      rw [heq]
      exact add_nonneg (sub_nonneg.mpr (hbound r (interior_subset hr)))
        (div_nonneg (sq_nonneg _) hc.le)
  have hend := hm (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  simp [F, Q] at hend
  rw [sub_div]
  linarith only [hend]

/-- Every material trajectory pays a weighted, signed Riccati deficit. The test
does not divide by the vorticity component and permits sign changes. -/
theorem NSGlobalSol.material_deficit_budget {ν : ℝ} {u₀ : MatV → MatV}
    {f v : MatV → ℝ → MatV} {p : MatV → ℝ → ℝ} (h : NSGlobalSol ν u₀ f v p)
    (X : ℝ → MatV) (a b : MatV) {s T c : ℝ} (hs : 0 < s) (hst : s ≤ T) (hc : 0 < c)
    (hX : ∀ r ∈ Icc s T, HasDerivAt X (v (X r) r) r) (B : ℝ → ℝ) (hB : Continuous B) :
    let L := fun t => fderiv ℝ (v · t) (X t)
    let W := fun t => ⟪b, L t a⟫_ℝ - ⟪a, L t b⟫_ℝ
    let G := fun (t : ℝ) (y : MatV) => ν • Δ (v · t) y + f y t
    let dg := fun (t : ℝ) (d e : MatV) =>
      deriv (fun r : ℝ => ⟪e, G t (X t + r • d)⟫_ℝ) 0
    let R := fun t => dg t a b - dg t b a + ⟪a, L t (L t b)⟫_ℝ - ⟪b, L t (L t a)⟫_ℝ
    (∀ r ∈ Icc s T, (T-r)^2 * (c * (W r)^2 - R r) ≤ B r) →
      (T-s)^2 * W s ≤ (T-s)/c + ∫ r in s..T, B r := by
  intro L W G dg R hbound
  apply mat_weighted_budget hst hc (R := R) ?_ hB hbound
  intro r hr
  exact h.material_vorticity_pair (lt_of_lt_of_le hs hr.1) X (hX r hr) a b



end Problem
