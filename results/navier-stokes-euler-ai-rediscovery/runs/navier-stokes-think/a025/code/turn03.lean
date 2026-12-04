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

open Set MeasureTheory
open scoped InnerProductSpace

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

private theorem sparse_work_witness {I : Type*} (k : ℕ) :
    ∀ (A : Fin k → I → ℝ) (X : I → ℝ),
    (¬ ∃ b : Fin k → ℝ, ∀ z, X z = ∑ j, b j * A j z) →
    ∃ m : ℕ, m ≤ k + 1 ∧ ∃ z : Fin m → I, ∃ w : Fin m → ℝ,
      (∀ j, ∑ i, w i * A j (z i) = 0) ∧ ∑ i, w i * X (z i) = 1 := by
  classical
  induction k with
  | zero =>
    intro A X hn
    have hex : ∃ z, X z ≠ 0 := by
      by_contra! h
      exact hn ⟨0, fun z => by simp [h z]⟩
    obtain ⟨q, hq⟩ := hex
    refine ⟨1, by omega, fun _ => q, fun _ => (X q)⁻¹, fun j => Fin.elim0 j, ?_⟩
    simp [hq]
  | succ k ih =>
    intro A X hn
    by_cases hz : ∀ z, A 0 z = 0
    · have hno : ¬ ∃ b : Fin k → ℝ, ∀ z, X z = ∑ j, b j * A j.succ z := by
        rintro ⟨b, hb⟩
        apply hn
        refine ⟨Fin.cons 0 b, fun z => ?_⟩
        simpa [Fin.sum_univ_succ] using hb z
      obtain ⟨m, hm, z, w, hw, hx⟩ := ih (fun j => A j.succ) X hno
      refine ⟨m, by omega, z, w, ?_, hx⟩
      intro j
      refine Fin.cases ?_ (fun i => hw i) j
      simp [hz]
    · push_neg at hz
      obtain ⟨q, hq⟩ := hz
      let d (z : I) := A 0 z / A 0 q
      have hd (z : I) : d z * A 0 q = A 0 z := div_mul_cancel₀ _ hq
      let D (j : Fin k) (z : I) := A j.succ z - d z * A j.succ q
      let Y (z : I) := X z - d z * X q
      have hsum (b : Fin k → ℝ) (z : I) :
          ∑ j, b j * D j z =
            (∑ j, b j * A j.succ z) - d z * ∑ j, b j * A j.succ q := by
        simp only [D, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
      have hno : ¬ ∃ b : Fin k → ℝ, ∀ z, Y z = ∑ j, b j * D j z := by
        rintro ⟨b, hb⟩
        let u := (X q - ∑ j, b j * A j.succ q) / A 0 q
        have hu : u * A 0 q = X q - ∑ j, b j * A j.succ q := div_mul_cancel₀ _ hq
        apply hn
        refine ⟨Fin.cons u b, fun z => ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have h := hb z
        rw [hsum] at h
        change X z - d z * X q = _ at h
        calc
          X z = d z * (X q - ∑ j, b j * A j.succ q) + ∑ j, b j * A j.succ z := by
            linear_combination h
          _ = _ := by rw [← hu, ← hd z]; ring
      obtain ⟨m, hm, z, w, hw, hx⟩ := ih D Y hno
      let z' : Fin (m + 1) → I := Fin.cons q z
      let w' : Fin (m + 1) → ℝ := Fin.cons (-(∑ i, w i * d (z i))) w
      have hrow (g : I → ℝ) :
          ∑ i, w' i * g (z' i) = ∑ i, w i * (g (z i) - d (z i) * g q) := by
        rw [Fin.sum_univ_succ]
        simp only [z', w', Fin.cons_zero, Fin.cons_succ, neg_mul, Finset.sum_mul,
          mul_sub, Finset.sum_sub_distrib, mul_assoc]
        ring
      refine ⟨m + 1, by omega, z', w', ?_, ?_⟩
      · intro j
        rw [hrow (A j)]
        refine Fin.cases ?_ (fun i => hw i) j
        simp [hd]
      · rw [hrow X]
        exact hx

/-- If the profile work cannot be matched, at most `k + 1` fixed loops detect
a positive force oscillation, uniformly over all pressures and modulation rates.
For a rescaled force `H y = r^3 • f (a + r • y) t`, the constant `h` can in
particular be taken to be `r^3 • f a t`. -/
theorem finite_loop_force_oscillation_floor
    {I : Type*} {k : ℕ} (γ v : I → ℝ → V₃)
    (hv : ∀ z, Continuous (v z)) (hγ : ∀ z s, HasDerivAt (γ z) (v z s) s)
    (hend : ∀ z, γ z 0 = γ z 1)
    (X : V₃ → V₃) (B : Fin k → V₃ → V₃)
    (hX : Continuous X) (hB : ∀ j, Continuous (B j))
    (hbad : ¬ ∃ b : Fin k → ℝ, ∀ z,
      (∫ s in (0 : ℝ)..1, inner ℝ (X (γ z s)) (v z s)) =
        ∑ j, b j * ∫ s in (0 : ℝ)..1, inner ℝ (B j (γ z s)) (v z s)) :
    ∃ m : ℕ, m ≤ k + 1 ∧ ∃ z : Fin m → I, ∃ δ : ℝ, 0 < δ ∧
      ∀ (b : Fin k → ℝ) (p : V₃ → ℝ) (H : V₃ → V₃) (h : V₃),
        Differentiable ℝ p → Continuous H →
        (∀ y d, inner ℝ (X y) d = (∑ j, b j * inner ℝ (B j y) d) +
          fderiv ℝ p y d + inner ℝ (H y) d) →
        ∃ i : Fin m, ∃ s ∈ Icc (0 : ℝ) 1, δ ≤ ‖H (γ (z i) s) - h‖ := by
  classical
  let W (Y : V₃ → V₃) (l : I) := ∫ s in (0 : ℝ)..1, inner ℝ (Y (γ l s)) (v l s)
  obtain ⟨m, hm, z, w, hkill, hunit⟩ :=
    sparse_work_witness k (fun j => W (B j)) (W X) hbad
  choose M hM using fun i : Fin m =>
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (hv (z i)).continuousOn
  let S := ∑ i, |w i| * max (M i) 0
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) (le_max_right _ _)
  let δ := (S + 1)⁻¹
  have hpos : 0 < S + 1 := by linarith
  have hδ : 0 < δ := inv_pos.mpr hpos
  have hid : δ * (S + 1) = 1 := inv_mul_cancel₀ hpos.ne'
  refine ⟨m, hm, z, δ, hδ, ?_⟩
  intro b p H h hp hH hbal
  by_contra hnone
  let E (i : Fin m) (s : ℝ) := inner ℝ (H (γ (z i) s) - h) (v (z i) s)
  let e (i : Fin m) := ∫ s in (0 : ℝ)..1, E i s
  have hsmall (i : Fin m) : |e i| ≤ δ * max (M i) 0 := by
    have hb (s : ℝ) (hs : s ∈ uIoc (0 : ℝ) 1) : ‖E i s‖ ≤ δ * max (M i) 0 := by
      rw [uIoc_of_le zero_le_one] at hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      have hlt : ‖H (γ (z i) s) - h‖ < δ := lt_of_not_ge fun Hle =>
        hnone ⟨i, s, hs', Hle⟩
      exact (norm_inner_le_norm _ _).trans (mul_le_mul hlt.le
        ((hM i s hs').trans (le_max_left _ _)) (norm_nonneg _) hδ.le)
    simpa [e, Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hread (i : Fin m) : W X (z i) = (∑ j, b j * W (B j) (z i)) + e i := by
    let l := z i
    have hcγ : Continuous (γ l) :=
      continuous_iff_continuousAt.mpr fun s => (hγ l s).continuousAt
    let U (s : ℝ) := inner ℝ (X (γ l s)) (v l s)
    let D (j : Fin k) (s : ℝ) := inner ℝ (B j (γ l s)) (v l s)
    let T (s : ℝ) := ∑ j, b j * D j s
    have hU : Continuous U := (hX.comp hcγ).inner (hv l)
    have hD (j : Fin k) : Continuous (D j) := ((hB j).comp hcγ).inner (hv l)
    have hT : Continuous T := by dsimp only [T]; fun_prop
    have hE : Continuous (E i) := ((hH.comp hcγ).sub continuous_const).inner (hv l)
    have hd (s : ℝ) : HasDerivAt (fun u => p (γ l u) + inner ℝ h (γ l u))
        (U s - T s - E i s) s := by
      have heq : U s - T s - E i s =
          fderiv ℝ p (γ l s) (v l s) + inner ℝ h (v l s) := by
        change inner ℝ (X (γ l s)) (v l s) - (∑ j, b j * inner ℝ (B j (γ l s)) (v l s)) -
          inner ℝ (H (γ l s) - h) (v l s) = _
        rw [inner_sub_left]
        linarith only [hbal (γ l s) (v l s)]
      rw [heq]
      exact (((hp (γ l s)).hasFDerivAt).comp_hasDerivAt s (hγ l s)).add
        ((innerSL ℝ h).hasFDerivAt.comp_hasDerivAt s (hγ l s))
    have hiUT : IntervalIntegrable (fun s => U s - T s) volume 0 1 :=
      (hU.sub hT).intervalIntegrable _ _
    have hiG : IntervalIntegrable (fun s => U s - T s - E i s) volume 0 1 :=
      ((hU.sub hT).sub hE).intervalIntegrable _ _
    have hzero : (∫ s in (0 : ℝ)..1, U s - T s - E i s) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hiG, hend l, sub_self]
    have hs (J : Finset (Fin k)) :
        (∫ s in (0 : ℝ)..1, ∑ j ∈ J, b j * D j s) =
          ∑ j ∈ J, b j * ∫ s in (0 : ℝ)..1, D j s := by
      induction J using Finset.induction_on with
      | empty => simp
      | @insert j J hj ih =>
        simp only [Finset.sum_insert hj]
        have hj' : IntervalIntegrable (fun s => b j * D j s) volume 0 1 :=
          (continuous_const.mul (hD j)).intervalIntegrable _ _
        have hcJ : Continuous (fun s => ∑ a ∈ J, b a * D a s) := by fun_prop
        rw [intervalIntegral.integral_add hj' (hcJ.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, ih]
    have hTint : (∫ s in (0 : ℝ)..1, T s) = ∑ j, b j * W (B j) l := hs Finset.univ
    rw [intervalIntegral.integral_sub hiUT (hE.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hU.intervalIntegrable _ _) (hT.intervalIntegrable _ _),
      hTint] at hzero
    change (∫ s in (0 : ℝ)..1, U s) = (∑ j, b j * W (B j) l) +
      ∫ s in (0 : ℝ)..1, E i s
    linarith only [hzero]
  have hcancel : (∑ i, w i * (∑ j, b j * W (B j) (z i))) = 0 := calc
    _ = ∑ j, b j * ∑ i, w i * W (B j) (z i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm]
    _ = 0 := by simp [hkill]
  have hone : (∑ i, w i * e i) = 1 := by
    simp_rw [hread, mul_add] at hunit
    rwa [Finset.sum_add_distrib, hcancel, zero_add] at hunit
  have hle : 1 ≤ δ * S := calc
    1 = ∑ i, w i * e i := hone.symm
    _ ≤ ∑ i, |w i| * (δ * max (M i) 0) := Finset.sum_le_sum fun i _ =>
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hsmall i) (abs_nonneg _))
    _ = δ * S := by simp only [S, Finset.mul_sum, mul_left_comm]
  linarith only [hle, hid, hδ]



end Problem
