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

section

open ContDiff Set

local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "X₃" => (V₃ × ℝ)

set_option maxHeartbeats 1500000 in
theorem stopped_force_jet_bound {f : V₃ → ℝ → V₃}
    (hf : AdmissibleForce f) {T : ℝ} (hT : 0 ≤ T)
    (hstop : ∀ x t, T ≤ t → f x t = 0) :
    ∀ k m : ℕ, ∀ K : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 ≤ t → t ≤ T →
      ‖iteratedFDerivWithin ℝ m (↿f) (univ ×ˢ Ici 0) (x, t)‖ ≤
        (C / (1 + ‖x‖) ^ K) * (T - t) ^ k := by
  let S : Set X₃ := univ ×ˢ Ici 0
  let R : Set X₃ := univ ×ˢ Ici T
  let J := fun m : ℕ => iteratedFDerivWithin ℝ m (↿f) S
  have hu (a : ℝ) : UniqueDiffOn ℝ ((univ : Set V₃) ×ˢ Ici a) := by
    first
    | exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici a)
    | exact uniqueDiffOn_univ.prod uniqueDiffOn_Ici
  have hRS : R ⊆ S := fun z hz => ⟨mem_univ _, hT.trans hz.2⟩
  have hd (m : ℕ) : DifferentiableOn ℝ (J m) S := by
    have hs : ContDiffOn ℝ ∞ (↿f) S := hf.smooth
    dsimp only [J]
    first
    | apply hs.differentiableOn_iteratedFDerivWithin <;>
        first | exact hu 0 | simp
    | have h1 : ContDiffOn ℝ 1 (iteratedFDerivWithin ℝ m (↿f) S) S := by
        apply hs.contDiffOn_iteratedFDerivWithin <;>
          first | exact hu 0 | simp
      exact h1.differentiableOn (by norm_num)
    | exact ((contDiffOn_iff_continuousOn_differentiableOn (hu 0)).mp hs).2 m (by simp)
  have hn (m : ℕ) (z : X₃) :
      ‖fderivWithin ℝ (J m) S z‖ = ‖J (m + 1) z‖ := by
    let e := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) => X₃) V₃).symm
    change ‖fderivWithin ℝ (J m) S z‖ = ‖e (fderivWithin ℝ (J m) S z)‖
    exact (e.norm_map _).symm
  have hz : ∀ m : ℕ, ∀ z ∈ R, J m z = 0 := by
    intro m
    induction m with
    | zero =>
        intro z hzR
        apply norm_eq_zero.mp
        have hv : ‖(↿f) z‖ = 0 := by
          change ‖f z.1 z.2‖ = 0
          rw [hstop _ _ hzR.2, norm_zero]
        simpa [J] using hv
    | succ m ih =>
        intro z hzR
        have hc : HasFDerivWithinAt
            (fun _ : X₃ => (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m => X₃) V₃))
            (fderivWithin ℝ (J m) S z) R z :=
          (((hd m z (hRS hzR)).hasFDerivWithinAt).mono hRS).congr
            (fun y hy => (ih y hy).symm) (ih z hzR).symm
        have hzero : fderivWithin ℝ (J m) S z = 0 := by
          simpa using (hc.fderivWithin (hu T z hzR)).symm
        let e := (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (m + 1) => X₃) V₃).symm
        change e (fderivWithin ℝ (J m) S z) = 0
        refine (congrArg (fun L => e L) hzero).trans ?_
        first
        | rfl
        | exact e.toLinearEquiv.map_zero
        | exact map_zero e.toLinearEquiv.toLinearMap
        | apply ContinuousMultilinearMap.ext
          intro args
          rfl
        | ext args : 1 <;> simp [e]
  change ∀ k m : ℕ, ∀ K : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 ≤ t → t ≤ T →
    ‖J m (x, t)‖ ≤ (C / (1 + ‖x‖) ^ K) * (T - t) ^ k
  intro k
  induction k with
  | zero =>
      intro m K
      obtain ⟨C, hC⟩ := hf.decay m (max K 0)
      refine ⟨max C 0, le_max_right _ _, ?_⟩
      intro x t ht _
      rw [pow_zero, mul_one]
      have hden : (1 + ‖x‖) ^ K ≤ (1 + ‖x‖ + t) ^ max K 0 :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x] : 1 ≤ 1 + ‖x‖)
          (le_max_left K 0)).trans
          (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right ht) (le_max_right K 0))
      calc
        ‖J m (x, t)‖ ≤ C / (1 + ‖x‖ + t) ^ max K 0 := hC x t ht
        _ ≤ max C 0 / (1 + ‖x‖ + t) ^ max K 0 :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max C 0 / (1 + ‖x‖) ^ K :=
          div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hden
  | succ k ih =>
      intro m K
      obtain ⟨C, hC, hb⟩ := ih (m + 1) K
      refine ⟨C, hC, ?_⟩
      intro x t ht htT
      let W : Set X₃ := ({x} : Set V₃) ×ˢ Icc t T
      let D := (C / (1 + ‖x‖) ^ K) * (T - t) ^ k
      have hWS : W ⊆ S := fun y hy => ⟨mem_univ _, ht.trans hy.2.1⟩
      have hconv : Convex ℝ W := (convex_singleton x).prod (convex_Icc t T)
      have hder : ∀ y ∈ W, HasFDerivWithinAt (J m) (fderivWithin ℝ (J m) S y) W y :=
        fun y hy => ((hd m y (hWS hy)).hasFDerivWithinAt).mono hWS
      have hbound : ∀ y ∈ W, ‖fderivWithin ℝ (J m) S y‖ ≤ D := by
        rintro ⟨y, s⟩ ⟨hy, hts, hsT⟩
        change y = x at hy
        subst y
        rw [hn]
        refine (hb x s (ht.trans hts) hsT).trans ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sub_nonneg.mpr hsT) (sub_le_sub_left hts T) k)
          (div_nonneg hC (Real.rpow_nonneg (by positivity) _))
      have htW : (x, t) ∈ W := ⟨rfl, le_rfl, htT⟩
      have hTW : (x, T) ∈ W := ⟨rfl, htT, le_rfl⟩
      have hmv : ‖J m (x, t) - J m (x, T)‖ ≤ D * ‖((x, t) : X₃) - (x, T)‖ := by
        first
        | exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbound hTW htW
        | exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbound htW hTW
      have htime : ‖((x, t) : X₃) - (x, T)‖ = T - t := by
        change max ‖x - x‖ ‖t - T‖ = T - t
        rw [sub_self, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr htT)] <;> ring
      have hJT : J m (x, T) = 0 := hz m (x, T) (by simp [R])
      have hsub : J m (x, t) - J m (x, T) = J m (x, t) :=
        (congrArg (fun a => J m (x, t) - a) hJT).trans (sub_zero _)
      rw [hsub, htime] at hmv
      simpa only [D, pow_succ, mul_assoc] using hmv

end



end Problem
