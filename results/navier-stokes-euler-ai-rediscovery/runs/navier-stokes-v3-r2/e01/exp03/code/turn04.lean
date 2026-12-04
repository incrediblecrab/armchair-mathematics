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


private abbrev X := EuclideanSpace ℝ (Fin 3)

private noncomputable def wt {Y : Type*} [NormedAddCommGroup Y] (y : Y) : ℝ :=
  ((1 + ‖y‖)^2)⁻¹

private noncomputable def ltwo (g : X → X) : ℝ := Real.sqrt (∫ x, ‖g x‖^2)

private theorem force_separated {f : X → ℝ → X} (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 ≤ t →
      ‖f x t‖ ≤ C / (1 + ‖x‖)^2 / (1 + t)^2 := by
  obtain ⟨C, h⟩ := hf.decay 0 4
  have hpow (z : ℝ) : z ^ (4 : ℝ) = z ^ (4 : ℕ) := Real.rpow_natCast z 4
  have h₄ (x : X) (t : ℝ) (ht : 0 ≤ t) :
      ‖f x t‖ ≤ C / (1 + ‖x‖ + t)^4 := by
    have hh := h x t ht
    rw [norm_iteratedFDerivWithin_zero, hpow] at hh
    exact hh
  have hC : 0 ≤ C :=
    (norm_nonneg (f 0 0)).trans (by simpa using h₄ 0 0 le_rfl)
  refine ⟨C, hC, fun x t ht => (h₄ x t ht).trans ?_⟩
  rw [div_div]
  apply div_le_div_of_nonneg_left hC (by positivity)
  calc
    (1 + ‖x‖)^2 * (1 + t)^2 = ((1 + ‖x‖) * (1 + t))^2 := by ring
    _ ≤ ((1 + ‖x‖ + t)^2)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [norm_nonneg x, mul_nonneg (norm_nonneg x) ht,
        sq_nonneg ‖x‖, sq_nonneg t]
    _ = _ := by ring

private theorem space_weight : Integrable (fun x : X => wt x ^ 2) := by
  have hd : (Module.finrank ℝ X : ℝ) < 4 := by norm_num [X]
  refine (integrable_one_add_norm (μ := (volume : Measure X)) hd).congr
    (Filter.Eventually.of_forall fun x => ?_)
  change (1 + ‖x‖) ^ (-(4 : ℝ)) = ((1 + ‖x‖)^2)⁻¹ ^ 2
  rw [Real.rpow_neg (by positivity), show (1 + ‖x‖) ^ (4 : ℝ) = _ from
    Real.rpow_natCast (1 + ‖x‖) 4, inv_pow, ← pow_mul]

private theorem time_weight : Integrable (fun t : ℝ => wt t) := by
  have hd : (Module.finrank ℝ ℝ : ℝ) < 2 := by norm_num
  refine (integrable_one_add_norm (μ := (volume : Measure ℝ)) hd).congr
    (Filter.Eventually.of_forall fun t => ?_)
  change (1 + ‖t‖) ^ (-(2 : ℝ)) = ((1 + ‖t‖)^2)⁻¹
  rw [Real.rpow_neg (by positivity), show (1 + ‖t‖) ^ (2 : ℝ) = _ from
    Real.rpow_natCast (1 + ‖t‖) 2]

private theorem slice_sq {g : X → X} (hg : Continuous g) {D : ℝ}
    (h : ∀ x, ‖g x‖ ≤ D * wt x) :
    Integrable (fun x => ‖g x‖^2) ∧
    (∫ x, ‖g x‖^2) ≤ D^2 * ∫ x : X, wt x ^ 2 := by
  have hm := space_weight.const_mul (D^2)
  have hl (x : X) : ‖g x‖^2 ≤ D^2 * wt x^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h x) _
  have hi : Integrable (fun x => ‖g x‖^2) :=
    hm.mono' (hg.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg ‖g x‖)]
        exact hl x)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x : X, D^2 * wt x^2 := integral_mono hi hm hl
    _ = _ := integral_const_mul _ _

private theorem initial_L2 {u : X → X} (hu : AdmissibleInit u) : MemLp u 2 := by
  obtain ⟨D, h⟩ := hu.decay 0 2
  apply (memLp_two_iff_integrable_sq_norm hu.smooth.continuous.aestronglyMeasurable).2
  refine (slice_sq hu.smooth.continuous (D := D) ?_).1
  intro x
  have hh := h x
  rw [norm_iteratedFDeriv_zero, show (1 + ‖x‖) ^ (2 : ℝ) = _ from
    Real.rpow_natCast (1 + ‖x‖) 2, div_eq_mul_inv] at hh
  exact hh

private theorem force_L1_L2 {f : X → ℝ → X} (hf : AdmissibleForce f) :
    (∀ t : ℝ, 0 ≤ t → MemLp (fun x => f x t) 2) ∧
    IntegrableOn (fun t => ltwo (fun x => f x t)) (Ici 0) := by
  obtain ⟨C, hC, h⟩ := force_separated hf
  have hc : Continuous (fun z : X × ℝ => f z.1 |z.2|) :=
    hf.smooth.continuousOn.comp_continuous
      (show Continuous (fun z : X × ℝ => (z.1, |z.2|)) by fun_prop)
      (fun z => ⟨Set.mem_univ _, show 0 ≤ |z.2| from abs_nonneg z.2⟩)
  have hct (t : ℝ) : Continuous (fun x : X => f x |t|) :=
    hc.comp (show Continuous (fun x : X => (x,t)) by fun_prop)
  let S := ∫ x : X, wt x^2
  have hs (t : ℝ) : Integrable (fun x : X => ‖f x |t|‖^2) ∧
      (∫ x : X, ‖f x |t|‖^2) ≤ (C * wt t)^2 * S := by
    apply slice_sq (hct t)
    intro x
    simpa [wt, Real.norm_eq_abs, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      using h x |t| (abs_nonneg t)
  have hall (t : ℝ) : MemLp (fun x => f x |t|) 2 :=
    (memLp_two_iff_integrable_sq_norm (hct t).aestronglyMeasurable).2 (hs t).1
  refine ⟨fun t ht => by simpa [abs_of_nonneg ht] using hall t, ?_⟩
  have hm : StronglyMeasurable (fun t : ℝ => ∫ x : X, ‖f x |t|‖^2) :=
    (hc.norm.pow 2).stronglyMeasurable.integral_prod_left'
  have hb (t : ℝ) : ltwo (fun x => f x |t|) ≤ (C * Real.sqrt S) * wt t := by
    have hw : 0 ≤ wt t := by unfold wt; positivity
    calc
      _ ≤ Real.sqrt ((C * wt t)^2 * S) := Real.sqrt_le_sqrt (hs t).2
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hC hw)]; ring
  have hi : Integrable (fun t : ℝ => ltwo (fun x => f x |t|)) := by
    apply (time_weight.const_mul (C * Real.sqrt S)).mono'
      (Real.continuous_sqrt.comp_stronglyMeasurable hm).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (show 0 ≤ ltwo (fun x => f x |t|) from Real.sqrt_nonneg _)]
      exact hb t
  exact hi.integrableOn.congr_fun (fun t ht => by rw [abs_of_nonneg ht]) measurableSet_Ici

private theorem coarse_energy {a b : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hbI : IntegrableOn b (Ici 0))
    (hab : ∀ T ≥ 0, IntegrableOn (fun s => a s * b s) (Icc 0 T))
    (he : ∀ t ≥ 0, a t ^ 2 ≤ A^2 + 2 * ∫ s in Icc 0 t, a s * b s)
    (T : ℝ) (hT : 0 ≤ T) : a T ≤ A + 2 * ∫ s in Ici 0, b s := by
  let M := Real.sqrt (A^2 + 2 * ∫ s in Icc 0 T, a s * b s)
  have hM : M^2 = A^2 + 2 * ∫ s in Icc 0 T, a s * b s :=
    Real.sq_sqrt ((sq_nonneg (a T)).trans (he T hT))
  have hMb (s : ℝ) (hs : s ∈ Icc 0 T) : a s ≤ M := by
    have hsub : (∫ r in Icc 0 s, a r * b r) ≤ ∫ r in Icc 0 T, a r * b r :=
      setIntegral_mono_set (hab T hT) (Filter.Eventually.of_forall fun r => mul_nonneg (ha r) (hb r))
        (Filter.Eventually.of_forall (fun r (hr : r ∈ Icc 0 s) => ⟨hr.1, hr.2.trans hs.2⟩))
    calc
      a s = Real.sqrt ((a s)^2) := (Real.sqrt_sq (ha s)).symm
      _ ≤ M := Real.sqrt_le_sqrt ((he s hs.1).trans (by linarith))
  have inc : Icc (0:ℝ) T ⊆ Ici 0 := fun _ h => h.1
  have hbi := hbI.mono_set inc
  have habB : (∫ s in Icc 0 T, a s * b s) ≤ M * ∫ s in Ici 0, b s := by
    calc
      _ ≤ ∫ s in Icc 0 T, M * b s := by
        apply integral_mono_ae (hab T hT) (hbi.const_mul M)
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with s hs
        exact mul_le_mul_of_nonneg_right (hMb s hs) (hb s)
      _ = M * ∫ s in Icc 0 T, b s := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hbI (Filter.Eventually.of_forall hb)
          (Filter.Eventually.of_forall (fun _ hx => inc hx))) (Real.sqrt_nonneg _)
  apply (hMb T ⟨hT, le_rfl⟩).trans
  have hB : 0 ≤ ∫ s in Ici 0, b s := integral_nonneg hb
  by_contra! hn
  have hpos := mul_pos (sub_pos.mpr hn) (show 0 < M + A by linarith)
  nlinarith [mul_nonneg hA hB]

section
variable (g : ℝ → ℝ) (l r : ℝ)

#find IntervalIntegrable g volume l r → AbsolutelyContinuousOnInterval (fun x => ∫ s in l..x, g s) l r
#find ∀ᵐ x ∂volume.restrict (uIcc l r), HasDerivAt (fun y => ∫ s in l..y, g s) (g x) x
#find ∀ᵐ x ∂volume.restrict (Ioo l r), HasDerivAt (fun y => ∫ s in l..y, g s) (g x) x
#find ∀ᵐ x ∂volume, HasDerivAt (fun y => ∫ s in l..y, g s) (g x) x
#find AbsolutelyContinuousOnInterval g l r → AbsolutelyContinuousOnInterval (fun x => g x * g x) l r
#check AbsolutelyContinuousOnInterval.add
#check AbsolutelyContinuousOnInterval.const_mul
#check AbsolutelyContinuousOnInterval.intervalIntegrable_deriv
#check IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
#check Real.hasDerivAt_sqrt
#check lipschitzOnWith_iff_dist_le_mul
#check intervalIntegral.integral_mono_ae_restrict
#check intervalIntegral.integral_of_le
#check MeasureTheory.setIntegral_congr_set
end



end Problem
