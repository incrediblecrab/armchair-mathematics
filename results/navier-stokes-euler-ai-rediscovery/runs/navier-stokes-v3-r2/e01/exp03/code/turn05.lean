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

private theorem force_reflect_cont {f : X → ℝ → X} (hf : AdmissibleForce f) :
    Continuous (fun z : X × ℝ => f z.1 |z.2|) :=
  hf.smooth.continuousOn.comp_continuous
    (show Continuous (fun z : X × ℝ => (z.1, |z.2|)) by fun_prop)
    (fun z => ⟨Set.mem_univ _, show 0 ≤ |z.2| from abs_nonneg z.2⟩)

private theorem force_L1_L2 {f : X → ℝ → X} (hf : AdmissibleForce f) :
    (∀ t : ℝ, 0 ≤ t → MemLp (fun x => f x t) 2) ∧
    IntegrableOn (fun t => ltwo (fun x => f x t)) (Ici 0) := by
  obtain ⟨C, hC, h⟩ := force_separated hf
  have hc := force_reflect_cont hf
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
      change ‖ltwo (fun x => f x |t|)‖ ≤ C * Real.sqrt S * wt t
      rw [Real.norm_of_nonneg (show 0 ≤ ltwo (fun x => f x |t|) from Real.sqrt_nonneg _)]
      exact hb t
  apply hi.integrableOn.congr_fun _ measurableSet_Ici
  intro t ht
  change ltwo (fun x => f x |t|) = ltwo (fun x => f x t)
  rw [abs_of_nonneg (show 0 ≤ t from ht)]

private theorem coarse_energy {a b : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hbI : IntegrableOn b (Ici 0))
    (hab : ∀ T ≥ 0, IntegrableOn (fun s => a s * b s) (Icc 0 T))
    (he : ∀ t ≥ 0, a t ^ 2 ≤ A^2 + 2 * ∫ s in Icc 0 t, a s * b s)
    (T : ℝ) (hT : 0 ≤ T) : a T ≤ A + 2 * ∫ s in Ici 0, b s := by
  let M := Real.sqrt (A^2 + 2 * ∫ s in Icc 0 T, a s * b s)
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
  have hM : M^2 = A^2 + 2 * ∫ s in Icc 0 T, a s * b s :=
    Real.sq_sqrt ((sq_nonneg (a T)).trans (he T hT))
  have hB : 0 ≤ ∫ s in Ici 0, b s := integral_nonneg hb
  by_contra! hn
  have hpos := mul_pos (sub_pos.mpr hn) (show 0 < M + A by linarith)
  nlinarith [mul_nonneg hA hB]

private theorem strict_energy_of_ltwo_le {g : X → X} {B : ℝ} (h : ltwo g ≤ B) :
    (∫ x, ‖g x‖^2) < B^2 + 1 := by
  have hs : (ltwo g)^2 = ∫ x, ‖g x‖^2 :=
    Real.sq_sqrt (integral_nonneg fun x => sq_nonneg ‖g x‖)
  have h₂ := pow_le_pow_left₀ (show 0 ≤ ltwo g from Real.sqrt_nonneg _) h 2
  linarith

private theorem energy_fields {u : X → X} {f v : X → ℝ → X}
    (hf : AdmissibleForce f) (hv : ∀ t ≥ 0, MemLp (v · t) 2)
    (hab : ∀ T ≥ 0, IntegrableOn (fun s => ltwo (v · s) * ltwo (f · s)) (Icc 0 T))
    (he : ∀ t ≥ 0, ltwo (v · t)^2 ≤ (ltwo u)^2 +
      2 * ∫ s in Icc 0 t, ltwo (v · s) * ltwo (f · s)) :
    (∀ t ≥ 0, MemLp (‖v · t‖) 2) ∧
    (∃ E : ℝ, ∀ t ≥ 0, (∫ x : X, ‖v x t‖^2) < E) := by
  refine ⟨fun t ht => (hv t ht).norm, (ltwo u + 2 * ∫ s in Ici 0, ltwo (f · s))^2 + 1, ?_⟩
  intro t ht
  apply strict_energy_of_ltwo_le
  exact coarse_energy (a := fun s => ltwo (v · s)) (b := fun s => ltwo (f · s))
    (Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (force_L1_L2 hf).2 hab he t ht

private theorem force_ltwo_cont {f : X → ℝ → X} (hf : AdmissibleForce f) :
    Continuous (fun t : ℝ => ltwo (fun x => f x |t|)) := by
  obtain ⟨C, hC, h⟩ := force_separated hf
  have hc := force_reflect_cont hf
  let F := fun (t : ℝ) (x : X) => ‖f x |t|‖^2
  let W := fun x : X => C^2 * wt x^2
  have hW : Integrable W := space_weight.const_mul _
  have hm (t : ℝ) : AEStronglyMeasurable (F t) volume :=
    ((hc.comp (show Continuous (fun x : X => (x,t)) by fun_prop)).norm.pow 2).aestronglyMeasurable
  have hbound (t : ℝ) : ∀ᵐ x ∂(volume : Measure X), ‖F t x‖ ≤ W x := by
    apply Filter.Eventually.of_forall
    intro x
    have hden : 1 ≤ (1 + |t|)^2 := by nlinarith [abs_nonneg t, sq_nonneg |t|]
    have hx : ‖f x |t|‖ ≤ C * wt x := by
      calc
        _ ≤ _ := h x |t| (abs_nonneg _)
        _ ≤ C / (1 + ‖x‖)^2 := div_le_self (by positivity) hden
        _ = _ := div_eq_mul_inv _ _
    change ‖‖f x |t|‖^2‖ ≤ C^2 * wt x^2
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx _
  have hcx (x : X) : Continuous (fun t => F t x) :=
    (hc.comp (show Continuous (fun t : ℝ => (x,t)) by fun_prop)).norm.pow 2
  apply Real.continuous_sqrt.comp
  change Continuous (fun t => ∫ x, F t x)
  apply continuous_iff_continuousAt.2
  intro t
  exact tendsto_integral_filter_of_dominated_convergence W
    (Filter.Eventually.of_forall hm) (Filter.Eventually.of_forall hbound) hW
    (Filter.Eventually.of_forall fun x => (hcx x).continuousAt)

private theorem integral_zero_Icc (g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in 0..t, g s) = ∫ s in Icc 0 t, g s := by
  rw [intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]

private theorem primitive_budget {b : ℝ → ℝ} (hc : Continuous b) (D : ℝ) :
    let Q := fun t : ℝ => D + ∫ s in 0..t, b s
    Continuous Q ∧ ∀ t ≥ 0, 2 * (∫ s in Icc 0 t, Q s * b s) = Q t ^ 2 - D^2 := by
  let Q := fun t : ℝ => D + ∫ s in 0..t, b s
  have hd (t : ℝ) : HasDerivAt (fun u => ∫ s in 0..u, b s) (b t) t := by
    apply intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    · first
      | exact hc.stronglyMeasurable.stronglyMeasurableAtFilter
      | exact hc.stronglyMeasurable.stronglyMeasurableAtFilter _ _
      | exact?
    · exact hc.continuousAt
  have hq (t : ℝ) : HasDerivAt Q (b t) t := (hd t).const_add D
  have hqc : Continuous Q := continuous_iff_continuousAt.2 fun t => (hq t).continuousAt
  have hsq (x : ℝ) : HasDerivAt (fun s => Q s ^ 2) (2 * (Q x * b x)) x := by
    convert (hq x).pow 2 using 1 <;> simp <;> ring
  refine ⟨hqc, ?_⟩
  intro t ht
  change 2 * (∫ s in Icc 0 t, Q s * b s) = Q t^2 - D^2
  calc
    _ = ∫ s in 0..t, 2 * (Q s * b s) := by
      rw [integral_zero_Icc _ ht, integral_const_mul]
    _ = Q t^2 - Q 0^2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hqc.pow 2).continuousOn
        (fun x _ => hsq x) ((continuous_const.mul (hqc.mul hc)).intervalIntegrable _ _)
    _ = _ := by simp [Q]

private theorem sharp_scalar_energy {a b : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hc : Continuous b)
    (hbI : IntegrableOn b (Ici 0))
    (hab : ∀ T ≥ 0, IntegrableOn (fun s => a s * b s) (Icc 0 T))
    (he : ∀ t ≥ 0, a t ^ 2 ≤ A^2 + 2 * ∫ s in Icc 0 t, a s * b s)
    (T : ℝ) (hT : 0 ≤ T) : a T ≤ A + ∫ s in Ici 0, b s := by
  let I := ∫ s in Ici 0, b s
  have coarse (t : ℝ) (ht : 0 ≤ t) : a t ≤ A + 2*I :=
    coarse_energy hA ha hb hbI hab he t ht
  by_contra! hn
  let D := A + (a T - (A + I))/2
  have hAD : A < D := by dsimp [D,I]; linarith
  have hD : 0 < D := hA.trans_lt hAD
  let Q := fun t : ℝ => D + ∫ s in 0..t, b s
  obtain ⟨hqc, hprim⟩ := primitive_budget hc D
  change Continuous Q at hqc
  change ∀ t ≥ 0, 2 * (∫ s in Icc 0 t, Q s * b s) = Q t^2 - D^2 at hprim
  have hlo (t : ℝ) (ht : 0 ≤ t) : D ≤ Q t := by
    dsimp [Q]
    rw [integral_zero_Icc _ ht]
    exact le_add_of_nonneg_right (integral_nonneg hb)
  let U := (fun t : ℝ => a t / Q t) '' Ici 0
  have hne : U.Nonempty := ⟨_, 0, le_rfl, rfl⟩
  have hbd : BddAbove U := by
    refine ⟨(A + 2*I)/D, ?_⟩
    rintro z ⟨t,ht,rfl⟩
    exact (div_le_div_of_nonneg_left (ha t) hD (hlo t ht)).trans
      (div_le_div_of_nonneg_right (coarse t ht) hD.le)
  let M := sSup U
  have hrat (t : ℝ) (ht : 0 ≤ t) : a t ≤ M * Q t :=
    (div_le_iff₀ (hD.trans_le (hlo t ht))).mp
      (le_csSup hbd (show a t / Q t ∈ U from ⟨t,ht,rfl⟩))
  have hM : M ≤ 1 := by
    by_contra! hbad
    have hm : 0 ≤ M := by linarith
    have hbase : A^2 ≤ M * D^2 := by
      calc
        _ ≤ D^2 := pow_le_pow_left₀ hA hAD.le 2
        _ ≤ _ := le_mul_of_one_le_left (sq_nonneg D) hbad.le
    have hroot : M ≤ Real.sqrt M := by
      apply csSup_le hne
      rintro z ⟨t,ht,rfl⟩
      have hpos := hD.trans_le (hlo t ht)
      apply (div_le_iff₀ hpos).2
      have hiq : IntegrableOn (fun s => Q s * b s) (Icc 0 t) := by
        first
        | exact (hqc.mul hc).continuousOn.integrableOn_compact isCompact_Icc
        | exact isCompact_Icc.integrableOn_of_continuousOn (hqc.mul hc).continuousOn
        | exact ContinuousOn.integrableOn_compact isCompact_Icc (hqc.mul hc).continuousOn
      have hwork : (∫ s in Icc 0 t, a s * b s) ≤ M * ∫ s in Icc 0 t, Q s * b s := by
        rw [← integral_const_mul]
        apply integral_mono_ae (hab t ht) (hiq.const_mul M)
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with s hs
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hrat s hs.1) (hb s)
      have hs : (a t)^2 ≤ (Real.sqrt M * Q t)^2 := by
        rw [mul_pow, Real.sq_sqrt hm]
        calc
          _ ≤ A^2 + 2 * ∫ s in Icc 0 t, a s*b s := he t ht
          _ ≤ M * D^2 + M * (2 * ∫ s in Icc 0 t, Q s*b s) := by
            nlinarith only [hbase, hwork]
          _ = _ := by rw [hprim t ht]; ring
      exact (sq_le_sq₀ (ha t) (mul_nonneg (Real.sqrt_nonneg _) hpos.le)).mp hs
    have hh := pow_le_pow_left₀ hm hroot 2
    rw [Real.sq_sqrt hm] at hh
    nlinarith [mul_pos (sub_pos.mpr hbad) (show 0 < M by linarith)]
  have hle : a T ≤ Q T := (hrat T hT).trans
    (mul_le_of_le_one_left (hD.trans_le (hlo T hT)).le hM)
  have hinc : Icc (0:ℝ) T ⊆ Ici 0 := fun _ hs => hs.1
  have hsub : (∫ s in Icc 0 T, b s) ≤ I :=
    setIntegral_mono_set hbI (Filter.Eventually.of_forall hb)
      (Filter.Eventually.of_forall (fun _ hx => hinc hx))
  change a T ≤ D + ∫ s in 0..T, b s at hle
  rw [integral_zero_Icc _ hT] at hle
  change A + I < a T at hn
  dsimp only [D] at hle
  linarith

private theorem strict_energy_budget {u : X → X} {f v : X → ℝ → X}
    (hf : AdmissibleForce f) (_hu : AdmissibleInit u) (_hv : ∀ t ≥ 0, MemLp (v · t) 2)
    (hab : ∀ T ≥ 0, IntegrableOn (fun s => ltwo (v · s) * ltwo (f · s)) (Icc 0 T))
    (he : ∀ t ≥ 0, ltwo (v · t)^2 ≤ (ltwo u)^2 +
      2 * ∫ s in Icc 0 t, ltwo (v · s) * ltwo (f · s)) :
    ∀ t ≥ 0, (∫ x : X, ‖v x t‖^2) < (ltwo u + ∫ s in Ici 0, ltwo (f · s))^2 + 1 := by
  let a := fun t : ℝ => ltwo (v · t)
  let b := fun t : ℝ => ltwo (f · t)
  let c := fun t : ℝ => b |t|
  have heq (t : ℝ) (ht : 0 ≤ t) : c t = b t := congrArg b (abs_of_nonneg ht)
  have hi : IntegrableOn c (Ici 0) :=
    (force_L1_L2 hf).2.congr_fun (fun s hs => (heq s hs).symm) measurableSet_Ici
  have hw (T : ℝ) : EqOn (fun s => a s * b s) (fun s => a s * c s) (Icc 0 T) :=
    fun s hs => congrArg (a s * ·) (heq s hs.1).symm
  have hac (T : ℝ) (ht : 0 ≤ T) : IntegrableOn (fun s => a s * c s) (Icc 0 T) :=
    (hab T ht).congr_fun (hw T) measurableSet_Icc
  have hec (T : ℝ) (ht : 0 ≤ T) : a T^2 ≤ (ltwo u)^2 + 2 * ∫ s in Icc 0 T, a s * c s := by
    rw [← setIntegral_congr_fun measurableSet_Icc (hw T)]
    exact he T ht
  have hI : (∫ s in Ici 0, c s) = ∫ s in Ici 0, b s :=
    setIntegral_congr_fun measurableSet_Ici (fun s hs => heq s hs)
  intro t ht
  apply strict_energy_of_ltwo_le
  change a t ≤ ltwo u + ∫ s in Ici 0, b s
  rw [← hI]
  exact sharp_scalar_energy (show 0 ≤ ltwo u from Real.sqrt_nonneg _)
    (fun s => show 0 ≤ a s from Real.sqrt_nonneg _)
    (fun s => show 0 ≤ c s from Real.sqrt_nonneg _) (force_ltwo_cont hf) hi hac hec t ht



end Problem
