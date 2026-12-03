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

-- library carried over from euler-v3-r1

-- from e01/library/l00
theorem AdmissibleInit.deriv_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) (m : ℕ) :
    MemLp (iteratedFDeriv ℝ m u₀) 2 := by
  have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hf := ContDiff.continuous_iteratedFDeriv hm h.cinf
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
  obtain ⟨C, hC⟩ := h.rapid_decay m 2
  have hw : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (1 + ‖x‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by norm_num [finrank_euclideanSpace])
  apply (hw.const_mul (C ^ 2)).mono' (hf.norm.pow 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have h₂ : (1 + ‖x‖) ^ (2 : ℝ) = (1 + ‖x‖) ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1 + ‖x‖) 2
  have h₄ : (1 + ‖x‖) ^ (4 : ℝ) = (1 + ‖x‖) ^ (4 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1 + ‖x‖) 4
  have hb := hC x
  rw [h₂] at hb
  change ‖‖iteratedFDeriv ℝ m u₀ x‖ ^ 2‖ ≤ C ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.rpow_neg (by positivity), h₄]
  calc
    ‖iteratedFDeriv ℝ m u₀ x‖ ^ 2 ≤ (C / (1 + ‖x‖) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = _ := by rw [div_pow, ← pow_mul, div_eq_mul_inv]

-- from e01/library/l01
theorem AdmissibleInit.deriv_norm_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) (m : ℕ) :
    MemLp (fun x => ‖iteratedFDeriv ℝ m u₀ x‖) 2 :=
  (h.deriv_memLp_two m).norm

-- from e01/library/l02
theorem AdmissibleInit.velocity_norm_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) : MemLp (fun x => ‖u₀ x‖) 2 := by
  simpa only [norm_iteratedFDeriv_zero] using h.deriv_norm_memLp_two 0

-- from e01/library/l03
theorem AdmissibleInit.energy_integrable
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) : Integrable (fun x => ‖u₀ x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq h.cinf.continuous.norm.aestronglyMeasurable).1
    h.velocity_norm_memLp_two

open scoped RealInnerProductSpace Interval
open InnerProductSpace

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1000000 in
theorem EulerGlobalSol.comparison_energy_defect
    {u₀ : V₃ → V₃} {v w : V₃ → ℝ → V₃} {p q : V₃ → ℝ → ℝ}
    (h : EulerGlobalSol u₀ v p) {T : ℝ} (hT : 0 < T)
    (hw : ContDiffOn ℝ 1 (↿w) (univ ×ˢ Icc 0 T))
    (hwdiv : ∀ x, ∀ t ∈ Icc 0 T, divR (w · t) x = 0)
    (hq : ∀ t ∈ Icc 0 T, Differentiable ℝ (q · t))
    (hw₀ : MemLp (w · 0) 2) (hwT : MemLp (w · T) 2) :
    let d := fun (x : V₃) (t : ℝ) => v x t - w x t
    let R := fun (x : V₃) (t : ℝ) =>
      derivWithin (w x ·) (Icc 0 T) t + fderiv ℝ (w · t) x (w x t) + gradient (q · t) x
    let J := fun (x : V₃) (t : ℝ) =>
      ‖d x t‖ ^ 2 • v x t + (2 * (p x t - q x t)) • d x t
    let F := fun (x : V₃) (t : ℝ) =>
      divR (J · t) x + 2 * ⟪d x t, fderiv ℝ (w · t) x (d x t) + R x t⟫_ℝ
    let D := fun x : V₃ => ∫ t in (0 : ℝ)..T, F x t
    Integrable D ∧ (∫ x : V₃, D x) =
      (∫ x : V₃, ‖d x 0‖ ^ 2) - ∫ x : V₃, ‖d x T‖ ^ 2 := by
  classical
  intro d R J F D
  have hv : ContDiffOn ℝ 1 (↿v) (univ ×ˢ Ici 0) := h.v_smooth.of_le (by decide)
  have hp : ContDiffOn ℝ 1 (↿p) (univ ×ˢ Ici 0) := h.p_smooth.of_le (by decide)
  have hsub : Icc (0 : ℝ) T ⊆ Ici 0 := fun _ ht => ht.1
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  have htime {S : Set ℝ} (f : V₃ → ℝ → V₃)
      (hf : ContDiffOn ℝ 1 (↿f) (univ ×ˢ S)) (x : V₃) :
      ContDiffOn ℝ 1 (f x ·) S := by
    have hc : ContDiff ℝ 1 (fun s : ℝ => (x, s)) := by fun_prop
    exact hf.comp hc.contDiffOn (fun s hs => ⟨mem_univ _, hs⟩)
  have hspace {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      {S : Set ℝ} (f : V₃ → ℝ → W) (hf : ContDiffOn ℝ 1 (↿f) (univ ×ˢ S))
      {t : ℝ} (ht : t ∈ S) : ContDiff ℝ 1 (f · t) := by
    have hc : ContDiff ℝ 1 (fun y : V₃ => (y, t)) := by fun_prop
    have hm : MapsTo (fun y : V₃ => (y, t)) univ (univ ×ˢ S) :=
      fun y _ => ⟨mem_univ _, ht⟩
    exact contDiffOn_univ.mp (hf.comp hc.contDiffOn hm)
  have hrank (l : V₃ →L[ℝ] ℝ) (a : V₃) :
      (l.smulRight a).trace ℝ V₃ = l a := by
    change LinearMap.trace ℝ V₃ (l.toLinearMap.smulRight a) = l a
    exact LinearMap.trace_smulRight _ _
  have htrace (c : ℝ) (A : V₃ →L[ℝ] V₃) (l : V₃ →L[ℝ] ℝ) (a : V₃) :
      (c • A + l.smulRight a).trace ℝ V₃ = c * A.trace ℝ V₃ + l a := by
    change LinearMap.trace ℝ V₃ (c • A.toLinearMap + (l.smulRight a).toLinearMap) = _
    rw [map_add, map_smul, hrank] <;> rfl
  have htrAdd (A B : V₃ →L[ℝ] V₃) :
      (A + B).trace ℝ V₃ = A.trace ℝ V₃ + B.trace ℝ V₃ := by
    change LinearMap.trace ℝ V₃ (A.toLinearMap + B.toLinearMap) = _
    rw [map_add]
  have hg (f : V₃ → ℝ) (x a : V₃) : ⟪a, gradient f x⟫_ℝ = fderiv ℝ f x a := by
    rw [real_inner_comm]
    change (InnerProductSpace.toDual ℝ V₃ (gradient f x)) a = _
    simp [gradient]
  have hbal (x : V₃) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => -(‖d x s‖ ^ 2)) (F x t) (Icc 0 T) t := by
    let A := fderiv ℝ (v · t) x
    let B := fderiv ℝ (w · t) x
    have hvx := (hspace v hv (hsub ht)).differentiable le_rfl x
    have hwx := (hspace w hw ht).differentiable le_rfl x
    have hpx := (hspace p hp (hsub ht)).differentiable le_rfl x
    have hvt := (htime v hv x).differentiableOn le_rfl t (hsub ht)
    have hwt := (htime w hw x).differentiableOn le_rfl t ht
    have hdt : HasDerivWithinAt (d x ·)
        (derivWithin (v x ·) (Ici 0) t - derivWithin (w x ·) (Icc 0 T) t)
        (Icc 0 T) t := (hvt.hasDerivWithinAt.mono hsub).sub hwt.hasDerivWithinAt
    have hds : HasFDerivAt (d · t) (A - B) x := hvx.hasFDerivAt.sub hwx.hasFDerivAt
    have hn : HasFDerivAt (fun z : V₃ => ‖z‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (d x t)) (d x t) := by
      simpa [two_smul] using (hasStrictFDerivAt_norm_sq (d x t)).hasFDerivAt
    have hpd : HasFDerivAt (fun y => 2 * (p y t - q y t))
        ((2 : ℝ) • (fderiv ℝ (p · t) x - fderiv ℝ (q · t) x)) x :=
      (hpx.hasFDerivAt.sub (hq t ht x).hasFDerivAt).const_smul (2 : ℝ)
    have hfd := (((hn.comp x hds).smul hvx.hasFDerivAt).add (hpd.smul hds)).fderiv
    change fderiv ℝ (J · t) x = _ at hfd
    have htrv : A.trace ℝ V₃ = 0 := h.incompressible x t ht.1
    have htrw : B.trace ℝ V₃ = 0 := hwdiv x t ht
    have htrd : (A - B).trace ℝ V₃ = 0 := by
      change LinearMap.trace ℝ V₃ (A.toLinearMap - B.toLinearMap) = 0
      rw [map_sub, htrv, htrw, sub_self]
    have hflux : divR (J · t) x =
        2 * ⟪d x t, A (v x t) - B (v x t)⟫_ℝ +
        2 * (fderiv ℝ (p · t) x (d x t) - fderiv ℝ (q · t) x (d x t)) := by
      unfold divR
      rw [hfd, htrAdd, htrace, htrace]
      change (_ * A.trace ℝ V₃ + _) + (_ * (A - B).trace ℝ V₃ + _) = _
      rw [htrv, htrd]
      simp only [mul_zero, zero_add] <;> rfl
    have he := congrArg (fun z : V₃ => ⟪d x t, z⟫_ℝ) (h.equation x t ht.1)
    change ⟪d x t, derivWithin (v x ·) (Ici 0) t + A (v x t)⟫_ℝ =
      ⟪d x t, -gradient (p · t) x⟫_ℝ at he
    have hBd : B (d x t) = B (v x t) - B (w x t) := map_sub B _ _
    have hF : F x t = -(2 * ⟪d x t,
        derivWithin (v x ·) (Ici 0) t - derivWithin (w x ·) (Icc 0 T) t⟫_ℝ) := by
      change divR (J · t) x + 2 * ⟪d x t, B (d x t) +
        (derivWithin (w x ·) (Icc 0 T) t + B (w x t) + gradient (q · t) x)⟫_ℝ = _
      rw [hflux, hBd]
      simp only [inner_add_right, inner_sub_right, inner_neg_right, hg] at he ⊢
      linarith
    rw [hF]
    exact hdt.norm_sq.neg
  have hpoint (x : V₃) :
      (∫ t in (0 : ℝ)..T, F x t) = ‖d x 0‖ ^ 2 - ‖d x T‖ ^ 2 := by
    let e := fun t : ℝ => -(‖d x t‖ ^ 2)
    have hd : ContDiffOn ℝ 1 (d x ·) (Icc 0 T) :=
      ((htime v hv x).mono hsub).sub (htime w hw x)
    have h1 : ContDiffOn ℝ 1 e (Icc 0 T) := by
      simpa only [e, real_inner_self_eq_norm_sq] using (hd.inner ℝ hd).neg
    have hc : ContinuousOn (F x) (Icc 0 T) := by
      apply (h1.continuousOn_derivWithin hu le_rfl).congr
      intro t ht
      exact ((hbal x t ht).derivWithin (hu t ht)).symm
    have hi : IntervalIntegrable (F x) volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      rwa [uIcc_of_le hT.le]
    calc
      _ = e T - e 0 := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le h1.continuousOn _ hi
        intro t ht
        exact (hbal x t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      _ = _ := by dsimp [e]; ring
  have hL (t : ℝ) (ht : 0 ≤ t) (hm : MemLp (w · t) 2) :
      Integrable (fun x => ‖d x t‖ ^ 2) := by
    have hvn : MemLp (fun x => ‖v x t‖) 2 := h.square_integrable t ht
    have hvL : MemLp (v · t) 2 :=
      (memLp_two_iff_integrable_sq_norm (hspace v hv ht).continuous.aestronglyMeasurable).2
        ((memLp_two_iff_integrable_sq hvn.aestronglyMeasurable).1 hvn)
    have hd : MemLp (d · t) 2 := hvL.sub hm
    exact (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).1 hd
  change Integrable (fun x : V₃ => ∫ t in (0 : ℝ)..T, F x t) ∧
    (∫ x : V₃, ∫ t in (0 : ℝ)..T, F x t) = _
  rw [funext hpoint]
  exact ⟨(hL 0 le_rfl hw₀).sub (hL T hT.le hwT), integral_sub (hL 0 le_rfl hw₀) (hL T hT.le hwT)⟩



end Problem
