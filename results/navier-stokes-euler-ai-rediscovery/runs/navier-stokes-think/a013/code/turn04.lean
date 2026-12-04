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

open ContDiff Set Filter
open scoped Topology

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

theorem stopped_force_jet_bound
    {f : V₃ → ℝ → V₃} (hf : AdmissibleForce f) {T : ℝ}
    (hstop : ∀ x s, T < s → f x s = 0)
    (m n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 < t → t < T →
      ‖iteratedFDeriv ℝ m (↿f) (x, t)‖ ≤
        C / (1 + ‖x‖)^K * (2 * (T - t))^n := by
  let F : V₃ × ℝ → V₃ := ↿f
  let S : Set (V₃ × ℝ) := univ ×ˢ Ici 0
  let J := fun j : ℕ => iteratedFDeriv ℝ j F
  have hS : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set V₃)).prod (uniqueDiffOn_Ici 0)
  have hopen {z : V₃ × ℝ} (hz : 0 < z.2) : S ∈ 𝓝 z :=
    prod_mem_nhds univ_mem (Ici_mem_nhds hz)
  have hF {z : V₃ × ℝ} (hz : 0 < z.2) : ContDiffAt ℝ ∞ F z :=
    hf.smooth.contDiffAt (hopen hz)
  have hdJ (j : ℕ) {z : V₃ × ℝ} (hz : 0 < z.2) :
      DifferentiableAt ℝ (J j) z := by
    change DifferentiableAt ℝ (iteratedFDeriv ℝ j F) z
    have h := hF hz
    first
    | exact h.differentiableAt_iteratedFDeriv (by simp)
    | exact (h.contDiffAt_iteratedFDeriv (m := 1) (by simp)).differentiableAt (by simp)
    | exact?
  have hnorm (j : ℕ) (z : V₃ × ℝ) :
      ‖fderiv ℝ (J j) z‖ = ‖J (j + 1) z‖ := by
    change ‖fderiv ℝ (iteratedFDeriv ℝ j F) z‖ = ‖iteratedFDeriv ℝ (j + 1) F z‖
    first
    | exact norm_fderiv_iteratedFDeriv
    | exact norm_fderiv_iteratedFDeriv.symm
    | rw [norm_fderiv_iteratedFDeriv]
  have hvanish (i : ℕ) : ∀ z : V₃ × ℝ, T < z.2 → J i z = 0 := by
    induction i with
    | zero =>
      intro z hz
      have hzero : F z = 0 := hstop z.1 z.2 hz
      apply norm_eq_zero.mp
      simp [J, hzero]
    | succ i ih =>
      intro z hz
      have hnear : ∀ᶠ y : V₃ × ℝ in 𝓝 z, T < y.2 :=
        (continuous_snd.tendsto z) (Ioi_mem_nhds hz)
      have heq : J i =ᶠ[𝓝 z] (fun _ => 0) := hnear.mono (fun y hy => ih y hy)
      have hd0 : fderiv ℝ (J i) z = 0 := by
        first
        | simpa using (heq.fderiv_eq (𝕜 := ℝ))
        | apply HasFDerivAt.fderiv
          first
          | exact (hasFDerivAt_const _ _).congr_of_eventuallyEq heq
          | exact heq.hasFDerivAt_iff.mpr (hasFDerivAt_const _ _)
      apply norm_eq_zero.mp
      rw [← hnorm i z, hd0, norm_zero]
  have hbase (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : V₃) (t : ℝ), 0 < t →
      ‖J j (x,t)‖ ≤ C / (1 + ‖x‖)^K := by
    obtain ⟨C, hC⟩ := hf.decay j K
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro x t ht
    have hz : (x,t) ∈ S := ⟨mem_univ _, ht.le⟩
    have hu := hS (x,t) hz
    have hd : ContDiffAt ℝ j F (x,t) := (hF (z := (x,t)) ht).of_le (by simp)
    have hw : iteratedFDerivWithin ℝ j F S (x,t) = iteratedFDeriv ℝ j F (x,t) := by
      apply iteratedFDerivWithin_eq_iteratedFDeriv <;> assumption
    have h := hC x t ht.le
    change ‖iteratedFDerivWithin ℝ j F S (x,t)‖ ≤ _ at h
    rw [hw] at h
    calc
      ‖J j (x,t)‖ ≤ C / (1 + ‖x‖ + t)^K := h
      _ ≤ max C 0 / (1 + ‖x‖ + t)^K :=
        div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 / (1 + ‖x‖)^K :=
        div_le_div_of_nonneg_left (le_max_right _ _) (by positivity)
          (Real.rpow_le_rpow (by positivity) (by linarith) hK)
  have hstep : ∀ q j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : V₃) (t b : ℝ), 0 < t → t ≤ b → (∀ i, J i (x,b) = 0) →
        ‖J j (x,t)‖ ≤ C / (1 + ‖x‖)^K * (b - t)^q := by
    intro q
    induction q with
    | zero =>
      intro j
      obtain ⟨C,hC,h⟩ := hbase j
      exact ⟨C,hC,fun x t _ ht _ _ => by simpa using h x t ht⟩
    | succ q ih =>
      intro j
      obtain ⟨C,hC,h⟩ := ih (j + 1)
      refine ⟨C,hC,?_⟩
      intro x t b ht htb hz
      let A : Set (V₃ × ℝ) := ({x} : Set V₃) ×ˢ Icc t b
      let L := C / (1 + ‖x‖)^K * (b - t)^q
      have hc : Convex ℝ A := (convex_singleton x).prod (convex_Icc t b)
      have hd : ∀ z ∈ A, HasFDerivWithinAt (J j) (fderiv ℝ (J j) z) A z :=
        fun z hza => (hdJ j (z := z) (ht.trans_le hza.2.1)).hasFDerivAt.hasFDerivWithinAt
      have hL : ∀ z ∈ A, ‖fderiv ℝ (J j) z‖ ≤ L := by
        rintro ⟨y,s⟩ ⟨hy,hs⟩
        have hy' : y = x := hy
        subst y
        rw [hnorm]
        exact (h x s b (ht.trans_le hs.1) hs.2 hz).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (sub_nonneg.mpr hs.2) (sub_le_sub_left hs.1 b) q)
            (div_nonneg hC (by positivity)))
      have htA : (x,t) ∈ A := ⟨rfl,le_rfl,htb⟩
      have hbA : (x,b) ∈ A := ⟨rfl,htb,le_rfl⟩
      have hLip : ‖J j (x,b) - J j (x,t)‖ ≤ L * ‖(x,b) - (x,t)‖ := by
        first
        | exact hc.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hL htA hbA
        | exact hc.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hL hbA htA
      have hdist : ‖(x,b) - (x,t)‖ = b - t := by
        simp [Prod.norm_def, abs_of_nonneg (sub_nonneg.mpr htb), sub_nonneg.mpr htb,
          Real.norm_eq_abs]
      simpa only [hz j, zero_sub, norm_neg, hdist, L, pow_succ, mul_assoc] using hLip
  obtain ⟨C,hC,h⟩ := hstep n m
  refine ⟨C,hC,?_⟩
  intro x t ht htT
  let b := 2*T - t
  have hb : T < b := by dsimp [b]; linarith
  have hbsub : b - t = 2 * (T - t) := by dsimp [b]; ring
  simpa only [hbsub] using h x t b ht (htT.trans hb).le (fun i => hvanish i (x,b) hb)



end Problem
