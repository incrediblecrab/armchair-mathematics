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

namespace DyadicRestart

open Set MeasureTheory Function Filter
open scoped ENNReal Topology

noncomputable def radius (R : ℝ) (j : ℕ) : ℝ := R * 2 ^ j
def band (R : ℝ) (j : ℕ) : Set ℝ := Ioc (R * 2^j) (R * 2^(j+1))
noncomputable def coeff (μ : Measure ℝ) (R : ℝ) (j : ℕ) : ℝ :=
  μ.real (band R j) / radius R j
noncomputable def kernel (j k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (max j k - min j k)

private theorem radii_strict {R : ℝ} (hR : 0 < R) :
    StrictMono (fun j : ℕ => R * 2^j) := by
  apply strictMono_nat_of_lt_succ
  intro j
  apply mul_lt_mul_of_pos_left _ hR
  rw [pow_succ]
  linarith [show 0 < (2 : ℝ)^j by positivity]

private theorem radius_ge {R : ℝ} (hR : 0 < R) (j : ℕ) : R ≤ R * 2^j := by
  simpa using (radii_strict hR).monotone (Nat.zero_le j)

theorem bands_disjoint {R : ℝ} (hR : 0 < R) : Pairwise (Disjoint on band R) := by
  have aux (i j : ℕ) (h : i < j) : Disjoint (band R i) (band R j) := by
    apply Set.disjoint_left.mpr
    intro y hi hj
    exact (not_lt_of_ge (hi.2.trans ((radii_strict hR).monotone h))) hj.1
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux i j h
  · exact (aux j i h).symm

theorem bands_cover {R : ℝ} (hR : 0 < R) : (⋃ j : ℕ, band R j) = Ioi R := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact (radius_ge hR j).trans_lt hj.1
  · intro hy
    change R < y at hy
    obtain ⟨k, hk⟩ := exists_nat_gt (y / R)
    have hpow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ)^n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Nat.cast_succ, pow_succ]
        linarith [Nat.cast_nonneg (α := ℝ) n]
    have hk' : y / R ≤ (2 : ℝ)^k := by linarith [hpow k]
    have hex : ∃ j : ℕ, y ≤ R * 2^j :=
      ⟨k, by simpa only [mul_comm R ((2 : ℝ)^k)] using (div_le_iff₀ hR).mp hk'⟩
    have hn : y ≤ R * 2^(Nat.find hex) := Nat.find_spec hex
    cases he : Nat.find hex with
    | zero =>
      rw [he] at hn
      simp only [pow_zero, mul_one] at hn
      exact (not_lt_of_ge hn hy).elim
    | succ j =>
      apply mem_iUnion.mpr
      refine ⟨j, ?_, ?_⟩
      · exact lt_of_not_ge (Nat.find_min hex (show j < Nat.find hex by omega))
      · simpa only [he] using hn

theorem spectral_shell_sum {R : ℝ} (hR : 0 < R) {μ : Measure ℝ} {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioi R) μ) :
    HasSum (fun j => ∫ y in band R j, w y ∂μ) (∫ y in Ioi R, w y ∂μ) := by
  rw [← bands_cover hR] at hw ⊢
  exact hasSum_integral_iUnion (fun _ => measurableSet_Ioc) (bands_disjoint hR) hw

private theorem mass_summable {R : ℝ} (hR : 0 < R) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Summable (fun j => μ.real (band R j)) := by
  simpa [smul_eq_mul] using
    (spectral_shell_sum hR (integrable_const (1 : ℝ) (μ := μ)).integrableOn).summable

private theorem coeff_nonneg {R : ℝ} (hR : 0 < R) (μ : Measure ℝ) (j : ℕ) :
    0 ≤ coeff μ R j := by
  unfold coeff radius
  positivity

theorem coeff_sq_summable {R : ℝ} (hR : 0 < R) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Summable (fun j => (coeff μ R j)^2) := by
  have ha := coeff_nonneg hR μ
  have hs : Summable (coeff μ R) := by
    apply Summable.of_nonneg_of_le ha _ ((mass_summable hR μ).mul_right R⁻¹)
    intro j
    change μ.real (band R j) / (R * 2^j) ≤ μ.real (band R j) * R⁻¹
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) hR (radius_ge hR j)
  have hu (j : ℕ) : coeff μ R j ≤ ∑' i, coeff μ R i := by
    simpa using (Summable.sum_le_tsum ({j} : Finset ℕ) (fun i _ => ha i) hs)
  apply Summable.of_nonneg_of_le (fun j => sq_nonneg _) _ (hs.mul_left (∑' i, coeff μ R i))
  intro j
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (hu j) (ha j)

theorem spectral_majorant {R : ℝ} (hR : 0 < R) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {w : ℝ → ℝ} (hw : IntegrableOn w (Ioi R) μ) (ha : AntitoneOn w (Ici R))
    (hn : ∀ y ≥ R, 0 ≤ w y) :
    Summable (fun j : ℕ => μ.real (band R j) * w (R * 2^j)) ∧
    (∫ y in Ioi R, w y ∂μ) ≤ ∑' j : ℕ, μ.real (band R j) * w (R * 2^j) := by
  have hs : Summable (fun j : ℕ => μ.real (band R j) * w (R * 2^j)) := by
    apply Summable.of_nonneg_of_le _ _ ((mass_summable hR μ).mul_right (w R))
    · intro j
      exact mul_nonneg (by positivity) (hn _ (radius_ge hR j))
    · intro j
      exact mul_le_mul_of_nonneg_left
        (ha (le_refl R) (radius_ge hR j) (radius_ge hR j)) (by positivity)
  refine ⟨hs, ?_⟩
  have hsum := spectral_shell_sum hR hw
  rw [← hsum.tsum_eq]
  apply hsum.summable.tsum_le_tsum _ hs
  intro j
  have hsub : band R j ⊆ Ioi R := fun y hy => (radius_ge hR j).trans_lt hy.1
  have hle : ∀ᵐ y ∂μ.restrict (band R j), w y ≤ w (R * 2^j) := by
    filter_upwards [ae_restrict_mem (μ := μ) (show MeasurableSet (band R j) from
      measurableSet_Ioc)] with y hy
    have hyR : R < y := hsub hy
    exact ha (radius_ge hR j) hyR.le hy.1.le
  simpa [smul_eq_mul] using
    (integral_mono_ae (hw.mono_set hsub) (integrable_const (w (R*2^j))) hle)

theorem kernel_symm (j k : ℕ) : kernel j k = kernel k j := by
  unfold kernel
  rw [max_comm j k, min_comm j k]

private theorem kernel_shift (j k : ℕ) :
    kernel (j + 1) (k + 1) = kernel j k := by
  unfold kernel
  have h : max (j + 1) (k + 1) - min (j + 1) (k + 1) =
      max j k - min j k := by omega
  rw [h]

private theorem geom_bound (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ, ← Finset.sum_mul, pow_zero]
    linarith

theorem row_bound (j n : ℕ) :
    (∑ k ∈ Finset.range n, kernel j k) ≤ 3 - (1 / 2 : ℝ) ^ j := by
  induction j generalizing n with
  | zero =>
    have h : (∑ k ∈ Finset.range n, kernel 0 k) ≤ 2 := by
      simpa [kernel] using geom_bound n
    simpa only [pow_zero, show (3 : ℝ) - 1 = 2 by norm_num] using h
  | succ j ih =>
    cases n with
    | zero =>
      have h := ih 0
      simp only [Finset.range_zero, Finset.sum_empty] at h ⊢
      rw [pow_succ]
      linarith
    | succ n =>
      rw [Finset.sum_range_succ']
      have h0 : kernel (j + 1) 0 = (1 / 2 : ℝ) ^ (j + 1) := by simp [kernel]
      simp only [kernel_shift, h0, pow_succ]
      linarith [ih n]

theorem finite_square_bound (n : ℕ) (a : ℕ → ℝ) :
    (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, kernel j k * a j * a k) ≤
      3 * ∑ j ∈ Finset.range n, (a j) ^ 2 := by
  have hrow :
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, kernel j k * (a j) ^ 2) ≤
        3 * ∑ j ∈ Finset.range n, (a j) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((row_bound j n).trans (sub_le_self _ (by positivity))) (sq_nonneg _)
  have hswap :
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, kernel j k * (a k) ^ 2) =
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, kernel j k * (a j) ^ 2) := by
    calc
      _ = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n, kernel j k * (a k) ^ 2 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        rw [kernel_symm k j]
  have hterm (j k : ℕ) :
      2 * (kernel j k * a j * a k) ≤
        kernel j k * (a j) ^ 2 + kernel j k * (a k) ^ 2 := by
    have hk : 0 ≤ kernel j k := by unfold kernel; positivity
    nlinarith only [mul_nonneg hk (sq_nonneg (a j - a k))]
  have hsum :
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, 2 * (kernel j k * a j * a k)) ≤
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (kernel j k * (a j) ^ 2 + kernel j k * (a k) ^ 2) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  rw [hswap] at hsum
  linarith only [hsum, hrow]

private theorem pair_of_le {R : ℝ} (hR : 0 < R) {j k : ℕ} (h : j ≤ k) :
    radius R j * radius R k / ((radius R j)^2 + (radius R k)^2) ≤ kernel j k := by
  have hf : radius R k = radius R j * 2 ^ (k-j) := by
    unfold radius
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  have hker : kernel j k = ((2 : ℝ) ^ (k-j))⁻¹ := by
    simp [kernel, max_eq_right h, min_eq_left h]
  have hj : 0 < radius R j := by unfold radius; positivity
  have hd : 0 < (2 : ℝ)^(k-j) := by positivity
  rw [hker, hf, ← one_div, div_le_div_iff₀ (by positivity) hd]
  nlinarith only [sq_nonneg (radius R j)]

theorem pair_bound {R : ℝ} (hR : 0 < R) (j k : ℕ) :
    radius R j * radius R k / ((radius R j)^2 + (radius R k)^2) ≤ kernel j k := by
  by_cases h : j ≤ k
  · exact pair_of_le hR h
  · simpa only [mul_comm (radius R k) (radius R j),
        add_comm ((radius R k)^2) ((radius R j)^2), kernel_symm k j] using
      (pair_of_le hR (show k ≤ j by omega))

theorem finite_heat_bound {R : ℝ} (hR : 0 < R) (n : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) :
    (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (radius R j * radius R k / ((radius R j)^2 + (radius R k)^2)) * a j * a k) ≤
      3 * ∑ j ∈ Finset.range n, (a j)^2 :=
  (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pair_bound hR j k) (ha j)) (ha k)).trans
    (finite_square_bound n a)

noncomputable def heatAtom (ν r a x : ℝ) : ℝ := (r * a) * Real.exp (-(ν * r^2 * x))

private theorem exp_integral_bound {c : ℝ} (hc : 0 < c) (h : ℝ) :
    (∫ x in (0 : ℝ)..h, Real.exp (-(c * x))) ≤ 1 / c := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => -Real.exp (-(c*y)) / c)
      (Real.exp (-(c*x))) x := by
    have hh := (((hasDerivAt_id x).const_mul c).neg.exp.neg.div_const c)
    convert hh using 1 <;> dsimp <;> field_simp [hc.ne'] <;> ring
  have hi : IntervalIntegrable (fun y : ℝ => Real.exp (-(c*y))) volume 0 h :=
    Continuous.intervalIntegrable (by fun_prop) ..
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi,
    ← sub_div, div_le_div_iff_of_pos_right hc]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  linarith [Real.exp_pos (-(c*h))]

theorem integrated_pair {ν r s a b : ℝ} (hν : 0 < ν)
    (hr : 0 < r) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ℝ) :
    (∫ x in (0 : ℝ)..h, heatAtom ν r a x * heatAtom ν s b x) ≤
      (r*s / (r^2+s^2)) * a * b / ν := by
  have he (x : ℝ) : heatAtom ν r a x * heatAtom ν s b x =
      ((r*a)*(s*b)) * Real.exp (-(ν*(r^2+s^2)*x)) := by
    unfold heatAtom
    rw [show -(ν*(r^2+s^2)*x) = -(ν*r^2*x) + -(ν*s^2*x) by ring, Real.exp_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  calc
    _ ≤ ((r*a)*(s*b)) * (1 / (ν*(r^2+s^2))) :=
      mul_le_mul_of_nonneg_left (exp_integral_bound (by positivity) h) (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem integrated_finite {ν : ℝ} (hν : 0 < ν) (r a : ℕ → ℝ)
    (hr : ∀ j, 0 < r j) (ha : ∀ j, 0 ≤ a j) (n : ℕ) (h : ℝ) :
    (∫ x in (0 : ℝ)..h, (∑ j ∈ Finset.range n, heatAtom ν (r j) (a j) x)^2) ≤
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (r j*r k / ((r j)^2+(r k)^2)) * a j * a k / ν := by
  have he (x : ℝ) : (∑ j ∈ Finset.range n, heatAtom ν (r j) (a j) x)^2 =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        heatAtom ν (r j) (a j) x * heatAtom ν (r k) (a k) x := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_le_sum
    intro j _
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_le_sum fun k _ => integrated_pair hν (hr j) (hr k) (ha j) (ha k) h
    · intro k _
      exact Continuous.intervalIntegrable (by unfold heatAtom; fun_prop) ..
  · intro j _
    exact Continuous.intervalIntegrable (by unfold heatAtom; fun_prop) ..

theorem infinite_heat_bound_of_finite (b : ℕ → ℝ → ℝ)
    (hc : ∀ j, Continuous (b j)) (hn : ∀ j x, 0 ≤ b j x)
    {h D : ℝ} (hh : 0 ≤ h)
    (hfinite : ∀ n : ℕ, (∫ x in (0 : ℝ)..h, (∑ j ∈ Finset.range n, b j x)^2) ≤ D)
    (hs : ∀ x ∈ Ioc 0 h, Summable (fun j => b j x))
    (g : ℝ → ℝ) (hg : ∀ x ∈ Ioc 0 h, 0 ≤ g x ∧ g x ≤ ∑' j, b j x) :
    (∫⁻ x in Ioc 0 h, ENNReal.ofReal ((g x)^2)) ≤ ENNReal.ofReal D := by
  let p (n : ℕ) (x : ℝ) := ∑ j ∈ Finset.range n, b j x
  have hp (n : ℕ) (x : ℝ) : 0 ≤ p n x := Finset.sum_nonneg fun j _ => hn j x
  have hcont (n : ℕ) : Continuous (fun x => (p n x)^2) := by unfold p; fun_prop
  have hmeas (n : ℕ) : Measurable (fun x => ENNReal.ofReal ((p n x)^2)) :=
    (ENNReal.continuous_ofReal.comp (hcont n)).measurable
  have hmono : Monotone (fun n (x : ℝ) => ENNReal.ofReal ((p n x)^2)) := by
    apply monotone_nat_of_le_succ
    intro n x
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (hp n x)
    simp only [p, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hn n x)
  calc
    _ ≤ ∫⁻ x in Ioc 0 h, ⨆ n, ENNReal.ofReal ((p n x)^2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioc (a := 0) (b := h))] with x hx
      have hlim : Tendsto (fun n => p n x) atTop (𝓝 (∑' j, b j x)) :=
        (hs x hx).hasSum.tendsto_sum_nat
      calc
        _ ≤ ENNReal.ofReal ((∑' j, b j x)^2) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hg x hx).1 (hg x hx).2 2)
        _ ≤ _ := le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp (hlim.pow 2))
          (fun n => le_iSup (fun k => ENNReal.ofReal ((p k x)^2)) n)
    _ = ⨆ n, ∫⁻ x in Ioc 0 h, ENNReal.ofReal ((p n x)^2) := lintegral_iSup hmeas hmono
    _ ≤ _ := by
      apply iSup_le
      intro n
      have hi : IntegrableOn (fun x => (p n x)^2) (Ioc 0 h) :=
        (hcont n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 h)] (fun x => (p n x)^2) :=
        Eventually.of_forall fun x => sq_nonneg _
      rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
      apply ENNReal.ofReal_le_ofReal
      simpa only [intervalIntegral.integral_of_le hh, p] using hfinite n

noncomputable def tailCostSq (μ : Measure ℝ) (ν R h : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioc 0 h, ENNReal.ofReal ((∫ y in Ioi R, Real.exp (-(ν*y^2*x)) ∂μ)^2)

theorem spectral_heat_bound {ν R h : ℝ} (hν : 0 < ν) (hR : 0 < R) (hh : 0 ≤ h)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    tailCostSq μ ν R h ≤ ENNReal.ofReal ((3 * ∑' j, (coeff μ R j)^2) / ν) := by
  let r := radius R
  let a := coeff μ R
  let b : ℕ → ℝ → ℝ := fun j => heatAtom ν (r j) (a j)
  have hr (j : ℕ) : 0 < r j := by dsimp [r, radius]; positivity
  have ha : ∀ j, 0 ≤ a j := coeff_nonneg hR μ
  have hb (j : ℕ) (x : ℝ) :
      b j x = μ.real (band R j) * Real.exp (-(ν*(r j)^2*x)) := by
    change (r j * (μ.real (band R j) / r j)) * _ = _
    rw [show r j * (μ.real (band R j) / r j) = μ.real (band R j) by
      field_simp [(hr j).ne'] <;> ring]
  have hf (n : ℕ) : (∫ x in (0 : ℝ)..h, (∑ j ∈ Finset.range n, b j x)^2) ≤
      (3 * ∑' j, (a j)^2) / ν := calc
    _ ≤ ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          (r j*r k / ((r j)^2+(r k)^2)) * a j * a k / ν :=
      integrated_finite hν r a hr ha n h
    _ = (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          (r j*r k / ((r j)^2+(r k)^2)) * a j * a k) / ν := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right ((finite_heat_bound hR n a ha).trans
      (mul_le_mul_of_nonneg_left
        (Summable.sum_le_tsum (Finset.range n) (fun j _ => sq_nonneg _)
          (coeff_sq_summable hR μ)) (by norm_num))) hν.le
  have hm (x : ℝ) (hx : 0 ≤ x) : Summable (fun j => b j x) ∧
      (∫ y in Ioi R, Real.exp (-(ν*y^2*x)) ∂μ) ≤ ∑' j, b j x := by
    have hi : Integrable (fun y : ℝ => Real.exp (-(ν*y^2*x))) μ := by
      apply (integrable_const (1 : ℝ) (μ := μ)).mono'
      · exact Continuous.aestronglyMeasurable (by fun_prop)
      · filter_upwards with y
        change ‖Real.exp (-(ν*y^2*x))‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hn : -(ν*y^2*x) ≤ 0 := neg_nonpos.mpr (by positivity)
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hn
    have hanti : AntitoneOn (fun y : ℝ => Real.exp (-(ν*y^2*x))) (Ici R) := by
      intro y hy z hz hyz
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hR.le.trans hy) hyz 2) hν.le) hx))
    simpa only [hb, r, radius] using spectral_majorant hR μ hi.integrableOn hanti
      (fun _ _ => (Real.exp_pos _).le)
  apply infinite_heat_bound_of_finite b _ _ hh hf (fun x hx => (hm x hx.1.le).1)
  · intro x hx
    exact ⟨integral_nonneg (fun _ => (Real.exp_pos _).le), (hm x hx.1.le).2⟩
  · intro j
    dsimp [b, heatAtom]
    fun_prop
  · intro j x
    rw [hb]
    positivity

theorem square_sum_of_cost {ν R h : ℝ} (hν : 0 < ν) (hR : 0 < R) (hh : 0 ≤ h)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hfail : ENNReal.ofReal (ν / 32) < tailCostSq μ ν R h) :
    ν^2 / 96 < ∑' j, (coeff μ R j)^2 := by
  have hu := hfail.trans_le (spectral_heat_bound hν hR hh μ)
  by_contra! hs
  have hc : (3 * ∑' j, (coeff μ R j)^2) / ν ≤ ν / 32 := by
    apply (div_le_iff₀ hν).mpr
    nlinarith only [hs]
  exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hc)) hu

theorem spectral_weight_shell {R : ℝ} (hR : 0 < R) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hw : IntegrableOn (fun y : ℝ => y⁻¹) (Ioi R) μ) (j : ℕ) :
    coeff μ R j ≤ 2 * ∫ y in band R j, y⁻¹ ∂μ := by
  have hr : 0 < R * 2^j := hR.trans_le (radius_ge hR j)
  have hsub : band R j ⊆ Ioi R := fun y hy => (radius_ge hR j).trans_lt hy.1
  have hle : ∀ᵐ y ∂μ.restrict (band R j), 1 / (2*(R*2^j)) ≤ y⁻¹ := by
    filter_upwards [ae_restrict_mem (μ := μ) (show MeasurableSet (band R j) from
      measurableSet_Ioc)] with y hy
    rw [← one_div y]
    apply one_div_le_one_div_of_le (hr.trans hy.1)
    simpa only [pow_succ, ← mul_assoc, mul_comm 2 (R*2^j)] using hy.2
  calc
    coeff μ R j = 2 * (∫ _y : ℝ in band R j, 1 / (2*(R*2^j)) ∂μ) := by
      simp only [coeff, radius, setIntegral_const, smul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_mono_ae (integrable_const _) (hw.mono_set hsub) hle) (by norm_num)

theorem shell_of_cost {ν R h B : ℝ} (hν : 0 < ν) (hR : 0 < R) (hh : 0 ≤ h)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hB : 0 < B)
    (hBsum : (∫ y in Ioi R, y⁻¹ ∂μ) ≤ B)
    (hfail : ENNReal.ofReal (ν / 32) < tailCostSq μ ν R h) :
    ∃ j, ν^2 / (384 * B) < ∫ y in band R j, y⁻¹ ∂μ := by
  have hw : IntegrableOn (fun y : ℝ => y⁻¹) (Ioi R) μ := by
    refine (integrable_const (1 / R) (μ := μ.restrict (Ioi R))).mono'
      measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Ioi (a := R))] with y hy
    have hyr : R < y := hy
    change ‖y⁻¹‖ ≤ 1 / R
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hR.trans hyr)), ← one_div y]
    exact one_div_le_one_div_of_le hR hyr.le
  let a := coeff μ R
  let b := fun j => ∫ y in band R j, y⁻¹ ∂μ
  have hb : HasSum b (∫ y in Ioi R, y⁻¹ ∂μ) := spectral_shell_sum hR hw
  have hab : ∀ j, a j ≤ 2 * b j := spectral_weight_shell hR μ hw
  have ha : ∀ j, 0 ≤ a j := coeff_nonneg hR μ
  have hS : ν^2 / 96 < ∑' j, (a j)^2 := square_sum_of_cost hν hR hh μ hfail
  by_contra! hsmall
  let c := ν^2 / (384 * B)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hle (j : ℕ) : (a j)^2 ≤ (4*c) * b j := calc
    (a j)^2 = a j * a j := pow_two _
    _ ≤ (2*c) * a j := mul_le_mul_of_nonneg_right
      ((hab j).trans (mul_le_mul_of_nonneg_left (hsmall j) (by norm_num))) (ha j)
    _ ≤ (2*c) * (2*b j) := mul_le_mul_of_nonneg_left (hab j) (by positivity)
    _ = _ := by ring
  have hg := hb.summable.mul_left (4*c)
  have hu : (∑' j, (4*c) * b j) ≤ ν^2 / 96 := by
    rw [tsum_mul_left, hb.tsum_eq]
    calc
      (4*c) * _ ≤ (4*c) * B := mul_le_mul_of_nonneg_left hBsum (by positivity)
      _ = _ := by dsimp [c]; field_simp [hB.ne'] <;> ring
  exact (not_lt_of_ge (((coeff_sq_summable hR μ).tsum_le_tsum hle hg).trans hu)) hS

end DyadicRestart



end Problem
