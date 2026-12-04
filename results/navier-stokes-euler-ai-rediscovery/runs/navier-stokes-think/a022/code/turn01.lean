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

open Filter
open scoped BigOperators Topology

/-- For the signed mild linearization `T = -L_w`, take `p j` to be the path
norm through slab `j`. Only the same-slab gain `q` must be small; the
history gain `M` need not be. The summed Neumann preconditioners converge
in operator norm to an exact right inverse. -/
theorem slabwise_neumann_right_inverse
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : X →L[ℝ] X) (p : ℕ → X → ℝ) (N : ℕ)
    {q M ρ : ℝ} (hq : 0 ≤ q) (hM : 0 ≤ M) (hqρ : q < ρ) (hρ : ρ < 1)
    (hp : ∀ j ≤ N, ∀ z : X, p j z ≤ ‖z‖)
    (hend : ∀ z : X, ‖z‖ ≤ p N z)
    (hbase : ∀ z : X, p 0 (T z) ≤ q * p 0 z)
    (hslab : ∀ j < N, ∀ z : X,
      p (j + 1) (T z) ≤ q * p (j + 1) z + M * p j z) :
    ∃ A : X →L[ℝ] X, (1 - T) * A = 1 ∧
      ∀ n : ℕ,
        ‖(1 : X →L[ℝ] X) - (1 - T) * (∑ j ∈ Finset.range n, T ^ j)‖ ≤
          (1 + M / (ρ - q)) ^ N * ρ ^ n ∧
        ‖A - (∑ j ∈ Finset.range n, T ^ j)‖ ≤
          (1 + M / (ρ - q)) ^ N * ρ ^ n * ‖A‖ := by
  let b : ℝ := 1 + M / (ρ - q)
  have hgap : 0 < ρ - q := sub_pos.mpr hqρ
  have hρ0 : 0 ≤ ρ := hq.trans hqρ.le
  have hb : 1 ≤ b := by
    dsimp [b]
    linarith [div_nonneg hM hgap.le]
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hstep : q * b + M ≤ ρ * b := by
    have hid : (ρ - q) * b = (ρ - q) + M := by
      dsimp [b]
      field_simp [hgap.ne'] <;> ring
    nlinarith only [hid, hgap.le]
  have hbpow (j : ℕ) : 1 ≤ b ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ b ^ j * b := mul_le_mul ih hb zero_le_one (pow_nonneg hb0 j)
        _ = b ^ (j + 1) := (pow_succ b j).symm
  have hiter (n : ℕ) : ∀ j ≤ N, ∀ z : X,
      p j ((T ^ n) z) ≤ b ^ j * ρ ^ n * ‖z‖ := by
    induction n with
    | zero =>
      intro j hj z
      rw [pow_zero T, pow_zero ρ, mul_one]
      change p j z ≤ b ^ j * ‖z‖
      exact (hp j hj z).trans (by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hbpow j) (norm_nonneg z))
    | succ n ih =>
      intro j hj z
      rw [pow_succ' T n]
      change p j (T ((T ^ n) z)) ≤ b ^ j * ρ ^ (n + 1) * ‖z‖
      cases j with
      | zero =>
        calc
          _ ≤ q * p 0 ((T ^ n) z) := hbase _
          _ ≤ q * (b ^ 0 * ρ ^ n * ‖z‖) :=
            mul_le_mul_of_nonneg_left (ih 0 (Nat.zero_le N) z) hq
          _ ≤ ρ * (b ^ 0 * ρ ^ n * ‖z‖) :=
            mul_le_mul_of_nonneg_right hqρ.le (by positivity)
          _ = _ := by rw [pow_succ ρ n]; ring
      | succ j =>
        have hj' : j < N := by omega
        calc
          _ ≤ q * p (j + 1) ((T ^ n) z) + M * p j ((T ^ n) z) :=
            hslab j hj' _
          _ ≤ q * (b ^ (j + 1) * ρ ^ n * ‖z‖) +
                M * (b ^ j * ρ ^ n * ‖z‖) :=
            add_le_add (mul_le_mul_of_nonneg_left (ih _ hj z) hq)
              (mul_le_mul_of_nonneg_left (ih j hj'.le z) hM)
          _ = (q * b + M) * (b ^ j * ρ ^ n * ‖z‖) := by
            rw [pow_succ b j]; ring
          _ ≤ (ρ * b) * (b ^ j * ρ ^ n * ‖z‖) :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = _ := by rw [pow_succ b j, pow_succ ρ n]; ring
  have hops (n : ℕ) : ‖T ^ n‖ ≤ b ^ N * ρ ^ n := by
    apply (T ^ n).opNorm_le_bound (by positivity)
    intro z
    exact (hend ((T ^ n) z)).trans (hiter n N le_rfl z)
  have hg : Summable (fun n : ℕ => b ^ N * ρ ^ n) :=
    (summable_geometric_of_lt_one hρ0 hρ).mul_left _
  have hsum : Summable (fun n : ℕ => T ^ n) :=
    Summable.of_norm_bounded hg hops
  let A : X →L[ℝ] X := ∑' n : ℕ, T ^ n
  have ht : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, T ^ j) atTop (𝓝 A) :=
    hsum.hasSum.tendsto_sum_nat
  have hgeom (n : ℕ) : (1 : X →L[ℝ] X) -
      (1 - T) * (∑ j ∈ Finset.range n, T ^ j) = T ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ← sub_sub, ih, sub_mul, one_mul, pow_succ' T n]
      abel
  have hz : Tendsto (fun n : ℕ => (1 : X →L[ℝ] X) -
      (1 - T) * (∑ j ∈ Finset.range n, T ^ j)) atTop (𝓝 0) := by
    simpa only [hgeom] using hsum.tendsto_atTop_zero
  have hl : Tendsto (fun n : ℕ => (1 : X →L[ℝ] X) -
      (1 - T) * (∑ j ∈ Finset.range n, T ^ j)) atTop (𝓝 (1 - (1 - T) * A)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)
  have hA : (1 - T) * A = 1 :=
    (sub_eq_zero.mp (tendsto_nhds_unique hl hz)).symm
  have hshift : A - 1 = T * A := by
    have he := hA
    rw [sub_mul, one_mul] at he
    calc
      A - 1 = A - (A - T * A) := by rw [he]
      _ = T * A := by abel
  have htail (n : ℕ) : A - (∑ j ∈ Finset.range n, T ^ j) = T ^ n * A := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ih, pow_succ T n, mul_assoc,
        ← hshift, mul_sub, mul_one]
  refine ⟨A, hA, fun n => ⟨?_, ?_⟩⟩
  · rw [hgeom]
    exact hops n
  · rw [htail]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hops n) (norm_nonneg A))



end Problem
