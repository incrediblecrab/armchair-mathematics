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

open scoped BigOperators

namespace MildCertificate

section Slab
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def increment (B : X →L[ℝ] X →L[ℝ] Y) (w x : X) : Y :=
  B (w + x) x + B x w

private theorem bilinear_cap (B : X →L[ℝ] X →L[ℝ] Y) {K U V : ℝ}
    (hB : ‖B‖ ≤ K) {a b : X} (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ V) :
    ‖B a b‖ ≤ K * U * V := by
  have hK := (norm_nonneg B).trans hB
  exact ((B a).le_opNorm b).trans
    (mul_le_mul ((B.le_opNorm a).trans (mul_le_mul hB ha (norm_nonneg a) hK))
      hb (norm_nonneg b) (mul_nonneg hK ((norm_nonneg a).trans ha)))

theorem increment_bound (B : X →L[ℝ] X →L[ℝ] Y) {K W R : ℝ}
    (hB : ‖B‖ ≤ K) {w x : X} (hw : ‖w‖ ≤ W) (hx : ‖x‖ ≤ R) :
    ‖increment B w x‖ ≤ K * (2 * W * R + R^2) := calc
  _ ≤ ‖B (w + x) x‖ + ‖B x w‖ := norm_add_le _ _
  _ ≤ K * (W + R) * R + K * R * W :=
    add_le_add (bilinear_cap B hB ((norm_add_le _ _).trans (add_le_add hw hx)) hx)
      (bilinear_cap B hB hx hw)
  _ = _ := by ring

theorem increment_lipschitz (B : X →L[ℝ] X →L[ℝ] Y) {K W R : ℝ}
    (hB : ‖B‖ ≤ K) {w x y : X} (hw : ‖w‖ ≤ W) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖increment B w x - increment B w y‖ ≤ 2 * K * (W + R) * ‖x - y‖ := by
  have he : increment B w x - increment B w y =
      B (w + x) (x - y) + B (x - y) (w + y) := by
    simp only [increment, map_add, map_sub, add_apply, sub_apply]
    abel
  rw [he]
  calc
    _ ≤ ‖B (w + x) (x - y)‖ + ‖B (x - y) (w + y)‖ := norm_add_le _ _
    _ ≤ K * (W + R) * ‖x - y‖ + K * ‖x - y‖ * (W + R) :=
      add_le_add (bilinear_cap B hB ((norm_add_le _ _).trans (add_le_add hw hx)) le_rfl)
        (bilinear_cap B hB le_rfl ((norm_add_le _ _).trans (add_le_add hw hy)))
    _ = _ := by ring

private theorem slab_solve [CompleteSpace X] (B : X →L[ℝ] X →L[ℝ] X)
    (w h : X) {K W R : ℝ} (hB : ‖B‖ ≤ K) (hw : ‖w‖ ≤ W) (hR : 0 ≤ R)
    (hb : ‖h‖ + K * (2 * W * R + R^2) ≤ R) (hc : 2 * K * (W + R) < 1) :
    ∃ x : X, ‖x‖ ≤ R ∧ x = h + increment B w x := by
  let S := ↥(Metric.closedBall (0 : X) R)
  letI : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  letI : Nonempty S := ⟨⟨0, by simpa [Metric.mem_closedBall] using hR⟩⟩
  have bound (x : S) : ‖(x : X)‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using x.2
  let T (x : S) : S := ⟨h + increment B w (x : X), by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans
      ((add_le_add le_rfl (increment_bound B hB hw (bound x))).trans hb)⟩
  let c : NNReal := ⟨2 * K * (W + R), by
    have := (norm_nonneg B).trans hB
    have := (norm_nonneg w).trans hw
    positivity⟩
  have hT : ContractingWith c T := by
    refine ⟨(show 2 * K * (W + R) < (1 : ℝ) from hc), ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (h + increment B w (x : X)) (h + increment B w (y : X)) ≤
      (2 * K * (W + R)) * dist (x : X) (y : X)
    have cancel (a b : X) : h + a - (h + b) = a - b := by abel
    simpa only [dist_eq_norm, cancel] using
      (increment_lipschitz B hB hw (bound x) (bound y))
  let a := ContractingWith.fixedPoint T hT
  have ha : T a = a := hT.fixedPoint_isFixedPt
  exact ⟨(a : X), bound a, (congrArg (fun z : S => (z : X)) ha).symm⟩

end Slab

section Causal
variable {X : ℕ → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]

def past (B : ∀ j i, X i →L[ℝ] X i →L[ℝ] X j) (w e : ∀ j, X j) (j : ℕ) : X j :=
  ∑ i ∈ Finset.range j, increment (B j i) (w i) (e i)

theorem causal_certificate [∀ i, CompleteSpace (X i)]
    (B : ∀ j i, X i →L[ℝ] X i →L[ℝ] X j) (d w : ∀ j, X j)
    (N : ℕ) (K : ℝ) (W R : ℕ → ℝ)
    (hB : ∀ j < N, ∀ i ≤ j, ‖B j i‖ ≤ K)
    (hw : ∀ i < N, ‖w i‖ ≤ W i) (hr : ∀ i < N, 0 ≤ R i)
    (hb : ∀ j < N, ‖d j‖ + ∑ i ∈ Finset.range (j+1),
      K * (2 * W i * R i + (R i)^2) ≤ R j)
    (hc : ∀ j < N, 2 * K * (W j + R j) < 1) :
    ∃ e : ∀ j, X j, ∀ j < N, ‖e j‖ ≤ R j ∧
      e j = (d j + past B w e j) + increment (B j j) (w j) (e j) := by
  classical
  suffices H : ∀ n ≤ N, ∃ e : ∀ j, X j, ∀ j < n, ‖e j‖ ≤ R j ∧
      e j = (d j + past B w e j) + increment (B j j) (w j) (e j) from H N le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨0, fun j hj => by omega⟩
  | succ n ih =>
    intro hn'
    have hn : n < N := hn'
    obtain ⟨e, he⟩ := ih hn.le
    have hsum : ‖past B w e n‖ ≤ ∑ i ∈ Finset.range n, K * (2 * W i * R i + (R i)^2) := by
      unfold past
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      have hin := Finset.mem_range.mp hi
      exact increment_bound _ (hB n hn i hin.le) (hw i (hin.trans hn)) (he i hin).1
    have hbn := hb n hn
    rw [Finset.sum_range_succ, ← add_assoc] at hbn
    obtain ⟨z, hz, heq⟩ := slab_solve (B n n) (w n) (d n + past B w e n)
      (hB n hn n le_rfl) (hw n hn) (hr n hn)
      ((add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hsum)) le_rfl).trans hbn)
      (hc n hn)
    let e' := Function.update e n z
    have hsame (i : ℕ) (hi : i < n) : e' i = e i :=
      Function.update_of_ne hi.ne _ _
    have hhistory (j : ℕ) (hj : j ≤ n) : past B w e' j = past B w e j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hsame i (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)]
    have hnew : e' n = z := Function.update_self _ _ _
    refine ⟨e', fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | hejn
    · rw [hsame j hlt, hhistory j hlt.le]
      exact he j hlt
    · subst j
      rw [hnew, hhistory n le_rfl]
      exact ⟨hz, heq⟩

theorem dyadic_certificate [∀ i, CompleteSpace (X i)]
    (B : ∀ j i, X i →L[ℝ] X i →L[ℝ] X j) (d w : ∀ j, X j)
    (N : ℕ) (K δ : ℝ) (W : ℕ → ℝ)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hB : ∀ j < N, ∀ i ≤ j, ‖B j i‖ ≤ K)
    (hw : ∀ i < N, ‖w i‖ ≤ W i) (hW : ∀ i < N, K * W i ≤ 1/8)
    (hd : ∀ i < N, ‖d i‖ ≤ δ) (hcap : K * (δ * 2^N) ≤ 1/8) :
    ∃ e : ∀ j, X j, ∀ j < N, ‖e j‖ ≤ δ * 2^(j+1) ∧
      e j = (d j + past B w e j) + increment (B j j) (w j) (e j) := by
  let R (i : ℕ) : ℝ := δ * 2^(i+1)
  have hr (i : ℕ) : 0 ≤ R i := by dsimp [R]; positivity
  have hKR (i : ℕ) (hi : i < N) : K * R i ≤ 1/8 := by
    apply le_trans _ hcap
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) hδ) hK
  have hterm (i : ℕ) (hi : i < N) :
      K * (2 * W i * R i + (R i)^2) ≤ δ * 2^i := calc
    _ = (2 * (K * W i) + K * R i) * R i := by ring
    _ ≤ (1/2 : ℝ) * R i := by
      apply mul_le_mul_of_nonneg_right _ (hr i)
      linarith only [hW i hi, hKR i hi]
    _ = _ := by simp only [R, pow_succ]; ring
  have hsum (n : ℕ) : δ + ∑ i ∈ Finset.range n, δ * 2^i = δ * 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]; ring
  apply causal_certificate B d w N K W R hB hw (fun i _ => hr i)
  · intro j hj
    calc
      _ ≤ δ + ∑ i ∈ Finset.range (j+1), δ * 2^i :=
        add_le_add (hd j hj) (Finset.sum_le_sum fun i hi =>
          hterm i (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj))
      _ = R j := hsum (j+1)
  · intro j hj
    nlinarith only [hW j hj, hKR j hj]

end Causal
end MildCertificate



end Problem
