```lean
open MeasureTheory Filter
open scoped Topology

namespace BalancedMoment

private abbrev X := EuclideanSpace ℝ (Fin 3)

noncomputable def dot (a x : X) : ℝ := ∑ i, a i * x i

private theorem dot_cont (a : X) : Continuous (dot a) := by
  have h (i : Fin 3) : Continuous (fun x : X => a i * x i) :=
    continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous
  simpa only [dot, Fin.sum_univ_three] using ((h 0).add (h 1)).add (h 2)

private theorem dot_smul (t : ℝ) (a x : X) : dot (t • a) x = t * dot a x := by
  simp [dot, Fin.sum_univ_three, smul_eq_mul] <;> ring

private theorem zero_mean_of_cos_tests {g l : X → ℝ}
    (hg : Continuous g) (hi : Integrable g) (hl : Continuous l)
    (htest : ∀ t : ℝ, 0 < t → (∫ x, g x * Real.cos (t * l x)) = 0) :
    (∫ x, g x) = 0 := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F (n : ℕ) (x : X) := g x * Real.cos (r n * l x)
  have hc (n : ℕ) : Continuous (F n) :=
    hg.mul (Real.continuous_cos.comp (continuous_const.mul hl))
  have hb (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ ≤ ‖g x‖ :=
    Filter.Eventually.of_forall fun x => by
      change ‖g x * Real.cos (r n * l x)‖ ≤ ‖g x‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (show |Real.cos _| ≤ 1 from
        abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  have hp (x : X) : Tendsto (fun n => F n x) atTop (𝓝 (g x)) := by
    have h₀ : Tendsto (fun n => r n * l x) atTop (𝓝 0) := by
      simpa only [zero_mul] using hr.mul (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => l x) atTop (𝓝 (l x)))
    have h₁ := (Real.continuous_cos.tendsto 0).comp h₀
    simpa only [F, Function.comp_def, Real.cos_zero, mul_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x))).mul h₁
  have hlim : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (∫ x, g x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖) <;> first
      | exact hi.norm
      | exact fun n => (hc n).aestronglyMeasurable
      | exact hb
      | exact Filter.Eventually.of_forall hp
  have heq : (fun n => ∫ x, F n x) = fun _ : ℕ => (0 : ℝ) :=
    funext fun n => htest (r n) (by dsimp [r]; positivity)
  rw [heq] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

-- The real Fourier symbol of ΔQ = -∂ᵢ∂ⱼ(UᵢUⱼ), obtained by testing
-- against cos(ξ·x). At ξ = 0 the symbol itself says only 0 = 0.
def PressureSymbol (Q : X → ℝ) (U : X → X) : Prop :=
  ∀ ξ : X, (∫ x, (‖ξ‖^2 * Q x + (dot ξ (U x))^2) * Real.cos (dot ξ x)) = 0

theorem directional_pressure_moment {Q : X → ℝ} {U : X → X}
    (hq : Continuous Q) (hu : Continuous U) (hi : Integrable Q)
    (hs : PressureSymbol Q U) (a : X)
    (ha : Integrable (fun x => (dot a (U x))^2)) :
    ‖a‖^2 * (∫ x, Q x) + (∫ x, (dot a (U x))^2) = 0 := by
  let G := fun x => ‖a‖^2 * Q x + (dot a (U x))^2
  have hgc : Continuous G :=
    (continuous_const.mul hq).add (((dot_cont a).comp hu).pow 2)
  have hgi : Integrable G := (hi.const_mul _).add ha
  have ht (t : ℝ) (ht : 0 < t) :
      (∫ x, G x * Real.cos (t * dot a x)) = 0 := by
    have he (x : X) :
        (‖t • a‖^2 * Q x + (dot (t • a) (U x))^2) * Real.cos (dot (t • a) x) =
          t^2 * (G x * Real.cos (t * dot a x)) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht, dot_smul, G]
      ring
    have hh := hs (t • a)
    simp_rw [he] at hh
    rw [integral_const_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ ht.ne')
  have hz := zero_mean_of_cos_tests hgc hgi (dot_cont a) ht
  change (∫ x, ‖a‖^2 * Q x + (dot a (U x))^2) = 0 at hz
  rwa [integral_add (hi.const_mul _) ha, integral_const_mul] at hz

private theorem dot_single (i : Fin 3) (z : X) : dot (EuclideanSpace.single i 1) z = z i := by
  fin_cases i <;> simp [dot, Fin.sum_univ_three, EuclideanSpace.single_apply]

private theorem norm_single (i : Fin 3) : ‖(EuclideanSpace.single i (1 : ℝ) : X)‖ = 1 := by
  fin_cases i <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, EuclideanSpace.single_apply]

private theorem energy_expand (z : X) : ‖z‖^2 = (z 0)^2 + (z 1)^2 + (z 2)^2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

theorem pressure_trace_moment {Q : X → ℝ} {U : X → X}
    (hq : Continuous Q) (hu : Continuous U) (hi : Integrable Q)
    (hU : ∀ i : Fin 3, Integrable (fun x => ((U x) i)^2))
    (hs : PressureSymbol Q U) : (∫ x, Q x) = -(∫ x, ‖U x‖^2) / 3 := by
  have h (i : Fin 3) : (∫ x, Q x) + (∫ x, ((U x) i)^2) = 0 := by
    have hd := directional_pressure_moment hq hu hi hs (EuclideanSpace.single i 1)
      (by simpa only [dot_single] using hU i)
    simpa only [norm_single, one_pow, one_mul, dot_single] using hd
  simp_rw [energy_expand]
  rw [integral_add ((hU 0).add (hU 1)) (hU 2), integral_add (hU 0) (hU 1)]
  linarith [h 0, h 1, h 2]

end BalancedMoment
```
