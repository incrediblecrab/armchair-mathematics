```lean
open MeasureTheory Set Filter
open scoped Topology

local notation "NSX" => EuclideanSpace ℝ (Fin 3)

/-- Every global witness has a strong velocity trace in `L¹` against each fixed
`L²` weight, including at time zero. No continuity of kinetic energy is assumed. -/
theorem NSGlobalSol.weighted_velocity_trace
    {nu : ℝ} {u₀ : NSX → NSX} {f v : NSX → ℝ → NSX} {p : NSX → ℝ → ℝ}
    (H : NSGlobalSol nu u₀ f v p) {t : ℝ} (ht : 0 ≤ t)
    {s : ℕ → ℝ} (hs₀ : ∀ n, 0 ≤ s n) (hs : Tendsto s atTop (𝓝 t))
    {g : NSX → ℝ} (hg : MemLp g 2) :
    Tendsto (fun n => ∫ x : NSX, ‖v x (s n) - v x t‖ * ‖g x‖)
      atTop (𝓝 0) := by
  have sc (r : ℝ) (hr : 0 ≤ r) : Continuous (fun x => v x r) := by
    have hm : MapsTo (fun x : NSX => (x, r)) univ (univ ×ˢ Ici 0) :=
      fun x _ => ⟨mem_univ x, hr⟩
    exact continuousOn_univ.mp (H.velocity_smooth.continuousOn.comp (by fun_prop) hm)
  have point (x : NSX) : Tendsto (fun n => v x (s n)) atTop (𝓝 (v x t)) := by
    have hm : MapsTo (fun r : ℝ => (x, r)) (Ici 0) (univ ×ˢ Ici 0) :=
      fun _ hr => ⟨mem_univ x, hr⟩
    have hc : ContinuousOn (fun r => v x r) (Ici 0) :=
      H.velocity_smooth.continuousOn.comp (by fun_prop) hm
    have h₁ : Tendsto (fun r => v x r) (𝓝[Ici 0] t) (𝓝 (v x t)) :=
      hc.continuousWithinAt ht
    have h₂ : Tendsto s atTop (𝓝[Ici 0] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall hs₀⟩
    exact h₁.comp h₂
  have sqI (r : ℝ) (hr : 0 ≤ r) : Integrable (fun x => ‖v x r‖ ^ 2) := by
    have h := H.square_integrable r hr
    simpa using (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have gw : Integrable (fun x => ‖g x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  obtain ⟨M, hM⟩ := H.bounded_energy
  have hMpos : 0 < M :=
    lt_of_le_of_lt (integral_nonneg (fun x : NSX => sq_nonneg ‖v x t‖)) (hM t ht)
  let U (n : ℕ) (x : NSX) := ‖v x (s n)‖ ^ 2 + ‖v x t‖ ^ 2
  let D (n : ℕ) (x : NSX) := ‖v x (s n) - v x t‖ * ‖g x‖
  have hU₀ (n x) : 0 ≤ U n x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hUi (n) : Integrable (U n) := (sqI _ (hs₀ n)).add (sqI _ ht)
  have hUm (n) : (∫ x, U n x) ≤ 2 * M := by
    dsimp only [U]
    rw [integral_add (sqI _ (hs₀ n)) (sqI _ ht)]
    linarith only [hM (s n) (hs₀ n), hM t ht]
  have hD₀ (n x) : 0 ≤ D n x := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hDm (n) : AEStronglyMeasurable (D n) volume :=
    ((sc _ (hs₀ n)).sub (sc _ ht)).norm.aestronglyMeasurable.mul
      hg.aestronglyMeasurable.norm
  have hDl (x) : Tendsto (fun n => D n x) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => v x t) atTop (𝓝 (v x t)) := tendsto_const_nhds
    have hw : Tendsto (fun _ : ℕ => ‖g x‖) atTop (𝓝 ‖g x‖) := tendsto_const_nhds
    simpa [D] using (((point x).sub hc).norm.mul hw)
  change Tendsto (fun n => ∫ x, D n x) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let a := ε / (4 * M)
  have ha : 0 < a := div_pos hε (by positivity)
  have haM : a * (2 * M) = ε / 2 := by
    dsimp only [a]
    field_simp [hMpos.ne'] <;> ring
  let B (x : NSX) := a⁻¹ * ‖g x‖ ^ 2
  have hB₀ (x) : 0 ≤ B x := mul_nonneg (inv_nonneg.mpr ha.le) (sq_nonneg _)
  have hBi : Integrable B := gw.const_mul _
  have young (r b : ℝ) : 2 * r * b ≤ a * r ^ 2 + a⁻¹ * b ^ 2 := by
    have h : 0 ≤ a * r ^ 2 - 2 * r * b + a⁻¹ * b ^ 2 := calc
      0 ≤ (a * r - b) ^ 2 / a := div_nonneg (sq_nonneg _) ha.le
      _ = _ := by field_simp [ha.ne'] <;> ring
    linarith only [h]
  have hdom (n x) : D n x ≤ a * U n x + B x := calc
    D n x ≤ (‖v x (s n)‖ + ‖v x t‖) * ‖g x‖ :=
      mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ a * U n x + B x := by
      have hp := mul_nonneg ha.le (hU₀ n x)
      dsimp only [U, B] at hp ⊢
      nlinarith only [young ‖v x (s n)‖ ‖g x‖, young ‖v x t‖ ‖g x‖, hp]
  let F (n : ℕ) (x : NSX) := min (D n x) (B x)
  have hF₀ (n x) : 0 ≤ F n x := le_min (hD₀ n x) (hB₀ x)
  have hFm (n) : AEStronglyMeasurable (F n) volume :=
    ((hDm n).aemeasurable.min hBi.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hFb (n x) : ‖F n x‖ ≤ B x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ n x)]
    exact min_le_right _ _
  have hFi (n) : Integrable (F n) :=
    hBi.mono' (hFm n) (Eventually.of_forall (hFb n))
  have hFl (x) : Tendsto (fun n => F n x) atTop (𝓝 0) := by
    have h : Tendsto (fun n => F n x) atTop (𝓝 (min 0 (B x))) :=
      (hDl x).min tendsto_const_nhds
    simpa only [min_eq_left (hB₀ x)] using h
  have hlim : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (∫ _x : NSX, (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence B hFm hBi
      (fun n => Eventually.of_forall (hFb n)) (Eventually.of_forall hFl)
  have hlim₀ : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 0) := by simpa using hlim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim₀) (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have hsmall : (∫ x, F n x) < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hF₀ n))]
      using hN n hn
  have hmaj (x) : D n x ≤ a * U n x + F n x := by
    change D n x ≤ a * U n x + min (D n x) (B x)
    by_cases hx : D n x ≤ B x
    · rw [min_eq_left hx]
      exact le_add_of_nonneg_left (mul_nonneg ha.le (hU₀ n x))
    · rw [min_eq_right (le_of_not_ge hx)]
      exact hdom n x
  have hpay : Integrable (fun x => a * U n x) := (hUi n).const_mul a
  have hsum : Integrable (fun x => a * U n x + F n x) := hpay.add (hFi n)
  have hDi : Integrable (D n) :=
    hsum.mono' (hDm n) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hD₀ n x)]
      exact hmaj x)
  have hle := integral_mono hDi hsum hmaj
  rw [integral_add hpay (hFi n), integral_const_mul] at hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hD₀ n))]
  linarith only [hle, mul_le_mul_of_nonneg_left (hUm n) ha.le, haM, hsmall]
```
