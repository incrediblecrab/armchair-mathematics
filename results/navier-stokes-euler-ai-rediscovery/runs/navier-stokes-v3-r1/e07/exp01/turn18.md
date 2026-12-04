```lean
open MeasureTheory Filter Set
open scoped BigOperators Topology

private theorem dyadic_cube_step {a z y B X Y : ℝ}
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hy : 0 ≤ y) (hB : 0 ≤ B)
    (he : z^2 ≤ a^2 + y^2/2)
    (hf : X ≤ Y + (3/2 : ℝ)*B*a*(z^2 + y^2/2)) :
    X + 3*B*z^3 ≤ Y + 3*B*y^3 + 6*B*a^3 := by
  have young (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      3*u*v^2 ≤ u^3 + 2*v^3 := by
    nlinarith only [mul_nonneg (show 0 ≤ u+2*v by linarith) (sq_nonneg (u-v))]
  have h₁ : 3*z^3 ≤ 4*a^3 + 2*y^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left he hz, young z a hz ha, young z y hz hy]
  have h₂ : (3/2 : ℝ)*a*(z^2 + y^2/2) ≤ 2*a^3 + y^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left he ha, young a y ha hy]
  linarith only [hf, mul_le_mul_of_nonneg_left h₁ hB, mul_le_mul_of_nonneg_left h₂ hB]

theorem finite_shell_L3 {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    {μ : Measure α} (n : ℕ) (w : ℕ → α → V) (q a : ℕ → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hq : ∀ i ≤ n, 0 ≤ q i) (ha : ∀ i < n, 0 ≤ a i)
    (hd : ∀ i < n, q (i+1) = 2*q i) (hend : ∀ x, w n x = 0)
    (h₂ : ∀ i ≤ n, Integrable (fun x => ‖w i x‖^2) μ)
    (h₃ : ∀ i ≤ n, Integrable (fun x => ‖w i x‖^3) μ)
    (hbern : ∀ i < n, ∀ᵐ x ∂μ, ‖w i x - w (i+1) x‖ ≤ B*q i*a i)
    (horth : ∀ i < n, q i * (∫ x, ‖w i x‖^2 ∂μ) ≤
      a i^2 + q i * (∫ x, ‖w (i+1) x‖^2 ∂μ)) :
    (∫ x, ‖w 0 x‖^3 ∂μ) ≤ 6*B * ∑ i ∈ Finset.range n, a i^3 := by
  let E (i : ℕ) := ∫ x, ‖w i x‖^2 ∂μ
  let F (i : ℕ) := ∫ x, ‖w i x‖^3 ∂μ
  let z (i : ℕ) := Real.sqrt (q i * E i)
  have hz (i : ℕ) : 0 ≤ z i := Real.sqrt_nonneg _
  have hs (i : ℕ) (hi : i ≤ n) : z i ^ 2 = q i * E i :=
    Real.sq_sqrt (mul_nonneg (hq i hi) (integral_nonneg fun x => sq_nonneg _))
  have step (i : ℕ) (hi : i < n) :
      F i + 3*B*z i^3 ≤ F (i+1) + 3*B*z (i+1)^3 + 6*B*a i^3 := by
    have hj : i+1 ≤ n := hi
    let H := B*q i*a i
    have hH : 0 ≤ H := mul_nonneg (mul_nonneg hB (hq i hi.le)) (ha i hi)
    have hsum : Integrable (fun x => ‖w i x‖^2 + ‖w (i+1) x‖^2) μ :=
      (h₂ i hi.le).add (h₂ (i+1) hj)
    have hscaled : Integrable
        (fun x => ((3/2 : ℝ)*H) * (‖w i x‖^2 + ‖w (i+1) x‖^2)) μ :=
      hsum.const_mul _
    have inc : F i ≤ F (i+1) + ((3/2 : ℝ)*H)*(E i + E (i+1)) := calc
      _ ≤ ∫ x, ‖w (i+1) x‖^3 + ((3/2 : ℝ)*H)*(‖w i x‖^2 + ‖w (i+1) x‖^2) ∂μ := by
        apply integral_mono_ae (h₃ i hi.le) ((h₃ (i+1) hj).add hscaled)
        filter_upwards [hbern i hi] with x hx
        have hxy := (norm_sub_norm_le (w i x) (w (i+1) x)).trans hx
        have hquad : 0 ≤ ‖w i x‖^2 + ‖w i x‖*‖w (i+1) x‖ + ‖w (i+1) x‖^2 := by positivity
        nlinarith only [mul_le_mul_of_nonneg_right hxy hquad,
          mul_nonneg hH (sq_nonneg (‖w i x‖ - ‖w (i+1) x‖))]
      _ = _ := by
        rw [integral_add (h₃ (i+1) hj) hscaled, integral_const_mul,
          integral_add (h₂ i hi.le) (h₂ (i+1) hj)]
    apply dyadic_cube_step (ha i hi) (hz i) (hz (i+1)) hB
    · rw [hs i hi.le, hs (i+1) hj, hd i hi]
      have he : q i * E i ≤ a i^2 + q i * E (i+1) := horth i hi
      linarith only [he]
    · rw [hs i hi.le, hs (i+1) hj, hd i hi]
      unfold H at inc
      convert inc using 1 <;> ring
  have partial_bound (k : ℕ) (hk : k ≤ n) :
      F 0 + 3*B*z 0^3 ≤ F k + 3*B*z k^3 + 6*B * ∑ i ∈ Finset.range k, a i^3 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih (by omega), step k (by omega)]
  have ht := partial_bound n le_rfl
  have hFn : F n = 0 := by simp [F, hend]
  have hzn : z n = 0 := by simp [z, E, hend]
  rw [hFn, hzn] at ht
  change F 0 ≤ _
  linarith only [ht, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hB)
    (pow_nonneg (hz 0) 3)]

theorem late_high_shells_of_sequential_endpoint
    {T A B : ℝ} (mass : ℝ → ℝ) (partialCost : ℝ → ℕ → ℝ) {Continues : Prop}
    (hembed : ∀ᶠ t in 𝓝[<] T, ∀ K : ℝ, (∀ j, partialCost t j ≤ K) →
      mass t ≤ A + B*K)
    (hendpoint : ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝[<] T) →
      ∀ M : ℝ, (∀ n, mass (t n) ≤ M) → Continues)
    (hbreak : ¬ Continues) (K : ℝ) :
    ∀ᶠ t in 𝓝[<] T, ∃ j, K < partialCost t j := by
  by_contra hfail
  let lo (n : ℕ) := T - 1 / ((n : ℝ) + 1)
  have one (n : ℕ) : ∃ t : ℝ, lo n < t ∧ t < T ∧ mass t ≤ A+B*K := by
    by_contra hnone
    apply hfail
    have hlt : lo n < T := sub_lt_self _ (by positivity)
    have hleft : Ioi (lo n) ∈ 𝓝[<] T := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)
    filter_upwards [hleft, self_mem_nhdsWithin, hembed] with t h₁ h₂ he
    by_contra! hsmall
    exact hnone ⟨t, h₁, h₂, he K hsmall⟩
  choose t ht using one
  have hlo : Tendsto lo atTop (𝓝 T) := by
    simpa only [lo, sub_zero] using
      (tendsto_const_nhds (x := T)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim : Tendsto t atTop (𝓝 T) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun n => (ht n).1.le) (fun n => (ht n).2.1.le)
  exact hbreak (hendpoint t (tendsto_nhdsWithin_iff.mpr
    ⟨hlim, Eventually.of_forall fun n => (ht n).2.1⟩) (A+B*K) (fun n => (ht n).2.2))
```
