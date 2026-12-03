```lean
open MeasureTheory
open scoped BigOperators

private theorem weilRampProduct_indicator (a b : ℝ) :
    (fun t : ℝ => max 0 (t - a) * max 0 (b - t)) =
      (Set.Ioc a b).indicator (fun t => (t - a) * (b - t)) := by
  funext t
  by_cases h : t ∈ Set.Ioc a b
  · rw [Set.indicator_of_mem h, max_eq_right (sub_nonneg.mpr h.1.le),
      max_eq_right (sub_nonneg.mpr h.2)]
  · rw [Set.indicator_of_notMem h]
    by_cases ha : t ≤ a
    · rw [max_eq_left (sub_nonpos.mpr ha), zero_mul]
    · have hb : b ≤ t := le_of_lt (lt_of_not_ge (fun hbt : t ≤ b =>
          h ⟨lt_of_not_ge ha, hbt⟩))
      rw [max_eq_left (sub_nonpos.mpr hb), mul_zero]

private theorem weilRampProduct_integrable (a b : ℝ) :
    Integrable (fun t : ℝ => max 0 (t - a) * max 0 (b - t)) := by
  rw [weilRampProduct_indicator, integrable_indicator_iff measurableSet_Ioc]
  exact ((show Continuous (fun t : ℝ => (t - a) * (b - t)) by
    fun_prop).intervalIntegrable a b).1

private theorem weilRampProduct_integral (a b : ℝ) :
    (∫ t : ℝ, max 0 (t - a) * max 0 (b - t)) = (max 0 (b - a)) ^ 3 / 6 := by
  rw [weilRampProduct_indicator, integral_indicator measurableSet_Ioc]
  by_cases hab : a ≤ b
  · rw [← intervalIntegral.integral_of_le hab, max_eq_right (sub_nonneg.mpr hab)]
    let F (t : ℝ) := (b - a) * (t - a)^2 / 2 - (t - a)^3 / 3
    have hF (t : ℝ) : HasDerivAt F ((t - a) * (b - t)) t := by
      have h := (hasDerivAt_id t).sub_const a
      convert ((((h.pow 2).const_mul (b - a)).div_const 2).sub
        ((h.pow 3).div_const 3)) using 1 <;>
        (try funext x) <;> (try simp [F, Pi.sub_apply]) <;> ring
    calc
      _ = F b - F a := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hF t) ((show Continuous (fun t : ℝ => (t - a) * (b - t)) by
          fun_prop).intervalIntegrable a b)
      _ = _ := by dsimp [F]; ring
  · have he : Set.Ioc a b = ∅ := by
      ext t
      exact ⟨fun ht => (hab (ht.1.le.trans ht.2)).elim, fun ht => False.elim ht⟩
    simp [he, max_eq_left (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hab)))]

private noncomputable def weilKnot : Fin 3 → ℝ := ![-1/20, 0, 1/20]
private def weilSlope : Fin 3 → ℝ := ![20, -40, 20]

private theorem weilTent_ramps (x : ℝ) :
    max 0 (1 - 20 * |x|) =
      ∑ i : Fin 3, weilSlope i * max 0 (x - weilKnot i) := by
  rcases le_total x 0 with hx | hx
  all_goals
    first | rw [abs_of_nonpos hx] | rw [abs_of_nonneg hx]
    norm_num [Fin.sum_univ_three, weilSlope, weilKnot, max_def] <;>
      split_ifs <;> linarith

set_option maxHeartbeats 2000000 in
theorem weilTent_selfConvolution (u : ℝ) :
    (∫ t : ℝ, max 0 (1 - 20 * |t|) * max 0 (1 - 20 * |u - t|)) =
      ((max 0 (2 - 20 * |u|)) ^ 3 - 4 * (max 0 (1 - 20 * |u|)) ^ 3) / 120 := by
  let f (i j : Fin 3) (t : ℝ) := weilSlope i * weilSlope j *
    (max 0 (t - weilKnot i) * max 0 ((u - weilKnot j) - t))
  have hf (i j : Fin 3) : Integrable (f i j) :=
    (weilRampProduct_integrable (weilKnot i) (u - weilKnot j)).const_mul _
  have hsum (G : Fin 3 → ℝ → ℝ) (hG : ∀ i, Integrable (G i)) :
      (∫ t : ℝ, ∑ i : Fin 3, G i t) = ∑ i : Fin 3, ∫ t : ℝ, G i t := by
    first
    | exact integral_finsetSum _ (fun i _ => hG i)
    | exact integral_finset_sum _ (fun i _ => hG i)
    | simp only [Fin.sum_univ_three]
      rw [integral_add ((hG 0).add (hG 1)) (hG 2), integral_add (hG 0) (hG 1)]
  have hrow (i : Fin 3) : Integrable (fun t : ℝ => ∑ j : Fin 3, f i j t) := by
    simp only [Fin.sum_univ_three]
    first | exact ((hf i 0).add (hf i 1)).add (hf i 2)
          | exact (hf i 0).add ((hf i 1).add (hf i 2))
  have hfval (i j : Fin 3) : (∫ t : ℝ, f i j t) =
      weilSlope i * weilSlope j * ((max 0 (u - weilKnot j - weilKnot i)) ^ 3 / 6) := by
    dsimp only [f]
    rw [integral_const_mul, weilRampProduct_integral]
  calc
    _ = ∫ t : ℝ, ∑ i : Fin 3, ∑ j : Fin 3, f i j t := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      change max 0 (1 - 20 * |t|) * max 0 (1 - 20 * |u - t|) =
        ∑ i : Fin 3, ∑ j : Fin 3, f i j t
      rw [weilTent_ramps t, weilTent_ramps (u - t), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [f]
      rw [show u - t - weilKnot j = u - weilKnot j - t by ring]
      ring
    _ = ∑ i : Fin 3, ∫ t : ℝ, ∑ j : Fin 3, f i j t := hsum _ hrow
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∫ t : ℝ, f i j t :=
      Finset.sum_congr rfl (fun i _ => hsum (f i) (hf i))
    _ = _ := by
      simp only [hfval, Fin.sum_univ_three]
      rcases le_total u 0 with hu | hu
      all_goals
        first | rw [abs_of_nonpos hu] | rw [abs_of_nonneg hu]
        norm_num [weilSlope, weilKnot, max_def]
        repeat' (split <;> try (exfalso; linarith))
        all_goals
          first
          | solve | ring
          | have e : u = 0 := by linarith
            rw [e] <;> norm_num
          | have e : u = 1 / 20 := by linarith
            rw [e] <;> norm_num
          | have e : u = -(1 / 20) := by linarith
            rw [e] <;> norm_num
          | have e : u = 1 / 10 := by linarith
            rw [e] <;> norm_num
          | have e : u = -(1 / 10) := by linarith
            rw [e] <;> norm_num
```
