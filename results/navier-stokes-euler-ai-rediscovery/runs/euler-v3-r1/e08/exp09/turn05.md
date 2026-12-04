```lean
namespace ShrinkingSwirl

theorem compact_moment_rate {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    {N D : ℝ → ℝ × ℝ → ℝ} (cN : ∀ t, Continuous (N t))
    (cD : Continuous (Function.uncurry D))
    (hd : ∀ t y, y ∈ K → HasDerivAt (fun s => N s y) (D t y) t) (s : ℝ) :
    HasDerivAt (fun t => ∫ y, N t y ∂μ) (∫ y, D s y ∂μ) s := by
  let I := Icc (s - 1) (s + 1)
  have hn : I ∈ nhds s := Icc_mem_nhds (by dsimp [I]; linarith) (by linarith)
  have hI : IsCompact I := isCompact_Icc
  obtain ⟨B,hB⟩ := ((hI.prod hK).image cD.norm).bddAbove
  obtain ⟨C,hC⟩ := (hK.image (cN s).norm).bddAbove
  have iN : Integrable (N s) μ := (integrable_const C).mono' (cN s).aestronglyMeasurable
    (hμ.mono (fun y hy => hC ⟨y,hy,rfl⟩))
  have cd : Continuous (D s) := cD.comp (continuous_const.prodMk continuous_id)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := N) (F' := D) (bound := fun _ => B) hn
    (Filter.Eventually.of_forall (fun t => (cN t).aestronglyMeasurable)) iN
    cd.aestronglyMeasurable ?_ (integrable_const B) ?_).2
  · exact hμ.mono (fun y hy t ht => hB ⟨(t,y), ⟨ht,hy⟩, rfl⟩)
  · exact hμ.mono (fun y hy t _ => hd t y hy)

-- For a separable cutoff, the swirl part paid by the cap is an average.
-- Subtracting it leaves exactly the equator-to-cap contrast.
theorem cap_contrast {η dη U : ℝ → ℝ} {H A : ℝ}
    (hη : ∀ z ∈ uIcc 0 H, HasDerivAt η (dη z) z)
    (iη : IntervalIntegrable dη volume 0 H)
    (iU : IntervalIntegrable (fun z => (-dη z) * U z) volume 0 H)
    (h0 : η 0 = 1) (hH : η H = 0) :
    A - (∫ z in 0..H, (-dη z) * U z) =
      ∫ z in 0..H, (-dη z) * (A - U z) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hη iη
  rw [hH, h0, zero_sub] at he
  calc
    _ = (∫ z in 0..H, (-dη z) * A) - ∫ z in 0..H, (-dη z) * U z := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, he]
      ring
    _ = ∫ z in 0..H, ((-dη z) * A - (-dη z) * U z) :=
      (intervalIntegral.integral_sub (iη.neg.mul_const A) iU).symm
    _ = _ := intervalIntegral.integral_congr (fun z _ => (mul_sub _ _ _).symm)

end ShrinkingSwirl
```
