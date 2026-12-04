```lean
open Filter Topology

-- Even weak recovery by bounded commuting decoders cannot take a
-- vector out of ran T. No compactness of T or closed range is needed.
theorem cut_bounded_decoder_stays_in_range
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (y u : H) (B : ℕ → H →L[ℂ] H) (C : ℝ)
    (hc : ∀ n, Commute T (B n)) (hb : ∀ n, ‖B n‖ ≤ C)
    (hu : ∀ z : H, Tendsto (fun n => inner ℂ z (B n (T y))) atTop
      (𝓝 (inner ℂ z u))) :
    u ∈ Set.range T := by
  let K : Set (WeakDual ℂ H) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (C * ‖y‖)
  let G (f : WeakDual ℂ H) (z : H) := inner ℂ z (T (weakRieszVec f))
  have hK : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual ℂ H) _
  have hG : Continuous G :=
    continuous_pi fun z => continuous_weakRieszVec_coord T z
  have hlim : Tendsto (fun n : ℕ => fun z : H => inner ℂ z (B n (T y))) atTop
      (𝓝 (fun z : H => inner ℂ z u)) := tendsto_pi_nhds.mpr hu
  have hmem (n : ℕ) : (fun z : H => inner ℂ z (B n (T y))) ∈ G '' K := by
    let f := StrongDual.toWeakDual ((InnerProductSpace.toDual ℂ H) (B n y))
    refine ⟨f, ?_, ?_⟩
    · change dist ((InnerProductSpace.toDual ℂ H) (B n y)) 0 ≤ C * ‖y‖
      simpa using ((B n).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg y))
    · have hfy : weakRieszVec f = B n y := (InnerProductSpace.toDual ℂ H).symm_apply_apply _
      have he := congrArg (fun L : H →L[ℂ] H => L y) (hc n).eq
      change T (B n y) = B n (T y) at he
      funext z
      simp only [G, hfy, he]
  obtain ⟨f, _, hf⟩ := (hK.image hG).isClosed.mem_of_tendsto hlim
    (Eventually.of_forall hmem)
  refine ⟨weakRieszVec f, sub_eq_zero.mp ?_⟩
  let v := T (weakRieszVec f) - u
  have hv : inner ℂ v (T (weakRieszVec f)) = inner ℂ v u := congrFun hf v
  have hz : inner ℂ v v = 0 := by
    change inner ℂ v (T (weakRieszVec f) - u) = 0
    rw [inner_sub_right, hv, sub_self]
  simpa [v] using hz

-- At d = 3^m use k = d-1, b = |β_m| and a = 2^(-d).
-- For a product with zeroth head slice of norm ≥ δ this is a
-- quantitative obstruction, including for single approximate decoders.
theorem cut_decoder_cost
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T S : H →L[ℂ] H) (hc : Commute T S) (u y : H)
    (k : ℕ) (b a δ : ℝ) (hb : 0 < b)
    (hhead : b * δ ≤ ‖(T ^ k) u‖)
    (hk : ‖T ^ k‖ ≤ b) (hs : ‖T ^ (k + 1)‖ ≤ b * a) :
    δ ≤ ‖u - S (T y)‖ + a * ‖S‖ * ‖y‖ := by
  have he : (T ^ k) (S (T y)) = S ((T ^ (k + 1)) y) := by
    rw [pow_succ T, mul_apply_eq_comp]
    exact congrArg (fun L : H →L[ℂ] H => L (T y)) (hc.pow_left k).eq
  have split : (T ^ k) u = (T ^ k) (u - S (T y)) + S ((T ^ (k + 1)) y) := by
    rw [map_sub, he, sub_add_cancel]
  apply (mul_le_mul_iff_right₀ hb).mp
  calc
    b * δ ≤ ‖(T ^ k) u‖ := hhead
    _ ≤ ‖(T ^ k) (u - S (T y))‖ + ‖S ((T ^ (k + 1)) y)‖ := by
      conv_lhs => rw [split]
      exact norm_add_le _ _
    _ ≤ b * ‖u - S (T y)‖ + ‖S‖ * ((b * a) * ‖y‖) :=
      add_le_add (((T ^ k).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hk (norm_nonneg _)))
        ((S.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (((T ^ (k + 1)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hs (norm_nonneg _))) (norm_nonneg _)))
    _ = _ := by ring
```
