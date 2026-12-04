```lean
open Filter Topology

theorem cube_defect_estimate {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : H →L[ℂ] H) (hS : ‖S‖ ≤ 3) (z : H) :
    ‖z‖ ≤ 13 * ‖z - S z‖ + ‖S ^ 3‖ * ‖z‖ := by
  let w := z - S z
  have he : z = w + S w + S (S w) + (S ^ 3) z := by
    change z = (z - S z) + S (z - S z) + S (S (z - S z)) + S (S (S z))
    simp only [map_sub]
    abel
  have hb (v : H) : ‖S v‖ ≤ 3 * ‖v‖ :=
    (S.le_opNorm v).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg v))
  calc
    ‖z‖ = ‖w + S w + S (S w) + (S ^ 3) z‖ := congrArg norm he
    _ ≤ 13 * ‖w‖ + ‖S ^ 3‖ * ‖z‖ := by
      linarith [norm_add_le w (S w), norm_add_le (w + S w) (S (S w)),
        norm_add_le (w + S w + S (S w)) ((S ^ 3) z), hb w, hb (S w),
        (S ^ 3).le_opNorm z]

theorem cube_collapse_commuter_bound_of_defect_limit
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : ℕ → H →L[ℂ] H) (B K : H →L[ℂ] H)
    (hb : ∀ n, ‖S n‖ ≤ 3)
    (hc : Tendsto (fun n => ‖S n ^ 3‖) atTop (𝓝 0))
    (hcomm : ∀ n, Commute B (S n))
    (hK : ∀ x : H, Tendsto (fun n => ‖K (x - S n x)‖) atTop (𝓝 0)) :
    ‖B‖ ≤ 52 * ‖B - K‖ := by
  apply B.opNorm_le_bound (by positivity)
  intro x
  have h (n : ℕ) :
      ‖B x‖ ≤ 52 * ‖B - K‖ * ‖x‖ + 13 * ‖K (x - S n x)‖ +
        ‖S n ^ 3‖ * ‖B x‖ := by
    let u := x - S n x
    have hu : ‖u‖ ≤ 4 * ‖x‖ := by
      dsimp [u]
      linarith [norm_sub_le x (S n x), ((S n).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg x))]
    have he : B x - S n (B x) = B u := by
      have hh : B (S n x) = S n (B x) :=
        congrArg (fun A : H →L[ℂ] H => A x) (hcomm n).eq
      simp only [u, map_sub, hh]
    have hsplit : B u = (B - K) u + K u := by simp
    have hv : ‖B u‖ ≤ ‖B - K‖ * (4 * ‖x‖) + ‖K u‖ := by
      calc
        ‖B u‖ = ‖(B - K) u + K u‖ := congrArg norm hsplit
        _ ≤ ‖(B - K) u‖ + ‖K u‖ := norm_add_le _ _
        _ ≤ _ := add_le_add_right (((B - K).le_opNorm u).trans
          (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) _
    have hz := cube_defect_estimate (S n) (hb n) (B x)
    rw [he] at hz
    change ‖B x‖ ≤ 52 * ‖B - K‖ * ‖x‖ + 13 * ‖K u‖ + ‖S n ^ 3‖ * ‖B x‖
    linarith
  have hlim := ((tendsto_const_nhds
    (x := 52 * ‖B - K‖ * ‖x‖)).add ((hK x).const_mul 13)).add
      (hc.mul_const ‖B x‖)
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds hlim h

#check IsCompactOperator
#check IsCompactOperator.image_closedBall_subset_compact
#check IsCompact.tendsto_subseq
#check tendsto_of_subseq_tendsto
```
