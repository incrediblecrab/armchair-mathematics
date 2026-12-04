```lean
/-- A constraint on invariant projections in a finite weighted-shift tower.
Use an edge for each no-carry transport on which a normalized power takes
the source vector exactly to the target. `B i` measures loss on the other
fibers. Both projection mismatch and fiber leakage must be paid for by
the positive outdegree imbalance; there is no factor counting path lengths. -/
theorem invariant_projection_tower_leakage
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (M : Submodule ℂ H) (hM : ∀ x ∈ M, T x ∈ M)
    {d l : ℕ} (s t : Fin l → Fin d) (n : Fin l → ℕ) (c : Fin l → ℂ)
    (B : Fin l → H →L[ℂ] H)
    (hbudget : ∀ i (z : H), ‖(c i • T ^ (n i)) z‖ ^ 2 + ‖B i z‖ ^ 2 ≤ ‖z‖ ^ 2)
    (e p : Fin d → H) (he : ∀ v, ‖e v‖ ≤ 1)
    (hmove : ∀ i, (c i • T ^ (n i)) (e (s i)) = e (t i))
    (hp : ∀ v, p v ∈ M) (hq : ∀ v, e v - p v ∈ Mᗮ) :
    ∑ i, (‖p (t i) - (c i • T ^ (n i)) (p (s i))‖ ^ 2 +
      ‖B i (e (s i) - p (s i))‖ ^ 2) ≤
    ∑ v : Fin d, max ((∑ i : Fin l, if s i = v then (1 : ℝ) else 0) -
      (∑ i : Fin l, if t i = v then (1 : ℝ) else 0)) 0 := by
  classical
  let A (i : Fin l) : H →L[ℂ] H := c i • T ^ (n i)
  let q (v : Fin d) := e v - p v
  let cnt (f : Fin l → Fin d) (v : Fin d) : ℝ :=
    ∑ i, if f i = v then 1 else 0
  have pyth {u v : H} (hu : u ∈ M) (hv : v ∈ Mᗮ) :
      ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have hz := (M.mem_orthogonal _).mp hv u hu
    have h : inner ℂ (u + v) (u + v) = inner ℂ u u + inner ℂ v v := by
      simp only [inner_add_left, inner_add_right, hz, inner_eq_zero_symm.mp hz,
        add_zero, zero_add]
    simp only [inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h
  have hqbound (v : Fin d) : ‖q v‖ ^ 2 ≤ 1 := by
    have h := pyth (hp v) (hq v)
    change ‖p v + q v‖ ^ 2 = ‖p v‖ ^ 2 + ‖q v‖ ^ 2 at h
    rw [show p v + q v = e v by dsimp only [q]; abel] at h
    have h₂ := pow_le_pow_left₀ (norm_nonneg (e v)) (he v) 2
    simp only [one_pow] at h₂
    linarith only [h, h₂, sq_nonneg ‖p v‖]
  have hpow (k : ℕ) (x : H) (hx : x ∈ M) : (T ^ k) x ∈ M := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [pow_succ']
      exact hM _ ih
  have hedge (i : Fin l) :
      ‖p (t i) - A i (p (s i))‖ ^ 2 + ‖B i (q (s i))‖ ^ 2 ≤
        ‖q (s i)‖ ^ 2 - ‖q (t i)‖ ^ 2 := by
    have hm : A i (p (s i)) ∈ M := M.smul_mem _ (hpow (n i) _ (hp _))
    have h := pyth (M.sub_mem (hp (t i)) hm) (hq (t i))
    change ‖p (t i) - A i (p (s i)) + q (t i)‖ ^ 2 =
      ‖p (t i) - A i (p (s i))‖ ^ 2 + ‖q (t i)‖ ^ 2 at h
    have hid : p (t i) - A i (p (s i)) + q (t i) = A i (q (s i)) := by
      dsimp only [q]
      rw [map_sub, show A i (e (s i)) = e (t i) from hmove i]
      abel
    rw [hid] at h
    have hb := hbudget i (q (s i))
    change ‖A i (q (s i))‖ ^ 2 + ‖B i (q (s i))‖ ^ 2 ≤ ‖q (s i)‖ ^ 2 at hb
    linarith only [h, hb]
  have regroup (f : Fin l → Fin d) :
      ∑ i, ‖q (f i)‖ ^ 2 = ∑ v, cnt f v * ‖q v‖ ^ 2 := by
    simp only [cnt, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  have hv (v : Fin d) : (cnt s v - cnt t v) * ‖q v‖ ^ 2 ≤
      max (cnt s v - cnt t v) 0 := by
    by_cases h : 0 ≤ cnt s v - cnt t v
    · rw [max_eq_left h]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hqbound v) h
    · rw [max_eq_right (lt_of_not_ge h).le]
      exact mul_nonpos_of_nonpos_of_nonneg (lt_of_not_ge h).le (sq_nonneg _)
  calc
    _ ≤ ∑ i, (‖q (s i)‖ ^ 2 - ‖q (t i)‖ ^ 2) :=
      Finset.sum_le_sum (fun i _ => hedge i)
    _ = ∑ v, (cnt s v - cnt t v) * ‖q v‖ ^ 2 := by
      rw [Finset.sum_sub_distrib, regroup s, regroup t]
      simp only [sub_mul, Finset.sum_sub_distrib]
    _ ≤ _ := Finset.sum_le_sum (fun v _ => hv v)
```
