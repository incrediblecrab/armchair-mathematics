```lean
theorem dyadic_cpow_step (s : ℂ) (hs : -1 ≤ s.re)
    {X x : ℝ} (hX : 0 < X) (hx : X ≤ x) :
    ‖(x : ℂ) ^ (-s) - ((x : ℂ) + 1) ^ (-s)‖ ≤
      ‖s‖ * X ^ (-s.re - 1) := by
  let f (t : ℝ) := (t : ℂ) ^ (-s)
  let g (t : ℝ) := (-s) * (t : ℂ) ^ (-s - 1)
  have hd (t : ℝ) (ht : t ∈ Set.Ici X) :
      HasDerivWithinAt f (g t) (Set.Ici X) t := by
    have ht0 : 0 < t := hX.trans_le ht
    have hsl : (t : ℂ) ∈ Complex.slitPlane := Or.inl ht0
    have hc : HasDerivAt (fun z : ℂ => z ^ (-s)) (g t) (t : ℂ) := by
      simpa only [g, id_eq, mul_one] using
        ((hasDerivAt_id (t : ℂ)).cpow_const (c := -s) hsl)
    exact hc.comp_ofReal.hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Set.Ici X) : ‖g t‖ ≤ ‖s‖ * X ^ (-s.re - 1) := by
    have ht0 : 0 < t := hX.trans_le ht
    simp only [g, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hX ht (by linarith))
      (norm_nonneg _)
  have hconv : Convex ℝ (Set.Ici X) := by first | exact convex_Ici .. | exact?
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show x + 1 ∈ Set.Ici X from by change X ≤ x + 1; linarith)
    (show x ∈ Set.Ici X from hx)
  rw [show x - (x + 1) = -(1 : ℝ) by ring, norm_neg, norm_one, mul_one] at h
  simpa only [f, Complex.ofReal_add, Complex.ofReal_one] using h

theorem dyadic_cpow_block (m : ℕ → ℝ) (s : ℂ) (hs : -1 ≤ s.re)
    (X : ℕ) (hX : 0 < X) :
    (∑ n ∈ Finset.Ico X (2 * X),
      ‖(m n : ℂ) * ((n : ℂ) ^ (-s) - ((n : ℂ) + 1) ^ (-s))‖) ≤
      ‖s‖ * (X : ℝ) ^ (-s.re - 1) *
        Real.sqrt ((X : ℝ) * ∑ n ∈ Finset.Ico X (2 * X), m n ^ 2) := by
  let S := Finset.Ico X (2 * X)
  let A := ‖s‖ * (X : ℝ) ^ (-s.re - 1)
  have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
  have hA : 0 ≤ A := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hX'.le _)
  have hcard : S.card = X := by
    change (Finset.Ico X (2 * X)).card = X
    rw [Nat.card_Ico]
    omega
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun n => |m n|)
  have hsq : (∑ n ∈ S, |m n|) ^ 2 ≤ (X : ℝ) * ∑ n ∈ S, m n ^ 2 := by
    simpa [hcard, sq_abs] using hcs
  change (∑ n ∈ S, _) ≤ A * Real.sqrt ((X : ℝ) * ∑ n ∈ S, m n ^ 2)
  calc
    _ ≤ ∑ n ∈ S, A * |m n| := by
      apply Finset.sum_le_sum
      intro n hn
      have hxn : X ≤ n := (Finset.mem_Ico.mp hn).1
      have hstep := dyadic_cpow_step s hs hX' (show (X : ℝ) ≤ n by exact_mod_cast hxn)
      calc
        _ = |m n| * ‖(n : ℂ) ^ (-s) - ((n : ℂ) + 1) ^ (-s)‖ := by
          simp [norm_mul, Real.norm_eq_abs]
        _ ≤ |m n| * A := mul_le_mul_of_nonneg_left hstep (abs_nonneg _)
        _ = _ := mul_comm _ _
    _ = A * ∑ n ∈ S, |m n| := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) hA
```
