```lean
open MeasureTheory

private noncomputable def tentPairAnti (p q r s x : ℝ) : ℝ :=
  p*r/3*x^3 + (p*s+q*r)/2*x^2 + q*s*x

private theorem tentPair_integral_affine_on (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (p q r s : ℝ) (hf : ∀ x ∈ Set.Icc a b, f x = (p*x+q)*(r*x+s)) :
    (∫ x in a..b, f x) = tentPairAnti p q r s b - tentPairAnti p q r s a := by
  have hd (x : ℝ) : HasDerivAt (tentPairAnti p q r s) ((p*x+q)*(r*x+s)) x := by
    have h := hasDerivAt_id x
    convert ((((h.pow 3).const_mul (p*r/3)).add
      ((h.pow 2).const_mul ((p*s+q*r)/2))).add (h.const_mul (q*s))) using 1 <;>
      first | rfl | (funext t; dsimp [tentPairAnti]; ring) | (dsimp [tentPairAnti]; ring)
  calc
    _ = ∫ x in a..b, (p*x+q)*(r*x+s) := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact hf x (by simpa only [Set.uIcc_of_le hab] using hx)
    _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((by fun_prop : Continuous (fun x : ℝ => (p*x+q)*(r*x+s))).intervalIntegrable ..)

noncomputable def gramTent (x m : ℝ) : ℝ := max (min (2*m-x/2) (x-m)) 0

private theorem gramTent_rise (x m : ℝ) (hl : m ≤ x) (hu : x ≤ 2*m) :
    gramTent x m = x-m := by
  unfold gramTent
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private theorem gramTent_fall (x m : ℝ) (hl : 2*m ≤ x) (hu : x ≤ 4*m) :
    gramTent x m = 2*m-x/2 := by
  unfold gramTent
  rw [min_eq_left (by linarith), max_eq_left (by linarith)]

-- The whole overlap, including the inner range m ≤ n ≤ 2m.
theorem gramTent_full_overlap {m n : ℝ} (hmn : m ≤ n) (hov : n ≤ 4*m) :
    (∫ x in n..(4*m), gramTent x m * gramTent x n) =
      (4*m-n)^3/12 - 5/4 * (max (2*m-n) 0)^3 := by
  let f (x : ℝ) := gramTent x m * gramTent x n
  change (∫ x in n..(4*m), f x) = _
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    (show Continuous f by dsimp [f, gramTent]; fun_prop).intervalIntegrable ..
  by_cases h : n ≤ 2*m
  · have hA := tentPair_integral_affine_on f h 1 (-m) 1 (-n) (by
      intro x hx
      dsimp only [f]
      rw [gramTent_rise x m (hmn.trans hx.1) hx.2,
        gramTent_rise x n hx.1 (by linarith [hx.2])]
      ring)
    have hB := tentPair_integral_affine_on f (show 2*m ≤ 2*n by linarith)
      (-1/2) (2*m) 1 (-n) (by
        intro x hx
        dsimp only [f]
        rw [gramTent_fall x m hx.1 (by linarith [hx.2]),
          gramTent_rise x n (h.trans hx.1) hx.2]
        ring)
    have hC := tentPair_integral_affine_on f (show 2*n ≤ 4*m by linarith)
      (-1/2) (2*m) (-1/2) (2*n) (by
        intro x hx
        dsimp only [f]
        rw [gramTent_fall x m (by linarith [hx.1]) hx.2,
          gramTent_fall x n hx.1 (by linarith [hx.2])]
        ring)
    calc
      _ = ((∫ x in n..(2*m), f x) + ∫ x in (2*m)..(2*n), f x) +
            ∫ x in (2*n)..(4*m), f x := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hi n (2*m)) (hi (2*m) (2*n)),
          intervalIntegral.integral_add_adjacent_intervals (hi n (2*n)) (hi (2*n) (4*m))]
      _ = _ := by
        rw [hA, hB, hC, max_eq_left (sub_nonneg.mpr h)]
        unfold tentPairAnti
        ring
  · have hD := tentPair_integral_affine_on f hov (-1/2) (2*m) 1 (-n) (by
      intro x hx
      dsimp only [f]
      rw [gramTent_fall x m (by linarith [hx.1]) hx.2,
        gramTent_rise x n hx.1 (by linarith [hx.2])]
      ring)
    rw [hD, max_eq_right (by linarith : 2*m-n ≤ 0)]
    unfold tentPairAnti
    ring
```
