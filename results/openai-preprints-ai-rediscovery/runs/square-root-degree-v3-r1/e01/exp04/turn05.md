```lean
private def quarticLayer (z : ℕ → ℕ → ℝ) (i j k : ℕ) : ℝ :=
  ∑ u ∈ Finset.range (k + 1),
    (i.choose u : ℝ) * (j.choose (k - u) : ℝ) * z u (k - u)

private def quarticBox (z : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (i : ℝ) + quarticLayer z i j 2 + quarticLayer z i j 3 + quarticLayer z i j 4

-- z u v is the mean multilinear coefficient over monomials using
-- u sensitive and v insensitive coordinates at the all-zero input.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem explicit_quartic_box_obstruction (z : ℕ → ℕ → ℝ)
    (h2 : quarticLayer z 7 15 2 = -17)
    (h3 : quarticLayer z 7 15 3 = 10)
    (h4 : quarticLayer z 7 15 4 = 1)
    (h : ∀ i ≤ 7, ∀ j ≤ 15, 0 ≤ quarticBox z i j ∧ quarticBox z i j ≤ 1) :
    False := by
  have a := (h 1 (by decide) 6 (by decide)).2
  have b := (h 2 (by decide) 0 (by decide)).2
  have c := (h 2 (by decide) 2 (by decide)).2
  have d := (h 2 (by decide) 3 (by decide)).2
  have e := (h 6 (by decide) 2 (by decide)).2
  have f := (h 6 (by decide) 15 (by decide)).2
  have g := (h 7 (by decide) 1 (by decide)).2
  have p := (h 7 (by decide) 2 (by decide)).2
  have q := (h 4 (by decide) 12 (by decide)).1
  have r := (h 4 (by decide) 13 (by decide)).1
  norm_num [quarticBox, quarticLayer, Finset.sum_range_succ, Nat.choose] at
    h2 h3 h4 a b c d e f g p q r
  linarith only [h2, h3, h4, a, b, c, d, e, f, g, p, q, r]
```
