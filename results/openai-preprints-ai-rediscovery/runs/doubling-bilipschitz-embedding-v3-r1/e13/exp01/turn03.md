```lean
namespace BoxWhitney

-- Order the pair so that x has the smaller radius. This is important:
-- a center near y then still has radius comparable from below to r x.
theorem whitney_pair_cases {X C J : Type*} [PseudoMetricSpace X]
    (r : X → ℝ) (hr : ∀ x, 0 ≤ r x)
    (slow : ∀ x y, 128 * |r x - r y| ≤ dist x y)
    (p : C → X) (col : C → J) (U : ℝ) (hU : 8 ≤ U)
    (cover : ∀ x, 0 < r x → ∃ c, dist x (p c) ≤ 2 * r x)
    (sep : ∀ c e, c ≠ e → col c = col e →
      (2*(U+8)) * min (r (p c)) (r (p e)) ≤ dist (p c) (p e))
    (x y : X) (hxy : r x ≤ r y) :
    U * r x ≤ dist x y ∨
    (∃ c, dist x (p c) ≤ 16 * r (p c) ∧ dist y (p c) ≤ 16 * r (p c)) ∨
    (∃ c, dist x (p c) ≤ 2 * r x ∧ dist x y ≤ U * r x ∧
      ∀ e, col e = col c → 4 * r x ≤ dist y (p e)) := by
  by_cases hfar : U * r x ≤ dist x y
  · exact Or.inl hfar
  have hd := lt_of_not_ge hfar
  have hpos : 0 < r x := by
    by_contra hn
    have hz := le_antisymm (le_of_not_gt hn) (hr x)
    rw [hz, mul_zero] at hd
    exact (not_lt_of_ge dist_nonneg) hd
  obtain ⟨c, hc⟩ := cover x hpos
  have hrc : 63 * r x ≤ 64 * r (p c) := by
    linarith only [slow x (p c), hc, le_abs_self (r x - r (p c))]
  have dxc := dist_comm (p c) x
  have dyx := dist_comm y x
  by_cases hnear : dist x y ≤ 8 * r x
  · right; left
    refine ⟨c, by linarith, ?_⟩
    linarith only [dist_triangle y x (p c), dyx, hnear, hc, hrc, hpos]
  right; right
  refine ⟨c, hc, hd.le, ?_⟩
  intro e he
  by_contra hn
  have heNear := lt_of_not_ge hn
  have hne : c ≠ e := by
    intro heq
    subst e
    have ht := dist_triangle x (p c) y
    rw [dist_comm (p c) y] at ht
    linarith only [ht, heNear, hc, hnear, hpos]
  have hre : r x / 2 ≤ r (p e) := by
    linarith only [slow y (p e), le_abs_self (r y - r (p e)),
      heNear, hxy, hpos]
  have hmin : r x / 2 ≤ min (r (p c)) (r (p e)) :=
    le_min (by linarith only [hrc, hpos]) hre
  have hsep := (mul_le_mul_of_nonneg_left hmin
    (show 0 ≤ 2*(U+8) by linarith)).trans (sep c e hne he.symm)
  nlinarith only [hsep, dist_triangle (p c) x (p e), dxc,
    dist_triangle x y (p e), hc, hd, heNear, hpos]

-- A chart of the lower skeleton has been extended coordinatewise.
-- If x has small height relative to the pair, either the height coordinate
-- detects the pair, or an extended lower-skeleton coordinate does.
theorem whitney_far_detector {X I : Type*} [PseudoMetricSpace X]
    (h : X → ℝ) (a : X → X) (ha : ∀ x, dist x (a x) ≤ h x)
    (K : ℝ) (hK : 1 ≤ K) (F : I → X → ℝ)
    (hF : ∀ i x y, dist (F i x) (F i y) ≤ dist x y)
    (base : ∀ x y, ∃ i, dist (a x) (a y) ≤
      K * dist (F i (a x)) (F i (a y)))
    (x y : X) (hfar : 8*(K+1)*h x ≤ dist x y) :
    dist x y ≤ 4*(K+1)*|h x - h y| ∨
      ∃ i, dist x y ≤ 2*K*dist (F i x) (F i y) := by
  by_cases hv : dist x y ≤ 4*(K+1)*|h x - h y|
  · exact Or.inl hv
  obtain ⟨i, hi⟩ := base x y
  right
  refine ⟨i, ?_⟩
  have hdiff : h y - h x ≤ |h x - h y| := by
    simpa only [abs_sub_comm (h y) (h x)] using le_abs_self (h y - h x)
  have he := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ K+1 by linarith)
  have budget : 2 * ((K+1) * (h x+h y)) ≤ dist x y := by
    nlinarith only [he, lt_of_not_ge hv, hfar]
  have t := dist_triangle (a x) (a y) y
  rw [dist_comm (a y) y] at t
  have dom : dist x y ≤ dist (a x) (a y) + h x + h y := by
    linarith only [t, dist_triangle x (a x) y, ha x, ha y]
  have t' := dist_triangle (F i (a x)) (F i x) (F i (a y))
  rw [dist_comm (F i (a x)) (F i x)] at t'
  have image : dist (F i (a x)) (F i (a y)) ≤
      h x + dist (F i x) (F i y) + h y := by
    linarith only [t', dist_triangle (F i x) (F i y) (F i (a y)),
      hF i x (a x), hF i y (a y), ha x, ha y]
  have scaled := mul_le_mul_of_nonneg_left image (show 0 ≤ K by linarith)
  nlinarith only [budget, dom, hi, scaled]

end BoxWhitney
```
