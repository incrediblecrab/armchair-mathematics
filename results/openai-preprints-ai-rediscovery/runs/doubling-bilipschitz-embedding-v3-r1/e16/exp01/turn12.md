```lean
namespace SlabTrace

-- One family in a padded cover of the vertex projection. Cores in the
-- family need only be mutually separated; there is no packing hypothesis.
-- The resulting positive set has short-edge components of controlled
-- vertical diameter, while its cutoff has quadratic modulus on all of X.
theorem tube_of_separated_cores {X V I : Type*} [PseudoMetricSpace V]
    (v : X → V)
    (sqtri : ∀ x y z, dist (v x) (v z)^2 ≤ dist (v x) (v y)^2 + dist (v y) (v z)^2)
    (A : Finset X) (hA : A.Nonempty) (group : X → I) (e H : ℝ) (he : 0 < e)
    (sep : ∀ p ∈ A, ∀ q ∈ A, group p ≠ group q → 3*e ≤ dist (v p) (v q))
    (diam : ∀ p ∈ A, ∀ q ∈ A, group p = group q → dist (v p) (v q) ≤ H) :
    ∃ u : X → ℝ, ∃ tag : X → I,
      (∀ x, 0 ≤ u x ∧ u x ≤ e) ∧ (∀ x ∈ A, u x = e) ∧
      (∀ x y, |u x - u y| ≤ dist (v x) (v y)^2 / e) ∧
      (∀ x y, 0 < u x → 0 < u y → dist (v x) (v y) < e → tag x = tag y) ∧
      ∀ x y, 0 < u x → 0 < u y → tag x = tag y → dist (v x) (v y) < H + 2*e := by
  classical
  choose p hp hmin using fun x : X =>
    Finset.exists_min_image A (fun z => dist (v x) (v z)) hA
  let Q (x : X) := dist (v x) (v (p x))^2
  have Q0 (x : X) : 0 ≤ Q x := sq_nonneg _
  have QT (x y : X) : Q x ≤ dist (v x) (v y)^2 + Q y :=
    (pow_le_pow_left₀ dist_nonneg (hmin x (p y) (hp y)) 2).trans (sqtri x y (p y))
  let M (x : X) := max 0 (e^2 - Q x)
  have M0 (x : X) : 0 ≤ M x := le_max_left .. 
  have Mle (x : X) : M x ≤ e^2 := max_le (sq_nonneg _) (by linarith only [Q0 x])
  have inc (x y : X) : M x ≤ M y + dist (v x) (v y)^2 := by
    have T := QT y x
    rw [dist_comm (v y) (v x)] at T
    exact max_le (add_nonneg (M0 y) (sq_nonneg _))
      (by linarith only [T, (le_max_right 0 (e^2-Q y) : e^2-Q y ≤ M y)])
  let u (x : X) := M x / e
  have close (x : X) (hx : 0 < u x) : dist (v x) (v (p x)) < e := by
    have hM : 0 < M x := by
      by_contra! h
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg h he.le)) hx
    by_contra! h
    have hsq := pow_le_pow_left₀ he.le h 2
    have hQ : e^2 - Q x ≤ 0 := sub_nonpos.mpr hsq
    exact (not_lt_of_ge (max_le le_rfl hQ)) hM
  refine ⟨u, fun x => group (p x), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨div_nonneg (M0 x) he.le, (div_le_iff₀ he).mpr (by
      simpa only [pow_two] using Mle x)⟩
  · intro x hx
    have hnear := hmin x x hx
    rw [dist_self] at hnear
    have hz := le_antisymm hnear dist_nonneg
    simp [u, M, Q, hz, max_eq_right (sq_nonneg e), pow_two, ne_of_gt he]
  · intro x y
    change |M x / e - M y / e| ≤ _
    rw [← sub_div, abs_div, abs_of_pos he]
    apply div_le_div_of_nonneg_right _ he.le
    have hy := inc y x
    rw [dist_comm (v y) (v x)] at hy
    exact abs_le.mpr ⟨by linarith only [hy], by linarith only [inc x y]⟩
  · intro x y hx hy hd
    by_contra diff
    have h := sep _ (hp x) _ (hp y) diff
    have h1 := dist_triangle (v (p x)) (v x) (v (p y))
    rw [dist_comm (v (p x)) (v x)] at h1
    linarith only [h, h1, dist_triangle (v x) (v y) (v (p y)), close x hx, close y hy, hd]
  · intro x y hx hy hg
    have h := diam _ (hp x) _ (hp y) hg
    have h1 := dist_triangle (v (p x)) (v (p y)) (v y)
    rw [dist_comm (v (p y)) (v y)] at h1
    linarith only [h, h1, dist_triangle (v x) (v (p x)) (v y), close x hx, close y hy]

-- A color on the positive set can be extended by zero without ordinary
-- horizontal interpolation. A color change at distance ≥ e is paid for
-- by oscillation; at distance < e only the quadratic cutoff can change.
theorem paint_padded_tube {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (e : ℝ) (he : 0 < e) (u : X → ℝ)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ e)
    (quad : ∀ x y, |u x - u y| ≤ dist x y^2 / e)
    (c : {x : X // 0 < u x} → Fin K)
    (quiet : ∀ x y : {x : X // 0 < u x}, dist x.val y.val < e → c x = c y) :
    ∃ G : Fin K → X → ℝ,
      (∀ a x, 0 ≤ G a x ∧ G a x ≤ e) ∧
      (∀ a x y, |G a x - G a y| ≤ dist x y^2 / e) ∧
      ∀ x y, u x = e →
        (∀ (hx : 0 < u x) (hy : 0 < u y), c ⟨x,hx⟩ ≠ c ⟨y,hy⟩) →
        ∃ a, G a x - G a y = e := by
  classical
  let key (x : X) : Option (Fin K) := if h : 0 < u x then some (c ⟨x,h⟩) else none
  let G (a : Fin K) (x : X) := if key x = some a then u x else 0
  have bounds (a : Fin K) (x : X) : 0 ≤ G a x ∧ G a x ≤ e := by
    dsimp [G]
    split_ifs
    · exact hu x
    · exact ⟨le_rfl, he.le⟩
  have zero (a : Fin K) (x : X) (h : ¬ 0 < u x) : G a x = 0 := by
    simp [G, key, h]
  refine ⟨G, bounds, ?_, ?_⟩
  · intro a x y
    by_cases h : dist x y < e
    · by_cases hx : 0 < u x
      · by_cases hy : 0 < u y
        · have eqk : key x = key y := by
            simpa [key, hx, hy] using quiet ⟨x,hx⟩ ⟨y,hy⟩ h
          by_cases hky : key y = some a
          · simpa only [G, eqk, hky, if_true] using quad x y
          · simp [G, eqk, hky, div_nonneg (sq_nonneg (dist x y)) he.le]
        · have zy := le_antisymm (le_of_not_gt hy) (hu y).1
          have H := quad x y
          rw [zy, sub_zero, abs_of_nonneg (hu x).1] at H
          rw [zero a y hy, sub_zero, abs_of_nonneg (bounds a x).1]
          by_cases kx : key x = some a
          · simpa [G, kx] using H
          · simp [G, kx, div_nonneg (sq_nonneg (dist x y)) he.le]
      · have zx := le_antisymm (le_of_not_gt hx) (hu x).1
        have H := quad x y
        rw [zx, zero_sub, abs_neg, abs_of_nonneg (hu y).1] at H
        rw [zero a x hx, zero_sub, abs_neg, abs_of_nonneg (bounds a y).1]
        by_cases ky : key y = some a
        · simpa [G, ky] using H
        · simp [G, ky, div_nonneg (sq_nonneg (dist x y)) he.le]
    · have hosc : |G a x - G a y| ≤ e := by
        obtain ⟨lx, ux⟩ := bounds a x
        obtain ⟨ly, uy⟩ := bounds a y
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      apply hosc.trans
      apply (le_div_iff₀ he).mpr
      simpa only [pow_two] using pow_le_pow_left₀ he.le (le_of_not_gt h) 2
  · intro x y hx diff
    have xpos : 0 < u x := hx ▸ he
    let a := c ⟨x,xpos⟩
    have left : G a x = u x := by simp [G, key, xpos, a]
    refine ⟨a, ?_⟩
    by_cases ypos : 0 < u y
    · have neq : c ⟨y,ypos⟩ ≠ a := Ne.symm (diff xpos ypos)
      simp [left, G, key, ypos, xpos, a, hx, neq]
    · rw [left, zero a y ypos, sub_zero, hx]

end SlabTrace
```
