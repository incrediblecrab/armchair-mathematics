```lean
namespace SparsePeel

theorem sup_tail_test {I : Type*} [Fintype I] (v w : I → ℝ) (D : ℝ) (hD : 0 ≤ D) :
    dist v w ≤ D ↔ ∀ i, |v i - w i| ≤ D := by
  simpa only [Real.dist_eq] using (dist_pi_le_iff hD :
    dist v w ≤ D ↔ ∀ i, dist (v i) (w i) ≤ D)

def basePoint {X H I : Type*} (u : X → H) (t : X → ℝ) (w : X → I → ℝ)
    (x : X) : (H × ℝ) × (I → ℝ) := ((u x, t x), w x)

theorem basePoint_test {X H I : Type*} [PseudoMetricSpace H] [Fintype I]
    (u : X → H) (t : X → ℝ) (w : X → I → ℝ) (x y : X) (D : ℝ) (hD : 0 ≤ D) :
    dist (basePoint u t w x) (basePoint u t w y) ≤ D ↔
      (dist (u x) (u y) ≤ D ∧ |t x - t y| ≤ D) ∧ ∀ i, |w x i - w y i| ≤ D := by
  simp only [basePoint, Prod.dist_eq, max_le_iff, Real.dist_eq, sup_tail_test _ _ D hD]

theorem sup_peel_geometry {X H I : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace H] [Fintype I]
    (u : X → H) (v : X → I → ℝ) (t : X → ℝ) (w : X → I → ℝ)
    (source : ∀ x y, dist x y = max (dist (u x) (u y)) (dist (v x) (v y)))
    (tn : ∀ x, 0 ≤ t x)
    (shift : ∀ x y, t x ≤ t y + dist x y)
    (shrinkLip : ∀ x y i, |w x i - w y i| ≤ |v x i - v y i| + |t x - t y|)
    (moved : ∀ x i, |v x i - w x i| ≤ t x)
    (localRec : ∀ x y, dist x y < t x → ∀ i,
      |v x i - v y i| ≤ |w x i - w y i| + |t x - t y|) :
    let p := basePoint u t w
    (∀ x y, dist (p x) (p y) ≤ 2 * dist x y) ∧
    (∀ x y, t x ≤ t y + dist (p x) (p y)) ∧
    (∀ x y, dist x y < t x → dist x y ≤ 2 * dist (p x) (p y)) ∧
    (∀ x y, dist x y ≤ 2 * (dist (p x) (p y) + max (t x) (t y))) := by
  let p := basePoint u t w
  have src (x y : X) (D : ℝ) (hD : 0 ≤ D) :
      dist x y ≤ D ↔ dist (u x) (u y) ≤ D ∧ ∀ i, |v x i - v y i| ≤ D := by
    rw [source, max_le_iff, sup_tail_test _ _ D hD]
  have atSrc (x y : X) := (src x y (dist x y) dist_nonneg).mp le_rfl
  have atBase (x y : X) :=
    (basePoint_test u t w x y (dist (p x) (p y)) dist_nonneg).mp le_rfl
  have td (x y : X) : |t x - t y| ≤ dist x y := by
    have H := shift y x
    rw [dist_comm y x] at H
    exact abs_le.mpr ⟨by linarith only [H], by linarith only [shift x y]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    apply (basePoint_test u t w x y _ (by positivity)).mpr
    have hd : 0 ≤ dist x y := dist_nonneg
    exact ⟨⟨by linarith only [(atSrc x y).1, hd], by linarith only [td x y, hd]⟩,
      fun i => by linarith only [shrinkLip x y i, (atSrc x y).2 i, td x y]⟩
  · intro x y
    change t x ≤ t y + dist (p x) (p y)
    linarith only [(atBase x y).1.2, le_abs_self (t x - t y)]
  · intro x y hxy
    change dist x y ≤ 2 * dist (p x) (p y)
    apply (src x y _ (by positivity)).mpr
    have hd : 0 ≤ dist (p x) (p y) := dist_nonneg
    exact ⟨by linarith only [(atBase x y).1.1, hd],
      fun i => by linarith only [localRec x y hxy i, (atBase x y).2 i, (atBase x y).1.2]⟩
  · intro x y
    let B := dist (p x) (p y)
    let T := max (t x) (t y)
    have hB : 0 ≤ B := dist_nonneg
    have hx : t x ≤ T := le_max_left .. 
    have hy : t y ≤ T := le_max_right ..
    have hT : 0 ≤ T := (tn x).trans hx
    change dist x y ≤ 2*(B+T)
    apply (src x y _ (by positivity)).mpr
    constructor
    · have h : dist (u x) (u y) ≤ B := (atBase x y).1.1
      linarith only [h, hB, hT]
    · intro i
      have h : |w x i - w y i| ≤ B := (atBase x y).2 i
      have e : v x i - v y i =
          ((v x i - w x i) + (w x i - w y i)) + (w y i - v y i) := by ring
      rw [e]
      have hlast : |w y i - v y i| ≤ t y := by
        rw [abs_sub_comm]
        exact moved y i
      exact (abs_add_le ..).trans (by
        linarith only [abs_add_le (v x i - w x i) (w x i - w y i),
          moved x i, h, hlast, hB, hx, hy])

end SparsePeel
```
