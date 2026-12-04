```lean
namespace CopyBend

open Metric

noncomputable def midpointExcess {E : Type*} [PseudoMetricSpace E]
    (f : RealL2 → E) (x y : RealL2) : ℝ :=
  let m := f ((1 / 2 : ℝ) • (x + y))
  2 * dist (f x) m ^ 2 + 2 * dist (f y) m ^ 2 - dist (f x) (f y) ^ 2

-- The two chords have exactly the same midpoint in the source.
noncomputable def copyCost {E : Type*} [PseudoMetricSpace E]
    (f : RealL2 → E) (a b v : RealL2) : ℝ :=
  midpointExcess f a (b + v) + midpointExcess f (a + v) b

private theorem excess_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y m : E) :
    2 * dist x m ^ 2 + 2 * dist y m ^ 2 - dist x y ^ 2 =
      ‖(x - m) + (y - m)‖ ^ 2 := by
  have h : x - y = (x - m) - (y - m) := by abel
  simp only [dist_eq_norm]
  rw [h, norm_sub_sq_real (x - m) (y - m), norm_add_sq_real]
  ring

private theorem displacement_payment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : RealL2 → E) (a b v : RealL2) :
    dist (f (b + v) - f b) (f (a + v) - f a) ^ 2 ≤
      2 * copyCost f a b v := by
  let m := f ((1 / 2 : ℝ) • (a + (b + v)))
  let u := (f a - m) + (f (b + v) - m)
  let w := (f (a + v) - m) + (f b - m)
  have mid : (a + v) + b = a + (b + v) := by abel
  have cost : copyCost f a b v = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    simp only [copyCost, midpointExcess, mid, excess_identity, u, w, m]
  have drift : (f (b + v) - f b) - (f (a + v) - f a) = u - w := by
    dsimp only [u, w]
    abel
  rw [dist_eq_norm, drift, cost]
  have h := pow_le_pow_left₀ (norm_nonneg (u - w)) (norm_sub_le u w) 2
  nlinarith only [h, sq_nonneg (‖u‖ - ‖w‖)]

/-- Place one reference copy of each displacement `v i` at `a i`, and test
each pair at its own site `p i j`. In a fixed target dimension, bounded
reference images admit a bounded coloring. Every monochromatic separated
pair then forces a definite squared midpoint excess on its four chords. -/
theorem copied_simplex_midpoint_payment (k : ℕ) (D : ℝ) :
    ∃ N : ℕ, ∀ {I : Type*} (v a : I → RealL2) (p : I → I → RealL2)
      (f : RealL2 → EuclideanSpace ℝ (Fin k)),
      (∀ i, dist (f (a i + v i)) (f (a i)) ≤ D) →
      (∀ i j, i ≠ j → 1 ≤ dist (f (p i j + v i)) (f (p i j + v j))) →
      ∃ color : I → Fin N, ∀ i j, i ≠ j → color i = color j →
        1 / 16 < copyCost f (a i) (p i j) (v i) +
          copyCost f (a j) (p i j) (v j) := by
  classical
  let E := EuclideanSpace ℝ (Fin k)
  have compact : IsCompact (Metric.closedBall (0 : E) D) := isCompact_closedBall ..
  obtain ⟨C, hC⟩ := compact.elim_finite_subcover
    (fun c : E => Metric.ball c (1 / 4 : ℝ)) (fun _ => Metric.isOpen_ball)
    (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by norm_num)⟩)
  refine ⟨Fintype.card (↥C), ?_⟩
  intro I v a p f hb hs
  let d (i : I) : E := f (a i + v i) - f (a i)
  have near (i : I) : ∃ c : ↥C, dist (d i) (c : E) < 1 / 4 := by
    have hm : d i ∈ Metric.closedBall (0 : E) D := by
      change dist (d i) 0 ≤ D
      simpa only [d, dist_eq_norm, sub_zero] using hb i
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hC hm)
    obtain ⟨hcC, hdc⟩ := Set.mem_iUnion.mp hc
    exact ⟨⟨c, hcC⟩, hdc⟩
  choose g hg using near
  refine ⟨fun i => (Fintype.equivFin (↥C)) (g i), ?_⟩
  intro i j hij hcolor
  have he : g i = g j := (Fintype.equivFin (↥C)).injective hcolor
  have close : dist (d i) (d j) < 1 / 2 := by
    have hj : dist (g i : E) (d j) < 1 / 4 := by
      rw [he, dist_comm]
      exact hg j
    linarith only [dist_triangle (d i) (g i : E) (d j), hg i, hj]
  let z := p i j
  let l (t : I) : E := f (z + v t) - f z
  have far : 1 ≤ dist (l i) (l j) := by
    have h : l i - l j = f (z + v i) - f (z + v j) := by
      dsimp only [l]
      abel
    rw [dist_eq_norm, h]
    simpa only [dist_eq_norm] using hs i j hij
  have gap : 1 / 2 < dist (l i) (d i) + dist (l j) (d j) := by
    have t := dist_triangle (d i) (d j) (l j)
    rw [dist_comm (d j) (l j)] at t
    linarith only [far, close, t, dist_triangle (l i) (d i) (l j)]
  have pay (t : I) : dist (l t) (d t) ^ 2 ≤ 2 * copyCost f (a t) z (v t) :=
    displacement_payment f (a t) z (v t)
  have sqgap := mul_pos (sub_pos.mpr gap)
    (show 0 < dist (l i) (d i) + dist (l j) (d j) + (1 / 2 : ℝ) by positivity)
  change 1 / 16 < copyCost f (a i) z (v i) + copyCost f (a j) z (v j)
  nlinarith only [sqgap, pay i, pay j, sq_nonneg (dist (l i) (d i) - dist (l j) (d j))]

end CopyBend
```
