```lean
namespace CopyGrid

private theorem path_close_of_small_energy {Y : Type*} [PseudoMetricSpace Y]
    (w : ℕ → Y) (m a b : ℕ) (ha : a ≤ m) (hb : b ≤ m)
    (B : ℕ → ℝ) (hB : ∀ j < m, dist (w j) (w (j+1)) ^ 2 ≤ B j)
    (hsmall : 64 * ((m : ℝ) + 1) * (∑ j ∈ Finset.range m, B j) ≤ 1) :
    dist (w a) (w b) < 1/4 := by
  let M : ℝ := (m : ℝ) + 1
  let d (j : ℕ) := dist (w j) (w (j+1))
  have hM : 0 < M := by dsimp [M]; positivity
  have hm : (m : ℝ) < M := by dsimp [M]; linarith
  have low : 64 * M * (∑ j ∈ Finset.range m, B j) ≤ 1 := hsmall
  have bound : 16*M * (∑ j ∈ Finset.range m, d j) ≤
      64*M^2 * (∑ j ∈ Finset.range m, B j) + (m : ℝ) := calc
    _ = ∑ j ∈ Finset.range m, 16*M * d j := Finset.mul_sum ..
    _ ≤ ∑ j ∈ Finset.range m, (64*M^2 * B j + 1) := by
      apply Finset.sum_le_sum
      intro j hj
      have step : d j ^ 2 ≤ B j := hB j (Finset.mem_range.mp hj)
      have mulStep := mul_le_mul_of_nonneg_left step
        (show 0 ≤ 64*M^2 by positivity)
      nlinarith only [sq_nonneg (8*M*d j - 1), mulStep]
    _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  have len : (∑ j ∈ Finset.range m, d j) < 1/8 := by
    by_contra! hn
    have L := mul_le_mul_of_nonneg_left hn (show 0 ≤ 16*M by positivity)
    have U := mul_le_mul_of_nonneg_left low hM.le
    nlinarith only [L, U, hm, bound]
  have prefix (t : ℕ) : dist (w 0) (w t) ≤ ∑ j ∈ Finset.range t, d j := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      exact (dist_triangle (w 0) (w t) (w (t+1))).trans (add_le_add_right ih _)
  have radius (t : ℕ) (ht : t ≤ m) :
      dist (w 0) (w t) ≤ ∑ j ∈ Finset.range m, d j :=
    (prefix t).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono ht) (fun _ _ _ => dist_nonneg))
  have tri := dist_triangle (w a) (w 0) (w b)
  rw [dist_comm (w a) (w 0)] at tri
  linarith only [tri, radius a ha, radius b hb, len]

noncomputable def laneEnergy {Y : Type*} [PseudoMetricSpace Y]
    (R C : ℕ → ℕ → Y) (m i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m,
    (dist (R i j) (R i (j+1)) ^ 2 + dist (C i j) (C i (j+1)) ^ 2)

/-- At site `(i,j)` compare displacements `v i` and `v j`. Transport label `i`
only between consecutive sites of row `i` and of column `i`, joining these
lanes at the diagonal. At most `N(k,D)` labels can have low transport energy,
regardless of the grid size. No chord from a diagonal site directly to a
distant comparison site is needed. -/
theorem adjacent_copy_energy (k : ℕ) (D : ℝ) :
    ∃ N : ℕ, ∀ (m : ℕ) (p : ℕ → ℕ → RealL2) (v : ℕ → RealL2)
      (f : RealL2 → EuclideanSpace ℝ (Fin k)),
      (∀ i ≤ m, dist (f (p i i + v i)) (f (p i i)) ≤ D) →
      (∀ i ≤ m, ∀ j ≤ m, i ≠ j →
        1 ≤ dist (f (p i j + v i)) (f (p i j + v j))) →
      let R (i j : ℕ) := f (p i j + v i) - f (p i j)
      let C (i j : ℕ) := f (p j i + v i) - f (p j i)
      ((Finset.range (m+1)).filter
        (fun i => 64 * ((m : ℝ) + 1) * laneEnergy R C m i ≤ 1)).card ≤ N := by
  classical
  let Y := EuclideanSpace ℝ (Fin k)
  have compact : IsCompact (Metric.closedBall (0 : Y) D) := isCompact_closedBall ..
  obtain ⟨net, hnet⟩ := compact.elim_finite_subcover
    (fun c : Y => Metric.ball c (1/4 : ℝ)) (fun _ => Metric.isOpen_ball)
    (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by norm_num)⟩)
  refine ⟨net.card, ?_⟩
  intro m p v f hd hs
  let R (i j : ℕ) : Y := f (p i j + v i) - f (p i j)
  let C (i j : ℕ) : Y := f (p j i + v i) - f (p j i)
  let Q := (Finset.range (m+1)).filter
    (fun i => 64 * ((m : ℝ) + 1) * laneEnergy R C m i ≤ 1)
  change Q.card ≤ net.card
  let B (i j : ℕ) :=
    dist (R i j) (R i (j+1)) ^ 2 + dist (C i j) (C i (j+1)) ^ 2
  have idx (i : ↥Q) : (i : ℕ) ≤ m :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp i.property).1)
  have low (i : ↥Q) :
      64 * ((m : ℝ) + 1) * (∑ j ∈ Finset.range m, B i j) ≤ 1 :=
    (Finset.mem_filter.mp i.property).2
  have near (i : ↥Q) : ∃ c : ↥net, dist (R i i) (c : Y) < 1/4 := by
    have hm : R i i ∈ Metric.closedBall (0 : Y) D := by
      change dist (f (p i i + v i) - f (p i i)) 0 ≤ D
      simpa only [dist_eq_norm, sub_zero] using hd i (idx i)
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hnet hm)
    obtain ⟨hcnet, hdist⟩ := Set.mem_iUnion.mp hc
    exact ⟨⟨c, hcnet⟩, hdist⟩
  choose g hg using near
  have inj : Function.Injective g := by
    intro i j he
    by_contra hne
    have hij : (i : ℕ) ≠ (j : ℕ) := fun h => hne (Subtype.ext h)
    have far : 1 ≤ dist (R i j) (C j i) := by
      have eq : R i j - C j i = f (p i j + v i) - f (p i j + v j) := by
        dsimp only [R, C]
        abel
      rw [dist_eq_norm, eq]
      simpa only [dist_eq_norm] using hs i (idx i) j (idx j) hij
    have row : dist (R i j) (R i i) < 1/4 :=
      path_close_of_small_energy (R i) m j i (idx j) (idx i) (B i)
        (fun t _ => le_add_of_nonneg_right (sq_nonneg _)) (low i)
    have col : dist (C j j) (C j i) < 1/4 :=
      path_close_of_small_energy (C j) m j i (idx j) (idx i) (B j)
        (fun t _ => le_add_of_nonneg_left (sq_nonneg _)) (low j)
    have diag : dist (R i i) (C j j) < 1/2 := by
      change dist (R i i) (R j j) < 1/2
      have hj : dist (g i : Y) (R j j) < 1/4 := by
        rw [he, dist_comm]
        exact hg j
      linarith only [dist_triangle (R i i) (g i : Y) (R j j), hg i, hj]
    linarith only [far, row, col, diag,
      dist_triangle (R i j) (R i i) (C j i),
      dist_triangle (R i i) (C j j) (C j i)]
  simpa using Fintype.card_le_of_injective g inj

end CopyGrid
```
