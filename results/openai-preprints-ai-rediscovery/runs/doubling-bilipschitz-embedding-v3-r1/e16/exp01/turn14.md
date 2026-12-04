```lean
namespace SlabTrace.Portal

inductive Walk {X : Type*} [PseudoMetricSpace X] (a : X) : X → ℝ → Prop
  | start : Walk a a 0
  | step {x y : X} {q : ℝ} : Walk a x q → Walk a y (q + dist x y ^ 2)

theorem walk_nonneg {X : Type*} [PseudoMetricSpace X] {a b : X} {q : ℝ}
    (h : Walk a b q) : 0 ≤ q := by
  induction h with
  | start => exact le_rfl
  | step _ ih => exact add_nonneg ih (sq_nonneg _)

-- A cheap conflict crossing a temporal cut factors through an actual
-- sample on the right of that cut, without spending the budget twice.
theorem split_at_time {X : Type*} [PseudoMetricSpace X]
    (t : X → ℝ) (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (T r : ℝ) (hr : 0 < r) {a b : X} {q : ℝ}
    (path : Walk a b q) (ha : t a ≤ T) (hb : T ≤ t b) (hq : q < r^2) :
    ∃ z l u, T ≤ t z ∧ t z < T+r ∧
      Walk a z l ∧ Walk z b u ∧ l+u = q := by
  induction path with
  | start =>
    exact ⟨a, 0, 0, hb, by linarith, .start, .start, by ring⟩
  | @step p y s prev ih =>
    have hs := walk_nonneg prev
    by_cases hp : T ≤ t p
    · obtain ⟨z, l, u, hz, hz', h₁, h₂, eqn⟩ :=
        ih hp (by linarith only [hq, sq_nonneg (dist p y)])
      exact ⟨z, l, u + dist p y ^ 2, hz, hz', h₁, h₂.step, by linarith only [eqn]⟩
    · have hdist : dist p y < r := by
        by_contra! h
        linarith only [hq, hs, pow_le_pow_left₀ hr.le h 2]
      exact ⟨y, s + dist p y ^ 2, 0, hb,
        by linarith only [hp, (abs_le.mp (ht p y)).1, hdist],
        prev.step, .start, add_zero _⟩

theorem vertex_cost {X V : Type*} [PseudoMetricSpace X] [PseudoMetricSpace V]
    (v : X → V) (hv : ∀ x y, dist (v x) (v y) ≤ dist x y)
    (sqtri : ∀ a x y, dist (v a) (v y)^2 ≤ dist (v a) (v x)^2 + dist (v x) (v y)^2)
    {a b : X} {q : ℝ} (path : Walk a b q) :
    dist (v a) (v b)^2 ≤ q := by
  induction path with
  | start => simp
  | @step p y s _ ih =>
    exact (sqtri a p y).trans (add_le_add ih (pow_le_pow_left₀ dist_nonneg (hv p y) 2))

-- Each time cut has a small local portal table. It suffices to net
-- the strip inside the source ball around an actual crossing witness.
-- This statement takes a prescribed strip net; no global vertex net.
theorem portal_detour {X V : Type*} [PseudoMetricSpace X] [PseudoMetricSpace V]
    (t : X → ℝ) (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (v : X → V) (hv : ∀ x y, dist (v x) (v y) ≤ dist x y)
    (sqtri : ∀ a x y, dist (v a) (v y)^2 ≤ dist (v a) (v x)^2 + dist (v x) (v y)^2)
    (T r η : ℝ) (hr : 0 < r) (C : Finset X)
    (net : ∀ z, T ≤ t z → t z < T+r → ∃ c ∈ C, dist (v z) (v c)^2 ≤ η)
    {a b : X} {q : ℝ} (path : Walk a b q) (ha : t a ≤ T) (hb : T ≤ t b)
    (hq : q < r^2) :
    ∃ c ∈ C, dist (v a) (v c)^2 + dist (v c) (v b)^2 ≤ q + 2*η := by
  obtain ⟨z, l, u, hz, hz', h₁, h₂, eqn⟩ := split_at_time t ht T r hr path ha hb hq
  obtain ⟨c, hc, hzc⟩ := net z hz hz'
  have H := sqtri c z b
  rw [dist_comm (v c) (v z)] at H
  exact ⟨c, hc, by linarith only [sqtri a z c, H, vertex_cost v hv sqtri h₁,
    vertex_cost v hv sqtri h₂, eqn, hzc]⟩

-- Compress all the cheap conflicts across one cut near a prescribed
-- vertical vertex. The table has at most b^n entries even if either
-- side of the cut lasts arbitrarily long.
theorem local_portal_table {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {V : Type*} [PseudoMetricSpace V] (v : S → V) (t : S → ℝ)
    (hv : ∀ x y, dist (v x) (v y) ≤ dist x y)
    (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (hadd : ∀ x y, dist x y ≤ |t x - t y| + dist (v x) (v y))
    (sqtri : ∀ a x y, dist (v a) (v y)^2 ≤ dist (v a) (v x)^2 + dist (v x) (v y)^2)
    (o : V) (T r R ε : ℝ) (hr : 0 < r) (hε : 0 < ε)
    (n : ℕ) (size : r + 2*(R+r) < (2:ℝ)^n*ε) :
    ∃ C : Finset S, C.card ≤ b^n ∧
      ∀ a d : S, t a ≤ T → T ≤ t d → dist (v a) o ≤ R →
        ∀ q, Walk a d q → q < r^2 →
          ∃ c ∈ C, dist (v a) (v c)^2 + dist (v c) (v d)^2 ≤ q + 2*ε^2 := by
  classical
  let strip (z : S) := T ≤ t z ∧ t z < T+r ∧ dist (v z) o ≤ R+r
  have split (a d : S) (ha : t a ≤ T) (hd : T ≤ t d) (ho : dist (v a) o ≤ R)
      (q : ℝ) (p : Walk a d q) (hq : q < r^2) :
      ∃ z l u, strip z ∧ Walk a z l ∧ Walk z d u ∧ l+u = q := by
    obtain ⟨z, l, u, hz, hz', h₁, h₂, eqn⟩ := split_at_time t ht T r hr p ha hd hq
    have H := vertex_cost v hv sqtri h₁
    have near : dist (v a) (v z) < r := by
      by_contra! h
      linarith only [pow_le_pow_left₀ hr.le h 2, H, eqn, hq, walk_nonneg h₂]
    have tri := dist_triangle (v z) (v a) o
    rw [dist_comm (v z) (v a)] at tri
    exact ⟨z, l, u, ⟨hz, hz', by linarith only [tri, near, ho]⟩, h₁, h₂, eqn⟩
  by_cases h : ∃ w, strip w
  · obtain ⟨w, hw⟩ := h
    obtain ⟨C, hC, cover⟩ := partition_doubling_cover S b hb w ε hε n
    refine ⟨C, hC, ?_⟩
    intro a d ha hd ho q p hq
    obtain ⟨z, l, u, hz, h₁, h₂, eqn⟩ := split a d ha hd ho q p hq
    have dt : |t z - t w| ≤ r :=
      abs_le.mpr ⟨by linarith only [hz.1, hw.2.1], by linarith only [hz.2.1, hw.1]⟩
    have tri := dist_triangle (v z) o (v w)
    rw [dist_comm o (v w)] at tri
    obtain ⟨c, hc, hzc⟩ := cover z (by
      linarith only [dt, tri, hw.2.2, hz.2.2, hadd z w, size])
    have hvs := pow_le_pow_left₀ dist_nonneg ((hv z c).trans hzc.le) 2
    have H := sqtri c z d
    rw [dist_comm (v c) (v z)] at H
    exact ⟨c, hc, by linarith only [sqtri a z c, H, vertex_cost v hv sqtri h₁,
      vertex_cost v hv sqtri h₂, eqn, hvs]⟩
  · refine ⟨∅, by simp, ?_⟩
    intro a d ha hd ho q p hq
    obtain ⟨z, _, _, hz, _⟩ := split a d ha hd ho q p hq
    exact (h ⟨z, hz⟩).elim

end SlabTrace.Portal
```
