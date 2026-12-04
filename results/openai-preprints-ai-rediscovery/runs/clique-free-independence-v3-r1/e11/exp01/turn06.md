```lean
theorem hp_no_tetra {V : Type*} {G : SimpleGraph V} (hg : G.CliqueFree 4)
    {x y z w : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hxw : G.Adj x w)
    (hyz : G.Adj y z) (hyw : G.Adj y w) (hzw : G.Adj z w) : False := by
  classical
  apply hg ({x, y, z, w} : Finset V)
  constructor
  · simp only [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_insert,
      SimpleGraph.isClique_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  · simp [hxy.ne, hxz.ne, hxw.ne, hyz.ne, hyw.ne, hzw.ne]

theorem hp_edge_link_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hg : G.CliqueFree 4)
    {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    (G.neighborFinset z ∩ G.neighborFinset x) ∩
      (G.neighborFinset z ∩ G.neighborFinset y) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
  exact hp_no_tetra hg hxy hxz hw.1.2 hyz hw.2.2 hw.1.1

theorem hp_overlap_budget {V Z : Type*} [Fintype V] [Fintype Z]
    (adj : V → V → ℝ) (a : V → Z → ℝ) (M t : ℝ)
    (hs : ∀ x y, adj x y = adj y x) (h0 : ∀ x y, 0 ≤ adj x y)
    (hn : ∑ x, ∑ z, a x z ^ 2 = M)
    (hl : ∀ x z, a x z ≠ 0 →
      ∑ y, (if a y z ≠ 0 then adj x y else 0) ≤ t) :
    ∑ x, ∑ y, adj x y * (∑ z, |a x z * a y z|) ≤ M * t := by
  classical
  let b (x y : V) (z : Z) := if a x z ≠ 0 ∧ a y z ≠ 0 then adj x y else 0
  have hb (x y : V) (z : Z) : b x y z = b y x z := by
    simp only [b, and_comm, hs x y]
    tauto
  have hm (x y : V) (z : Z) :
      2 * (adj x y * |a x z * a y z|) ≤
        b x y z * a x z ^ 2 + b y x z * a y z ^ 2 := by
    by_cases hx : a x z = 0
    · simp [b, hx]
    by_cases hy : a y z = 0
    · simp [b, hy]
    simp only [b, hx, hy, not_false_eq_true, and_self, if_true, ← hs x y, abs_mul]
    nlinarith [mul_nonneg (h0 x y) (sq_nonneg (|a x z| - |a y z|)),
      sq_abs (a x z), sq_abs (a y z)]
  have row (x : V) (z : Z) : ∑ y, b x y z * a x z ^ 2 ≤ a x z ^ 2 * t := by
    by_cases hx : a x z = 0
    · simp [hx]
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa [b, hx] using hl x z hx) (sq_nonneg _)
  have bound : ∑ x, ∑ y, ∑ z, b x y z * a x z ^ 2 ≤ M * t := by
    rw [← hn, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.sum_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => row x z
  have both := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun x _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun y _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset Z)) fun z _ => hm x y z
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at both
  have swap : (∑ x, ∑ y, ∑ z, b y x z * a y z ^ 2) =
      ∑ x, ∑ y, ∑ z, b x y z * a x z ^ 2 := Finset.sum_comm
  rw [swap] at both
  linarith
```
