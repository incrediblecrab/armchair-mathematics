```lean
/-- In a `K₄`-free graph, the edges on which the shared blocker mass exceeds
half the smaller endpoint mass form a triangle-free graph. The blocker lists
need not have equal sizes, and the weights need not be uniform. -/
theorem high_overlap_cliqueFree_three {V : Type} [DecidableEq V]
    (G H : SimpleGraph V) (hG : G.CliqueFree 4)
    (B : V → Finset V) (hB : ∀ v b, b ∈ B v → G.Adj v b)
    (w : V → ℝ) (hw : ∀ b, 0 ≤ w b)
    (hH : ∀ x y, H.Adj x y → G.Adj x y ∧
      min (∑ b ∈ B x, w b) (∑ b ∈ B y, w b) <
        2 * ∑ b ∈ B x ∩ B y, w b) :
    H.CliqueFree 3 := by
  classical
  let mass (s : Finset V) : ℝ := ∑ b ∈ s, w b
  intro T hT
  have hc : T.card = 3 := hT.2
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image T (fun v => mass (B v))
    (Finset.card_pos.mp (by omega))
  have he := Finset.card_erase_of_mem hx
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp
    (show 1 < (T.erase x).card by omega)
  obtain ⟨hyx, hyT⟩ := Finset.mem_erase.mp hy
  obtain ⟨hzx, hzT⟩ := Finset.mem_erase.mp hz
  obtain ⟨hxy, hmy⟩ := hH x y (hT.1 hx hyT hyx.symm)
  obtain ⟨hxz, hmz⟩ := hH x z (hT.1 hx hzT hzx.symm)
  have hyza := (hH y z (hT.1 hyT hzT hyz)).1
  change min (mass (B x)) (mass (B y)) < 2 * mass (B x ∩ B y) at hmy
  change min (mass (B x)) (mass (B z)) < 2 * mass (B x ∩ B z) at hmz
  rw [min_eq_left (hmin y hyT)] at hmy
  rw [min_eq_left (hmin z hzT)] at hmz
  have hd : Disjoint (B x ∩ B y) (B x ∩ B z) := by
    apply Finset.disjoint_left.mpr
    intro b hby hbz
    have hxb := hB x b (Finset.mem_inter.mp hby).1
    have hyb := hB y b (Finset.mem_inter.mp hby).2
    have hzb := hB z b (Finset.mem_inter.mp hbz).2
    apply hG ({x, y, z, b} : Finset V)
    constructor
    · intro u hu v hv huv
      change u ∈ ({x, y, z, b} : Finset V) at hu
      change v ∈ ({x, y, z, b} : Finset V) at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;>
        rcases hv with rfl | rfl | rfl | rfl <;>
        first | exact (huv rfl).elim | assumption | apply SimpleGraph.Adj.symm; assumption
    · simp [hxy.ne, hxz.ne, hxb.ne, hyza.ne, hyb.ne, hzb.ne]
  have hsub : (B x ∩ B y) ∪ (B x ∩ B z) ⊆ B x := by
    intro b hb
    rcases Finset.mem_union.mp hb with hy' | hz'
    · exact (Finset.mem_inter.mp hy').1
    · exact (Finset.mem_inter.mp hz').1
  have hbound : mass (B x ∩ B y) + mass (B x ∩ B z) ≤ mass (B x) := calc
    _ = mass ((B x ∩ B y) ∪ (B x ∩ B z)) := (Finset.sum_union hd).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => hw b)
  linarith
```
