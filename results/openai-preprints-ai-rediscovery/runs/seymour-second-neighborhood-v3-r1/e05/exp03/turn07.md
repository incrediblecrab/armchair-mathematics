```lean
namespace MaxArcMarginals

structure Cut (V : Type) where
  u : V
  v : V
  L : Finset V
  K : Finset V
  c : ℚ

def Cut.flip {V : Type} (q : Cut V) : Cut V :=
  ⟨q.v, q.u, q.K, q.L, q.c⟩

def Blocks {V : Type} [DecidableEq V] (B : V → V → ℚ) (q : Cut V) : Prop :=
  let a := 1 - ∑ l ∈ q.L, B q.v l
  let t := q.c - ∑ k ∈ q.K, ∑ l ∈ q.L, B k l
  0 < a → ∀ j, t * B q.v j + a * (if j = q.u then 1 else 0) ≤
    a * ∑ k ∈ q.K, B k j

def Fits {V : Type} (x : V → ℚ) (q : Cut V) : Prop :=
  q.L = ∅ → q.c * x q.v + 1 ≤ ∑ k ∈ q.K, x k

theorem inverse_margin_bound {V : Type} [Fintype V] (b m : V → ℚ)
    (hb : ∀ i, 0 ≤ b i) (hm : ∀ i, m i ≤ 1) (he : (∑ i, b i * m i) = 1) :
    1 ≤ ∑ i, b i := by
  rw [← he]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hm i) (hb i)

theorem blocks_empty {V : Type} [DecidableEq V] (B : V → V → ℚ) (q : Cut V)
    (he : q.L = ∅) :
    Blocks B q ↔ ∀ j, q.c * B q.v j + (if j = q.u then 1 else 0) ≤
      ∑ k ∈ q.K, B k j := by
  simp [Blocks, he]

theorem row_fits {V : Type} [Fintype V] [DecidableEq V] (B : V → V → ℚ)
    (q : Cut V) (hb : Blocks B q) : Fits (fun i => ∑ j, B i j) q := by
  intro he
  have g := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun j _ => (blocks_empty B q he).mp hb j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at g
  have delta : (∑ j : V, (if j = q.u then (1 : ℚ) else 0)) = 1 := by simp
  rw [delta] at g
  calc
    _ ≤ ∑ j, ∑ k ∈ q.K, B k j := g
    _ = _ := Finset.sum_comm

theorem outer_one {V : Type} {x y : V → ℚ} (hx : ∀ i, 1 ≤ x i)
    (hy : ∀ i, 1 ≤ y i) (i j : V) : 1 ≤ x i * y j := by
  calc
    (1 : ℚ) = 1 * 1 := by norm_num
    _ ≤ x i * y j := mul_le_mul (hx i) (hy j) zero_le_one (zero_le_one.trans (hx i))

theorem outer_blocks {V : Type} [DecidableEq V] (x y : V → ℚ)
    (hx : ∀ i, 1 ≤ x i) (hy : ∀ i, 1 ≤ y i) (q : Cut V) (hf : Fits x q) :
    Blocks (fun i j => x i * y j) q := by
  by_cases he : q.L = ∅
  · apply (blocks_empty _ q he).mpr
    intro j
    have h := mul_le_mul_of_nonneg_right (hf he) (zero_le_one.trans (hy j))
    rw [add_mul, one_mul, mul_assoc, Finset.sum_mul] at h
    have hd : (if j = q.u then (1 : ℚ) else 0) ≤ y j := by
      split
      · exact hy j
      · exact zero_le_one.trans (hy j)
    exact (add_le_add_left hd _).trans h
  · obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hs : x q.v * y l ≤ ∑ j ∈ q.L, x q.v * y j :=
      Finset.single_le_sum (fun j _ => zero_le_one.trans (outer_one hx hy q.v j)) hl
    intro ha
    change 0 < 1 - ∑ j ∈ q.L, x q.v * y j at ha
    exfalso
    linarith [outer_one hx hy q.v l]

theorem all_tests_iff_empty_margins {V T : Type} [Fintype V] [DecidableEq V]
    (q : T → Cut V) :
    (∃ B : V → V → ℚ, (∀ i j, 0 ≤ B i j) ∧
      (∀ i, 1 ≤ ∑ j, B i j) ∧ (∀ j, 1 ≤ ∑ i, B i j) ∧
      ∀ z, Blocks B (q z) ∧ Blocks (fun i j => B j i) (q z).flip) ↔
    ∃ x y : V → ℚ, (∀ i, 1 ≤ x i) ∧ (∀ i, 1 ≤ y i) ∧
      ∀ z, Fits x (q z) ∧ Fits y (q z).flip := by
  constructor
  · rintro ⟨B, _, hx, hy, h⟩
    exact ⟨_, _, hx, hy, fun z =>
      ⟨row_fits B (q z) (h z).1, row_fits (fun i j => B j i) (q z).flip (h z).2⟩⟩
  · rintro ⟨x, y, hx, hy, h⟩
    have hp (i j : V) : 0 ≤ x i * y j := zero_le_one.trans (outer_one hx hy i j)
    refine ⟨fun i j => x i * y j, hp, ?_, ?_, ?_⟩
    · intro i
      exact (outer_one hx hy i i).trans
        (Finset.single_le_sum (fun j _ => hp i j) (Finset.mem_univ i))
    · intro j
      exact (outer_one hx hy j j).trans
        (Finset.single_le_sum (fun i _ => hp i j) (Finset.mem_univ j))
    · intro z
      refine ⟨outer_blocks x y hx hy (q z) (h z).1, ?_⟩
      have ht : (fun i j => x j * y i) = (fun i j => y i * x j) := by
        funext i j
        exact mul_comm _ _
      rw [ht]
      exact outer_blocks y x hy hx (q z).flip (h z).2

end MaxArcMarginals
```
