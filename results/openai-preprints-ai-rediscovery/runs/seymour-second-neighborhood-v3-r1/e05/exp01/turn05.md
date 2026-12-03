```lean
namespace PrivateCut

noncomputable def cover {V : Type} [Fintype V] (r : V → V → Prop) (s : Finset V) :
    Finset V := by
  classical
  exact s ∪ s.biUnion (firstNeighbors r)

noncomputable def lost {V : Type} [Fintype V] (r : V → V → Prop) (i d : V) :
    Finset V := by
  classical
  exact cover r (firstNeighbors r i) \ cover r ((firstNeighbors r i).erase d)

noncomputable def priv {V : Type} [Fintype V] (r : V → V → Prop) (i d : V) :
    Finset V := by
  classical
  exact (lost r i d).erase d

theorem mem_priv {V : Type} [Fintype V] (r : V → V → Prop) (i d j : V)
    (hid : r i d) :
    j ∈ priv r i d ↔
      j ≠ d ∧ ¬ r i j ∧ r d j ∧ ∀ t, r i t → r t j → t = d := by
  classical
  simp only [priv, lost, cover, firstNeighbors, Finset.mem_erase, Finset.mem_sdiff,
    Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  grind

theorem card_budget {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (B : V → V → ℚ) (hB : ∀ j k, 0 ≤ B j k)
    (cut : ∀ v u, r v u → ∀ k,
      (if v = k then (1 : ℚ) else 0) + ∑ j ∈ lost r v u, B j k ≤ 2 * B u k)
    (i d : V) (hid : r i d) :
    ((priv r i d).card : ℚ) ≤ 4 * B d d := by
  classical
  have hedge (j : V) (hj : j ∈ priv r i d) : 1 ≤ 2 * B j d := by
    have hdj := ((mem_priv r i d j hid).mp hj).2.2.1
    have hh := cut d j hdj d
    simp only [if_pos rfl] at hh
    linarith [Finset.sum_nonneg (s := lost r d j) (fun t _ => hB t d)]
  have hs : ∑ j ∈ priv r i d, B j d ≤ ∑ j ∈ lost r i d, B j d :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _ => hB j d)
  have hc := cut i d hid d
  have hn : (0 : ℚ) ≤ (if i = d then 1 else 0) := by split <;> norm_num
  calc
    ((priv r i d).card : ℚ) = ∑ _j ∈ priv r i d, (1 : ℚ) := by simp
    _ ≤ ∑ j ∈ priv r i d, 2 * B j d := Finset.sum_le_sum hedge
    _ = 2 * ∑ j ∈ priv r i d, B j d := (Finset.mul_sum ..).symm
    _ ≤ 4 * B d d := by linarith

end PrivateCut

open Matrix in
#check Matrix.det_succ_row_zero
#check Matrix.adjugate_mul
#check Matrix.det_mul
#check Fin.zero_succAbove
#check Finset.sum_sdiff
#check Finset.sum_erase_add
```
