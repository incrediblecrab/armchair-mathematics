```lean
noncomputable def sampleMean {V : Type*} (W : Finset V) (f : Finset V → ℝ)
    (p : ℝ) : ℝ :=
  ∑ S ∈ W.powerset, p ^ S.card * (1-p) ^ (W.card - S.card) * f S

theorem sampleMean_insert {V : Type*} [DecidableEq V] {W : Finset V} {v : V}
    (hv : v ∉ W) (f : Finset V → ℝ) (p : ℝ) :
    sampleMean (insert v W) f p =
      (1-p) * sampleMean W f p + p * sampleMean W (fun S => f (insert v S)) p := by
  unfold sampleMean
  rw [Finset.sum_powerset_insert hv, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro S hS
    have hc := Finset.card_le_card (Finset.mem_powerset.mp hS)
    rw [Finset.card_insert_of_notMem hv, show W.card+1-S.card = W.card-S.card+1 by omega,
      pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro S hS
    have hvS : v ∉ S := fun h => hv (Finset.mem_powerset.mp hS h)
    rw [Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem hvS,
      Nat.add_sub_add_right, pow_succ]
    ring

noncomputable def deletionSum {V : Type*} [DecidableEq V] (f : Finset V → ℝ)
    (S : Finset V) : ℝ :=
  ∑ v ∈ S, (f S - f (S.erase v))

theorem deletionSum_insert {V : Type*} [DecidableEq V] {S : Finset V} {v : V}
    (hv : v ∉ S) (f : Finset V → ℝ) :
    deletionSum f (insert v S) =
      f (insert v S) - f S + deletionSum (fun T => f (insert v T)) S := by
  unfold deletionSum
  rw [Finset.sum_insert hv, Finset.erase_insert hv]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have huv : u ≠ v := fun e => hv (e ▸ hu)
  rw [Finset.erase_insert_of_ne huv]
```
