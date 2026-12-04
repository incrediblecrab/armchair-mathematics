```lean
private def fsFiber {V K : Type} [Fintype V] [DecidableEq K]
    (f : V → K) (c : K) : ℕ :=
  ∑ x : V, if f x = c then 1 else 0

private def fsHits {V K : Type} [Fintype V] [AddCommGroup V] [DecidableEq K]
    (f : V → K) (h : V) : ℕ :=
  ∑ x : V, if f (x + h) = f x then 1 else 0

private theorem fs_partition {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (f : V → K) : (∑ c : K, fsFiber f c) = Fintype.card V := by
  classical
  unfold fsFiber
  rw [Finset.sum_comm]
  simp

private theorem fs_collision_sum {V K : Type} [Fintype V] [AddCommGroup V]
    [DecidableEq K] (f : V → K) :
    (∑ h : V, fsHits f h) = ∑ x : V, fsFiber f (f x) := by
  classical
  unfold fsHits fsFiber
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  exact (Equiv.addLeft x).sum_comp (fun y => if f y = f x then (1 : ℕ) else 0)

private theorem fs_collision_obstruction {V K : Type} [Fintype V] [AddCommGroup V]
    [DecidableEq K] (f : V → K) (N : ℕ)
    (hu : ∀ c, fsFiber f c = N) (hN : N < Fintype.card V)
    (hlower : ∀ h, N ≤ fsHits f h) : False := by
  classical
  have hzero : N < fsHits f 0 := by simpa [fsHits] using hN
  have hlt : (∑ _h : V, N) < ∑ h : V, fsHits f h :=
    Finset.sum_lt_sum (fun h _ => hlower h) ⟨0, Finset.mem_univ _, hzero⟩
  rw [fs_collision_sum] at hlt
  simpa only [hu, lt_self_iff_false] using hlt
```
