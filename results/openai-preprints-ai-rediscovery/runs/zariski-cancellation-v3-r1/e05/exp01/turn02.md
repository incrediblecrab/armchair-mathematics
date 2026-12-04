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
  exact Equiv.sum_comp (Equiv.addLeft x) (fun y => if f y = f x then (1 : ℕ) else 0)

private theorem fs_collision_obstruction {V K : Type} [Fintype V] [AddCommGroup V]
    [DecidableEq K] (f : V → K) (N : ℕ)
    (hu : ∀ c, fsFiber f c = N) (hN : N < Fintype.card V)
    (hlower : ∀ h, N ≤ fsHits f h) : False := by
  classical
  have hzero : N < fsHits f 0 := by simpa [fsHits] using hN
  have hlt : (∑ _h : V, N) < ∑ h : V, fsHits f h :=
    Finset.sum_lt_sum (fun h _ => hlower h) ⟨0, Finset.mem_univ _, hzero⟩
  rw [fs_collision_sum] at hlt
  simp only [hu, lt_self_iff_false] at hlt

private theorem fs_linear_fibers {K V : Type} [Field K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Fintype V]
    (L : V →ₗ[K] K) (hL : L ≠ 0) (c : K) :
    fsFiber L c = fsFiber L 0 := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, L u ≠ 0 := by
    by_contra! h
    exact hL (LinearMap.ext h)
  let a := (c / L u) • u
  have ha : L a = c := by simp [a, smul_eq_mul, hu]
  unfold fsFiber
  calc
    _ = ∑ x : V, if L (a + x) = c then 1 else 0 :=
      (Equiv.sum_comp (Equiv.addLeft a) (fun y => if L y = c then (1 : ℕ) else 0)).symm
    _ = _ := by simp only [map_add, ha, add_eq_left]

private theorem fs_linear_fiber_size {K V : Type} [Field K] [DecidableEq K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V]
    (L : V →ₗ[K] K) (hL : L ≠ 0) (c : K) :
    Fintype.card K * fsFiber L c = Fintype.card V := by
  have h := fs_partition (L : V → K)
  simp only [fs_linear_fibers L hL, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h ⊢
  exact h

#check Fintype.one_lt_card
#check Fintype.one_lt_card_iff_nontrivial
#check Nat.eq_of_mul_eq_mul_left
#check Polynomial.algEquivAevalXAddC
#check MvPolynomial.map_bind₁
```
