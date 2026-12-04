```lean
namespace SliceCounting

private def fiber {V K : Type} [Fintype V] [DecidableEq K]
    (f : V → K) (c : K) : ℕ :=
  ∑ x : V, if f x = c then 1 else 0

private def hits {V K : Type} [Fintype V] [AddCommGroup V] [DecidableEq K]
    (f : V → K) (h : V) : ℕ :=
  ∑ x : V, if f (x + h) = f x then 1 else 0

private theorem partition {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (f : V → K) : (∑ c : K, fiber f c) = Fintype.card V := by
  classical
  unfold fiber
  rw [Finset.sum_comm]
  simp

private theorem collision_sum {V K : Type} [Fintype V] [AddCommGroup V]
    [DecidableEq K] (f : V → K) :
    (∑ h : V, hits f h) = ∑ x : V, fiber f (f x) := by
  classical
  unfold hits fiber
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  exact Equiv.sum_comp (Equiv.addLeft x) (fun y => if f y = f x then (1 : ℕ) else 0)

private theorem linear_size {K V : Type} [Field K] [DecidableEq K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V]
    (L : V →ₗ[K] K) (hL : L ≠ 0) (c : K) :
    Fintype.card K * fiber L c = Fintype.card V := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, L u ≠ 0 := by
    by_contra! h
    exact hL (LinearMap.ext h)
  have he (k : K) : fiber L k = fiber L 0 := by
    let a := (k / L u) • u
    have ha : L a = k := by simp [a, smul_eq_mul, hu]
    unfold fiber
    calc
      _ = ∑ x : V, if L (a + x) = k then 1 else 0 :=
        (Equiv.sum_comp (Equiv.addLeft a) (fun y => if L y = k then (1 : ℕ) else 0)).symm
      _ = _ := by simp only [map_add, ha, add_eq_left]
  have h := partition (L : V → K)
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h ⊢
  exact h

theorem uniform_quadratic_has_radical_shift
    {K V : Type} [Field K] [DecidableEq K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V]
    (f : V → K) (B : V → V →ₗ[K] K) (t : V → K)
    (hshift : ∀ x h, f (x + h) = f x + B h x + t h)
    (N : ℕ) (hu : ∀ c, (∑ x : V, if f x = c then 1 else 0) = N) :
    ∃ h, B h = 0 ∧ t h ≠ 0 := by
  classical
  change ∀ c, fiber f c = N at hu
  have hsize := partition f
  simp only [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsize
  have hV : 0 < Fintype.card V := Fintype.card_pos
  have hN : 0 < N := by
    by_contra! h
    have hz : N = 0 := by omega
    rw [hz, Nat.mul_zero] at hsize
    omega
  have hlt : N < Fintype.card V := by
    calc
      N = 1 * N := by simp
      _ < Fintype.card K * N := Nat.mul_lt_mul_of_pos_right Fintype.one_lt_card hN
      _ = _ := hsize
  by_contra! hbad
  have hlower (h : V) : N ≤ hits f h := by
    by_cases hB : B h = 0
    · have ht := hbad h hB
      simpa [hits, hshift, hB, ht] using hlt.le
    · have hh : hits f h = fiber (B h) (-t h) := by
        unfold hits fiber
        apply Finset.sum_congr rfl
        intro x _
        have he : f (x + h) = f x ↔ B h x = -t h := by
          rw [hshift]
          constructor <;> intro e <;> linear_combination e
        simp only [he]
      rw [hh]
      exact (Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := K))
        (hsize.trans (linear_size (B h) hB (-t h)).symm)).le
  have hzero : N < hits f 0 := by simpa [hits] using hlt
  have hcoll : (∑ _h : V, N) < ∑ h : V, hits f h :=
    Finset.sum_lt_sum (fun h _ => hlower h) ⟨0, Finset.mem_univ _, hzero⟩
  rw [collision_sum] at hcoll
  simp only [hu, lt_self_iff_false] at hcoll

end SliceCounting
```
