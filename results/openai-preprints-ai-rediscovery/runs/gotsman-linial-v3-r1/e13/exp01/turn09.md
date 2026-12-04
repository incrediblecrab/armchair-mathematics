```lean
-- A permutation used to randomize a subtree must act on leaves, not
-- independently on pair coefficients. Uniform leaf permutations suffice.
private theorem dyMovePair {α : Type*} [DecidableEq α] (i j a b : α)
    (hij : i ≠ j) (hab : a ≠ b) :
    ∃ τ : Equiv.Perm α, τ i = a ∧ τ j = b := by
  let e := Equiv.swap i a
  have hi : e i = a := Equiv.swap_apply_left _ _
  have hj : e j ≠ a := fun h => hij (e.injective (hi.trans h.symm))
  refine ⟨e.trans (Equiv.swap (e j) b), ?_, ?_⟩
  · change Equiv.swap (e j) b (e i) = a
    rw [hi]
    exact Equiv.swap_apply_of_ne_of_ne hj.symm hab
  · exact Equiv.swap_apply_left _ _

private theorem dyPermPairSum {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → α → ℝ) (i j a b : α) (hij : i ≠ j) (hab : a ≠ b) :
    (∑ π : Equiv.Perm α, A (π i) (π j)) =
      ∑ π : Equiv.Perm α, A (π a) (π b) := by
  classical
  obtain ⟨τ, hi, hj⟩ := dyMovePair i j a b hij hab
  let R : Equiv.Perm α ≃ Equiv.Perm α :=
    ⟨fun π => τ.trans π, fun π => τ.symm.trans π,
      fun π => by ext x; simp, fun π => by ext x; simp⟩
  have h := R.sum_comp (fun π => A (π i) (π j))
  simpa only [R, Equiv.coe_fn_mk, Equiv.trans_apply, hi, hj] using h.symm

private theorem dyPermJensen {G : Type*} [Fintype G]
    (v : G → ℝ) (u b : ℝ) (hm : (∑ g, v g) = (Fintype.card G : ℝ)*b) :
    (Fintype.card G : ℝ)*(u-b)^2 ≤ ∑ g, (u-v g)^2 := by
  have he (g : G) : (u-v g)^2 =
      (u-b)^2 + (v g-b)^2 - (2*(u-b))*(v g-b) := by ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm, sub_self,
    mul_zero, sub_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun g _ => sq_nonneg (v g-b))

theorem dyTreePermutationLoss {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → α → ℝ) (a b : α) (hab : a ≠ b) :
    ∃ (c : ℝ) (π : Equiv.Perm α),
      (∑ i, ∑ j, if i = j then 0 else (A i j-c)^2) ≤
        ∑ i, ∑ j, (A i j - A (π i) (π j))^2 := by
  classical
  let N : ℝ := Fintype.card (Equiv.Perm α)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm α))
  let c := (∑ π : Equiv.Perm α, A (π a) (π b)) / N
  let L (i j : α) : ℝ := if i = j then 0 else (A i j-c)^2
  let D (π : Equiv.Perm α) (i j : α) := (A i j-A (π i) (π j))^2
  have one (i j : α) : N*L i j ≤ ∑ π, D π i j := by
    by_cases hij : i = j
    · simp only [L, if_pos hij, mul_zero]
      exact Finset.sum_nonneg fun π _ => sq_nonneg _
    · simp only [L, if_neg hij]
      apply dyPermJensen (fun π : Equiv.Perm α => A (π i) (π j))
      rw [dyPermPairSum A i j a b hij hab]
      change _ = N * (_ / N)
      field_simp [hN.ne']
  have hs : N*(∑ i, ∑ j, L i j) ≤ ∑ π, ∑ i, ∑ j, D π i j := by
    calc
      _ = ∑ i, ∑ j, N*L i j := by simp only [Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, ∑ π, D π i j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => one i j
      _ = ∑ i, ∑ π, ∑ j, D π i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  refine ⟨c, ?_⟩
  change ∃ π, (∑ i, ∑ j, L i j) ≤ ∑ i, ∑ j, D π i j
  by_contra! h
  have ht : (∑ π, ∑ i, ∑ j, D π i j) <
      ∑ _π : Equiv.Perm α, (∑ i, ∑ j, L i j) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun π _ => h π
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  exact (not_lt_of_ge hs) ht
```
