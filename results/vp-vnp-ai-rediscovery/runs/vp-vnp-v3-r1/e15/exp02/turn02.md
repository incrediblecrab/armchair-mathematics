```lean
theorem flow_readout {V E I : Type} [Fintype E] [Fintype I]
    (o : E) (q : E → MvPolynomial V (ZMod 2))
    (H : I → E → MvPolynomial V (ZMod 2)) (t : I → Equiv.Perm E)
    (h : ∀ e, e ≠ o → q e = ∑ i, (H i e + H i (t i e))) :
    (∑ e, q e) = q o + ∑ i, (H i o + H i (t i o)) := by
  classical
  let D (e : E) := ∑ i, (H i e + H i (t i e))
  have hz : (∑ e, D e) = 0 := by
    dsimp only [D]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    have ht : (∑ e, H i (t i e)) = ∑ e, H i e :=
      Equiv.sum_comp (t i) (H i)
    rw [Finset.sum_add_distrib, ht, CharTwo.add_self_eq_zero]
  calc
    (∑ e, q e) = ∑ e, (q e + D e) := by
      rw [Finset.sum_add_distrib, hz, add_zero]
    _ = q o + D o := by
      apply Finset.sum_eq_single o
      · intro e _ he
        change q e + (∑ i, (H i e + H i (t i e))) = 0
        rw [h e he, CharTwo.add_self_eq_zero]
      · simp

def flowMix {R : Type*} [CommRing R] {r : ℕ} (x z : Fin r → R)
    (k : ℕ) (j : Fin r) : R :=
  if j.val < k then x j + z j else 1 + z j

def flowU {R : Type*} [CommRing R] {r : ℕ} (x z : Fin r → R) (i : Fin r) : R :=
  (1 + x i) * ∏ j ∈ Finset.univ.erase i, flowMix x z i.val j

theorem flow_adj {R : Type*} [CommRing R] [CharP R 2] {r : ℕ}
    (x z : Fin r → R) (i : Fin r) :
    (∏ j, flowMix x z i.val j) + (∏ j, flowMix x z (i.val+1) j) =
      flowU x z i := by
  classical
  let s := (Finset.univ : Finset (Fin r)).erase i
  have hs : (∏ j ∈ s, flowMix x z (i.val+1) j) = ∏ j ∈ s, flowMix x z i.val j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hn : j ≠ i := (Finset.mem_erase.mp hj).1
    have hn' : j.val ≠ i.val := fun h => hn (Fin.ext h)
    have hh : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp only [flowMix, hh]
  have split (k : ℕ) : (∏ j, flowMix x z k j) =
      (∏ j ∈ s, flowMix x z k j) * flowMix x z k i :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  have hx : flowMix x z i.val i + flowMix x z (i.val+1) i = 1 + x i := by
    simp only [flowMix, lt_irrefl, if_false, Nat.lt_succ_self, if_true]
    calc
      1 + z i + (x i + z i) = (1 + x i) + (z i + z i) := by ac_rfl
      _ = 1 + x i := by rw [CharTwo.add_self_eq_zero, add_zero]
  rw [split i.val, split (i.val+1), hs, ← mul_add, hx, mul_comm]
  rfl

theorem flow_telescope {R : Type*} [CommRing R] [CharP R 2]
    (c : ℕ → R) (n : ℕ) :
    (∑ i : Fin n, (c i.val + c (i.val+1))) = c 0 + c n := by
  induction n with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, (c i.val + c (i.val+1))) + (c n + c (n+1)) = _
    rw [ih]
    calc
      c 0 + c n + (c n + c (n+1)) = c 0 + (c n + c n) + c (n+1) := by ac_rfl
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

theorem flow_product_eq {R : Type*} [CommRing R] [CharP R 2] {r : ℕ}
    (x z : Fin r → R) :
    (∑ i, flowU x z i) = (∏ j, (1+z j)) + ∏ j, (x j + z j) := by
  let c := fun k : ℕ => ∏ j, flowMix x z k j
  calc
    (∑ i, flowU x z i) = ∑ i : Fin r, (c i.val + c (i.val+1)) :=
      Finset.sum_congr rfl fun i _ => (flow_adj x z i).symm
    _ = c 0 + c r := flow_telescope c r
    _ = _ := by simp [c, flowMix, fun j : Fin r => j.isLt]

theorem flow_product_step {R : Type*} [CommRing R] [CharP R 2] {r : ℕ}
    (x z w : Fin r → R) (i : Fin r) (hs : ∀ j, j ≠ i → w j = z j)
    (hi : w i = z i + 1) :
    z i * flowU x z i + w i * flowU x w i = flowU x z i := by
  have hU : flowU x w i = flowU x z i := by
    unfold flowU
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp only [flowMix, hs j (Finset.mem_erase.mp hj).1]
  rw [hU, hi, ← add_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, one_mul]
```
