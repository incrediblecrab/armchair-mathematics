```lean
def triSrc {S : Type*} {n : ℕ} (a : S) (p : Fin n → S) (i : Fin n) : S :=
  (Fin.cons a p : Fin (n + 1) → S) i.castSucc

def triLast {S : Type*} {n : ℕ} (a : S) (p : Fin n → S) : S :=
  (Fin.cons a p : Fin (n + 1) → S) (Fin.last n)

theorem triSrc_cons_zero {S : Type*} {n : ℕ} (a b : S) (p : Fin n → S) :
    triSrc a (Fin.cons b p) 0 = a := by
  change (Fin.cons a (Fin.cons b p) : Fin (n + 2) → S) 0 = a
  simp

theorem triSrc_cons_succ {S : Type*} {n : ℕ} (a b : S) (p : Fin n → S) (i : Fin n) :
    triSrc a (Fin.cons b p) i.succ = triSrc b p i := by
  change (Fin.cons a (Fin.cons b p) : Fin (n + 2) → S) i.castSucc.succ = _
  rw [Fin.cons_succ]
  rfl

theorem triLast_cons {S : Type*} {n : ℕ} (a b : S) (p : Fin n → S) :
    triLast a (Fin.cons b p) = triLast b p := by
  change (Fin.cons a (Fin.cons b p) : Fin (n + 2) → S) (Fin.last n).succ = _
  rw [Fin.cons_succ]
  rfl

theorem tri_sum_cons {S R : Type*} [Fintype S] [AddCommMonoid R] {n : ℕ}
    (g : (Fin (n + 1) → S) → R) :
    (∑ p, g p) = ∑ b : S, ∑ p : Fin n → S, g (Fin.cons b p) := by
  classical
  let E : (S × (Fin n → S)) ≃ (Fin (n + 1) → S) :=
    { toFun := fun q => Fin.cons q.1 q.2
      invFun := fun p => (p 0, fun i => p i.succ)
      left_inv := by rintro ⟨b, p⟩; simp
      right_inv := by
        intro p
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  calc
    _ = ∑ q : S × (Fin n → S), g (E q) := (Equiv.sum_comp E g).symm
    _ = _ := by rw [Fintype.sum_prod_type] <;> rfl

theorem tri_walk_expansion {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    {n : ℕ} (A : Fin n → Matrix S S R) (a b : S) :
    (List.ofFn A).prod a b =
      ∑ p : Fin n → S, (∏ i, A i (triSrc a p i) (p i)) *
        (if triLast a p = b then 1 else 0) := by
  classical
  induction n generalizing a b with
  | zero => simp [triLast, Matrix.one_apply]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    conv_rhs => rw [tri_sum_cons]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro p _
    rw [Fin.prod_univ_succ]
    simp only [triSrc_cons_zero, triSrc_cons_succ, triLast_cons, Fin.cons_zero,
      Fin.cons_succ, mul_assoc]

theorem tri_walk_contract {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    {r : ℕ} (D : Matrix (Fin r) (Fin r) R → R)
    (hD : ∀ M, (∑ e : Fin r → Bool, ∏ i, ∑ k, if e k then M i k else 0) = D M)
    (A : Fin r → Fin r → Matrix S S R) (a b : S) :
    (∑ e : Fin r → Bool, (List.ofFn (fun i => (fun s t =>
        ∑ k, if e k then A i k s t else 0 : Matrix S S R))).prod a b) =
      ∑ p : Fin r → S with triLast a p = b, D (fun i k => A i k (triSrc a p i) (p i)) := by
  classical
  simp_rw [tri_walk_expansion]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : triLast a p = b
  · simpa only [h, if_true, mul_one] using hD (fun i k => A i k (triSrc a p i) (p i))
  · simp [h]

#check Fintype.card_le_of_injective
#check Fintype.card_le_iff
#check Fintype.card_congr
#check Finset.card_attach
#check Finset.orderIsoOfFin
#check Matrix.det_zero_of_row_eq_zero
#check Fin.induction
#check Finset.card_le_card_of_injOn
```
