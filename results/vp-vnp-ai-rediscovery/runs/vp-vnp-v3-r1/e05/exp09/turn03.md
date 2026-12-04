```lean
def triEntry {R : Type*} {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) R)
    (j i : Fin n) : R :=
  if i < j then A i 0 0 else if i = j then A i 0 1 else A i 1 1

theorem tri_prod_entries {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Fin n → Matrix (Fin 2) (Fin 2) R) (hA : ∀ i, A i 1 0 = 0) :
    (List.ofFn A).prod 0 0 = ∏ i, A i 0 0 ∧
    (List.ofFn A).prod 0 1 = ∑ j, ∏ i, triEntry A j i := by
  classical
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    let B : Fin n → Matrix (Fin 2) (Fin 2) R := fun i => A i.castSucc
    obtain ⟨hb0, hb1⟩ := ih B (fun i => hA i.castSucc)
    have hp : (List.ofFn A).prod = (List.ofFn B).prod * A (Fin.last n) := by
      rw [List.ofFn_succ' A]
      simp [List.concat_eq_append, B]
    have hold (j : Fin n) :
        (∏ i, triEntry A j.castSucc i) =
          (∏ i, triEntry B j i) * A (Fin.last n) 1 1 := by
      rw [Fin.prod_univ_castSucc]
      have h := Fin.castSucc_lt_last j
      simp [triEntry, B, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj,
        not_lt.mpr h.le, ne_of_gt h]
    have hlast : (∏ i, triEntry A (Fin.last n) i) =
        (∏ i, B i 0 0) * A (Fin.last n) 0 1 := by
      rw [Fin.prod_univ_castSucc]
      simp [triEntry, Fin.castSucc_lt_last, B]
    constructor
    · rw [hp, Matrix.mul_apply, Fin.sum_univ_two, hb0, hA, Fin.prod_univ_castSucc]
      simp [B]
    · rw [hp, Matrix.mul_apply, Fin.sum_univ_two, hb0, hb1,
        Fin.sum_univ_castSucc (fun j => ∏ i, triEntry A j i)]
      simp only [hold, hlast, ← Finset.sum_mul]
      exact add_comm _ _

noncomputable def triLin {R : Type*} [CommSemiring R] {r : ℕ}
    (A : Fin r → Fin r → Matrix (Fin 2) (Fin 2) R) (e : Fin r → Bool) (i : Fin r) :
    Matrix (Fin 2) (Fin 2) R :=
  fun a b => ∑ k, if e k then A i k a b else 0

def triTransitionMatrix {R : Type*} {r : ℕ}
    (A : Fin r → Fin r → Matrix (Fin 2) (Fin 2) R) (j : Fin r) :
    Matrix (Fin r) (Fin r) R :=
  fun i k => triEntry (fun m => A m k) j i

theorem tri_expand_forms {R : Type*} [CommSemiring R] {r : ℕ}
    (A : Fin r → Fin r → Matrix (Fin 2) (Fin 2) R) (hA : ∀ i k, A i k 1 0 = 0) :
    (∑ e : Fin r → Bool, (List.ofFn (triLin A e)).prod 0 1) =
      ∑ j, ∑ e : Fin r → Bool, ∏ i, ∑ k,
        if e k then triTransitionMatrix A j i k else 0 := by
  classical
  have he (e : Fin r → Bool) (j i : Fin r) :
      triEntry (triLin A e) j i =
        ∑ k, if e k then triTransitionMatrix A j i k else 0 := by
    by_cases h : i < j <;> by_cases h' : i = j <;>
      simp [triEntry, triLin, triTransitionMatrix, h, h']
  calc
    _ = ∑ e : Fin r → Bool, ∑ j, ∏ i, triEntry (triLin A e) j i := by
      apply Finset.sum_congr rfl
      intro e _
      exact (tri_prod_entries (triLin A e) (fun i => by simp [triLin, hA])).2
    _ = ∑ j, ∑ e : Fin r → Bool, ∏ i, triEntry (triLin A e) j i := Finset.sum_comm
    _ = _ := by simp_rw [he]
```
