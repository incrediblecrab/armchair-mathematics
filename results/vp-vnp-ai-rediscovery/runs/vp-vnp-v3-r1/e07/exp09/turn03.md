```lean
def hcMark {ι R : Type} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (u v : ι) (t : R) : Matrix ι ι R :=
  fun i j => A i j + if i = u ∧ j = v then t else 0

theorem hcMark_det_fin {R : Type} [CommRing R] [CharP R 2] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (u v : Fin (n+1)) (t : R) :
    (hcMark A u v t).det = A.det + t * (A.submatrix u.succAbove v.succAbove).det := by
  classical
  have hminor (k : Fin (n+1)) :
      (hcMark A u v t).submatrix u.succAbove k.succAbove =
        A.submatrix u.succAbove k.succAbove := by
    ext i j
    simp [Matrix.submatrix, hcMark, Fin.succAbove_ne]
  rw [Matrix.det_succ_row _ u, Matrix.det_succ_row A u]
  simp only [hminor, CharTwo.neg_eq (1 : R), one_pow, one_mul, hcMark,
    true_and, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp

theorem hcMark_submatrix_miss {ι κ λ R : Type} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (u v : ι) (t : R) (r : κ → ι) (c : λ → ι)
    (h : ∀ i j, ¬ (r i = u ∧ c j = v)) :
    (hcMark A u v t).submatrix r c = A.submatrix r c := by
  ext i j
  simp [Matrix.submatrix, hcMark, h]

theorem hcMark_submatrix_hit {ι κ R : Type} [DecidableEq ι] [DecidableEq κ] [CommRing R]
    (A : Matrix ι ι R) (u v : ι) (t : R) (r c : κ → ι) (x y : κ)
    (hr : ∀ i, r i = u ↔ i = x) (hc : ∀ j, c j = v ↔ j = y) :
    (hcMark A u v t).submatrix r c = hcMark (A.submatrix r c) x y t := by
  ext i j
  simp [Matrix.submatrix, hcMark, hr, hc]

#check Fin.succAbove_ne
#check Fin.succAbove_zero
#check Fin.zero_succAbove
#check Fin.succ_succAbove_succ
#check Fin.succ_succAbove_zero
#check Fin.cases
#check Fin.cons
#check Finset.equivFin
#check Fintype.equivFinOfCardEq
#check Fintype.card_coe
#check Finset.orderEmbOfFin
#check Equiv.Perm.isCycle_iff_sameCycle
#check Equiv.Perm.IsCycle.zpow_eq
```
