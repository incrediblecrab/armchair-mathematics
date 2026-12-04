```lean
namespace LBGeom

structure Aff (K H : Type) where
  bias : K
  wt : H → K

noncomputable def realize {K H I : Type} [Field K] [Fintype H] (a : Aff K H)
    (Y : H → MvPolynomial I K) : MvPolynomial I K :=
  C a.bias + ∑ h, C (a.wt h) * Y h

def lin {K H : Type} [Field K] [Fintype H] (a : Aff K H) (v : H → K) : K :=
  ∑ h, a.wt h * v h

theorem affine_diff {K H I : Type} [Field K] [Fintype H] (a : Aff K H)
    (Y : H → MvPolynomial I K) (p t : I → K) :
    eval p (realize a Y) - eval t (realize a Y) =
      lin a (fun h => eval p (Y h) - eval t (Y h)) := by
  simp only [realize, lin, map_add, map_sum, map_mul, eval_C, mul_sub,
    Finset.sum_sub_distrib]
  ring

noncomputable def dir {K I : Type} [Field K] [Fintype I] (p v : I → K)
    (f : MvPolynomial I K) : K :=
  ∑ i, eval p (pderiv i f) * v i

theorem dir_X {K I : Type} [Field K] [Fintype I] (p v : I → K) (j : I) :
    dir p v (X j) = v j := by
  classical
  unfold dir
  rw [Finset.sum_eq_single j]
  · simp [pderiv_X]
  · intro i _ hij
    simp [pderiv_X, Pi.single_eq_of_ne hij.symm]
  · simp

theorem dir_C {K I : Type} [Field K] [Fintype I] (p v : I → K) (a : K) :
    dir p v (C a) = 0 := by simp [dir]

theorem dir_add {K I : Type} [Field K] [Fintype I] (p v : I → K)
    (f g : MvPolynomial I K) : dir p v (f + g) = dir p v f + dir p v g := by
  simp [dir, add_mul, Finset.sum_add_distrib]

theorem dir_mul {K I : Type} [Field K] [Fintype I] (p v : I → K)
    (f g : MvPolynomial I K) : dir p v (f * g) =
      eval p f * dir p v g + eval p g * dir p v f := by
  simp only [dir, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem dir_sum {K I H : Type} [Field K] [Fintype I] [Fintype H] (p v : I → K)
    (Y : H → MvPolynomial I K) : dir p v (∑ h, Y h) = ∑ h, dir p v (Y h) := by
  simp only [dir, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem dir_aff {K H I : Type} [Field K] [Fintype H] [Fintype I] (a : Aff K H)
    (Y : H → MvPolynomial I K) (p v : I → K) :
    dir p v (realize a Y) = lin a (fun h => dir p v (Y h)) := by
  simp [realize, lin, dir_add, dir_C, dir_sum, dir_mul]

theorem lin_congr_earlier {K I : Type} [Field K] [Fintype I] {q : ℕ}
    (a : Aff K (I ⊕ Fin q)) (t : Fin q) (ha : ∀ j, t ≤ j → a.wt (.inr j) = 0)
    {v w : I ⊕ Fin q → K} (hi : ∀ i, v (.inl i) = w (.inl i))
    (hj : ∀ j < t, v (.inr j) = w (.inr j)) : lin a v = lin a w := by
  unfold lin
  apply Finset.sum_congr rfl
  rintro (i | j) _
  · rw [hi]
  · by_cases h : j < t
    · rw [hj j h]
    · simp [ha j (le_of_not_gt h)]

theorem dir_X_pow {K I : Type} [Field K] [Fintype I] (p v : I → K) (i : I) (m : ℕ) :
    dir p v ((X i)^m) = ((m : K) * p i ^ (m-1)) * v i := by
  induction m with
  | zero => simp [dir]
  | succ m ih =>
    rw [pow_succ, dir_mul, dir_X, ih, map_pow, eval_X]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      ring

end LBGeom

#check Polynomial.natDegree_eq_card_roots'
#check Polynomial.Splits.natDegree_eq_card_roots
#check Polynomial.Splits.natDegree_eq_card_roots'
#check Polynomial.Separable.nodup_roots
#check IsAlgClosed.splits
#check Polynomial.mem_roots
#check Polynomial.derivative_X_pow
#check Matrix.isUnit_iff_isUnit_det
#check Matrix.det_transpose
#check Matrix.mulVec_sub
#check Matrix.mulVec_zero
#check Pi.sub_apply
```
