```lean
open Set Matrix
open scoped BigOperators

#check isCompact_univ_pi
#check isCompact_pi_infinite
#check Set.mem_univ_pi
#check isClosed_iInter
#check isClosed_setOf_forall
#check Matrix.IsHermitian.ext
#check Matrix.IsHermitian.apply
#check Matrix.IsHermitian
#check Matrix.conjTranspose_apply
#check Matrix.sum_apply
#check Matrix.one_apply
#check Finset.single_le_sum
#check Finset.single_le_sum_of_canonicallyOrdered
#check IsCompact.elim_finite_subfamily_closed
#check IsCompact.iInter_nonempty
#check IsClosedMap.prod_fst
#check isClosedMap_fst_of_compactSpace
#check IsCompact.isClosed_projection
#check Rat.denseRange_cast
#check DenseRange.piMap

private theorem cmp_psd_closed (n : ℕ) :
    IsClosed {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} := by
  have heq : {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} =
      {M | (∀ i j, M j i = M i j) ∧
        ∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i * ∑ j, M i j * x j} := by
    ext M
    rw [Set.mem_setOf_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨fun i j => by simpa using congrFun (congrFun h i) j,
        fun x => by simpa [dotProduct, Matrix.mulVec] using hx x⟩
    · rintro ⟨h, hx⟩
      exact ⟨by ext i j; simpa using h i j,
        fun x => by simpa [dotProduct, Matrix.mulVec] using hx x⟩
  rw [heq]
  apply IsClosed.inter
  · exact isClosed_setOf_forall fun i => isClosed_setOf_forall fun j => isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_setOf_forall fun x => isClosed_le continuous_const (by fun_prop)

def cmpTuples (m n : ℕ) : Set (Fin m → Matrix (Fin n) (Fin n) ℝ) :=
  {A | (∀ i, (A i).PosSemidef) ∧ ∑ i, A i = 1}

private theorem cmp_tuple_bound {m n} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ cmpTuples m n) (i : Fin m) (j k : Fin n) :
    A i j k ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨hp, hs⟩ := hA
  have hd (l : Fin n) : A i l l ≤ 1 := by
    have H := congrFun (congrFun hs l) l
    simp [Matrix.sum_apply] at H
    exact H ▸ Finset.single_le_sum (f := fun a => A a l l)
      (fun a _ => (hp a).diag_nonneg) (Finset.mem_univ i)
  let f : Fin 2 → Fin n := ![j, k]
  have H := ((hp i).submatrix f).det_nonneg
  have Hs : A i k j = A i j k := by simpa using congrFun (congrFun (hp i).isHermitian j) k
  simp [Matrix.det_fin_two, Matrix.submatrix, f, Hs] at H
  have H' := mul_le_mul (hd j) (hd k) ((hp i).diag_nonneg (i := k)) (by norm_num : (0 : ℝ) ≤ 1)
  constructor <;> nlinarith [sq_nonneg (A i j k + 1), sq_nonneg (A i j k - 1)]
```

