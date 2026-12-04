```lean
open Set Matrix
open scoped BigOperators

private theorem cmp_all {X I : Type*} [TopologicalSpace X] {H : I → X → Prop}
    (h : ∀ i, IsClosed {x | H i x}) : IsClosed {x | ∀ i, H i x} := by
  simpa only [Set.setOf_forall] using isClosed_iInter h

private theorem cmp_psd_closed (n : ℕ) :
    IsClosed {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} := by
  have heq : {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} =
      {M | ∀ i j, M j i = M i j} ∩
        {M | ∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i * ∑ j, M i j * x j} := by
    ext M
    rw [Set.mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨h, hx⟩
      exact ⟨fun i j => by simpa using h.apply i j,
        fun x => by simpa [dotProduct, Matrix.mulVec] using hx x⟩
    · rintro ⟨h, hx⟩
      exact ⟨by ext i j; simpa using h i j,
        fun x => by simpa [dotProduct, Matrix.mulVec] using hx x⟩
  rw [heq]
  apply IsClosed.inter
  · exact cmp_all fun i => cmp_all fun j => isClosed_eq (by fun_prop) (by fun_prop)
  · exact cmp_all fun x => isClosed_le continuous_const (by fun_prop)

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
  have Hs : A i k j = A i j k := by simpa using (hp i).isHermitian.apply j k
  simp [Matrix.det_fin_two, Matrix.submatrix, f, Hs] at H
  have H' := mul_le_mul (hd j) (hd k) ((hp i).diag_nonneg (i := k)) (by norm_num : (0 : ℝ) ≤ 1)
  constructor <;> nlinarith [sq_nonneg (A i j k + 1), sq_nonneg (A i j k - 1)]

theorem cmp_compact (m n : ℕ) : IsCompact (cmpTuples m n) := by
  have box : IsCompact {A : Fin m → Matrix (Fin n) (Fin n) ℝ |
      ∀ i j k, A i j k ∈ Set.Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
      isCompact_pi_infinite fun _ => isCompact_Icc
  apply box.of_isClosed_subset _ (fun _ h i j k => cmp_tuple_bound h i j k)
  change IsClosed ({A : Fin m → Matrix (Fin n) (Fin n) ℝ | ∀ i, (A i).PosSemidef} ∩
    {A | ∑ i, A i = 1})
  exact (cmp_all fun i => (cmp_psd_closed n).preimage (continuous_apply i)).inter
    (isClosed_eq (by fun_prop) continuous_const)

#check Matrix.continuous_det
#check IsCompact.isClosedEmbedding_subtypeVal
#check isCompact_iff_compactSpace
#check Set.disjoint_left
#check IsClosed.preimage
#check IsClosed.biUnion_finset
#check Finset.isClosed_biUnion
#check Matrix.PosDef.det_pos
#check Matrix.PosSemidef.posDef_iff_det_ne_zero
#check Matrix.IsHermitian.eigenvalues
#check Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg
#check Polynomial.Splits.eq_prod_roots
#check Polynomial.Splits.roots_card
#check Polynomial.Splits.natDegree_eq_card_roots
```
