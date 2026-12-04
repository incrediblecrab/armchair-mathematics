```lean
#check Matrix.det_apply
#check Matrix.det_apply'
#check Matrix.rank_mul_le_left
#check Matrix.rank_mul_le_right
#check Matrix.rank_le_card_width
#check Matrix.rank_le_card_height
#check Matrix.rank_one
#check Matrix.mulVec_injective_iff_isUnit
#check Matrix.exists_mulVec_eq_zero_iff
#check Matrix.det_ne_zero_of_left_inverse
#check Finset.prod_add
#check Fintype.prod_sum_type
#check Finset.prod_mul_distrib
#check Finset.mul_sum
#check Finset.sum_mul
#check Finset.card_powerset
#check Fintype.card_finset
#check Matrix.det_fromBlocks_zero₂₁
#check Matrix.det_fromBlocks_zero₁₂

-- For a difference matrix of a circuit graph, the i-th multiplication
-- contributes just one scalar depending on the first point.  Consequently
-- every determinant term uses squarefree products of those scalars.
theorem lbProdExpand {I F : Type} [DecidableEq I] [CommRing F]
    (s : Finset I) (a c b : I → F) :
    (∏ i ∈ s, (a i * c i + b i)) =
      ∑ t ∈ s.powerset, (∏ i ∈ t, a i) *
        ((∏ i ∈ t, c i) * ∏ i ∈ s \ t, b i) := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_mul_distrib, mul_assoc]

theorem lbSepCard {P J F : Type} [Fintype P] [Fintype J] [Field F]
    (a : P → J → F) (b : J → P → F)
    (hoff : ∀ p q : P, p ≠ q → (∑ j, a p j * b j q) = 0)
    (hon : ∀ p : P, (∑ j, a p j * b j p) ≠ 0) :
    Fintype.card P ≤ Fintype.card J := by
  classical
  let L : Matrix P J F := Matrix.of a
  let R : Matrix J P F := Matrix.of fun j q => b j q / (∑ i, a q i * b i q)
  have he : L * R = 1 := by
    ext p q
    change (∑ j, a p j * (b j q / _)) = _
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    by_cases h : p = q
    · subst q
      simp [hon]
    · simp [hoff p q h, Matrix.one_apply, h]
  calc
    Fintype.card P = (1 : Matrix P P F).rank := by simp
    _ = (L * R).rank := by rw [he]
    _ ≤ L.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card J := Matrix.rank_le_card_width _

-- The intended nonzero diagonal comes from the Jacobian on the simple
-- fibers. The bound below does not depend on the number of linear rows.
#check Polynomial.card_roots
#check Polynomial.card_roots'
#check Polynomial.natDegree_X_pow_sub_C
#check Polynomial.Separable.nodup_roots
#check Polynomial.Splits.natDegree_eq_card_roots
#check Matrix.det_updateRow_add
#check Matrix.det_updateRow_smul
#check Matrix.det_zero_of_row_eq_zero
```
