```lean
namespace LBForward

theorem sweep {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Reach : ℕ → Submodule K A → Prop)
    (idle : ∀ {m W}, Reach m W → Reach (m+1) W)
    (prod : ∀ {m W} {x y : A}, Reach m W → x ∈ W → y ∈ W →
      ∃ T, Reach (m+1) T ∧ W ≤ T ∧ x*y ∈ T)
    (U : Submodule K A) (start : Reach 0 U) (v : ℕ → A) (N : ℕ)
    (hg : ∀ t < N, v t ∈ U ∨
      (∃ i < t, ∃ j < t, v t = v i + v j) ∨
      (∃ i < t, ∃ j < t, v t = v i * v j)) :
    ∃ W, Reach N W ∧ U ≤ W ∧ ∀ t < N, v t ∈ W := by
  have go : ∀ b ≤ N, ∃ W, Reach b W ∧ U ≤ W ∧ ∀ t < b, v t ∈ W := by
    intro b
    induction b with
    | zero =>
      exact fun _ => ⟨U, start, le_rfl, by simp⟩
    | succ b ih =>
      intro hb
      obtain ⟨W, hW, hUW, hv⟩ := ih (by omega)
      have finish (T : Submodule K A) (hT : Reach (b+1) T)
          (hWT : W ≤ T) (hnew : v b ∈ T) :
          ∃ T, Reach (b+1) T ∧ U ≤ T ∧ ∀ t < b+1, v t ∈ T := by
        refine ⟨T, hT, hUW.trans hWT, fun t ht => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | rfl
        · exact hWT (hv t h)
        · exact hnew
      rcases hg b (by omega) with hx | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
      · exact finish W (idle hW) le_rfl (hUW hx)
      · exact finish W (idle hW) le_rfl (he ▸ W.add_mem (hv i hi) (hv j hj))
      · obtain ⟨T, hT, hWT, hxy⟩ := prod hW (hv i hi) (hv j hj)
        exact finish T hT hWT (he ▸ hxy)
  exact go N le_rfl

theorem computes_map {K L J : Type} [Field K] [Field L] (φ : K →+* L)
    {f : MvPolynomial J K} {s : ℕ} (h : Computes f s) :
    Computes (MvPolynomial.map φ f) s := by
  obtain ⟨l, hl, o, ho, hout⟩ := h
  refine ⟨fun i => MvPolynomial.map φ (l i), ?_, o, ho, congrArg _ hout⟩
  intro t ht
  rcases hl t ht with ⟨j, hx⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · exact Or.inl ⟨j, by simp [hx]⟩
  · exact Or.inr (Or.inl ⟨φ a, by simp [ha]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [he]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [he]⟩))

end LBForward

#check Matrix.det_apply'
#check Matrix.det_apply
#check Finset.prod_add
#check Finset.prod_add'
#check Fintype.prod_sum_type
#check Finset.prod_mul_distrib
#check Matrix.mul_apply
#check Matrix.rank_mul_le_left
#check Matrix.rank_mul_le_right
#check Matrix.rank_le_card_width
#check Matrix.rank_diagonal
#check Matrix.rank_one
#check Matrix.det_ne_zero_of_right_inverse
#check Matrix.mulVec_injective_iff_isUnit
#check Matrix.nonsing_inv_apply_not_isUnit
#check Matrix.eq_zero_of_mulVec_eq_zero
#check Polynomial.card_rootSet
#check Polynomial.card_roots
#check Polynomial.natDegree_X_pow_sub_C
#check Polynomial.separable_X_pow_sub_C
#check Polynomial.separable_iff_derivative_ne_zero
```
