```lean
open scoped Classical

def walkBit {R : Type} [CommRing R] (b : Bool) : R := if b then 1 else 0

theorem walk_signed_filter {R I K : Type} [CommRing R] [Fintype I] [Fintype K]
    (v : K → I) :
    (∑ e : I → Bool, (∏ i, ((2 : R) * walkBit (e i) - 1)) *
      (∏ k, (walkBit (e (v k)) : R))) =
      if Function.Surjective v then 1 else 0 := by
  classical
  let s (b : Bool) : R := 2 * walkBit b - 1
  change (∑ e : I → Bool, (∏ i, s (e i)) * (∏ k, (walkBit (e (v k)) : R))) = _
  by_cases hv : Function.Surjective v
  · rw [if_pos hv, Finset.sum_eq_single (fun _ => true)]
    · simp [s, walkBit]
    · intro e _ he
      by_cases hall : ∀ i, e i = true
      · exact (he (funext hall)).elim
      · obtain ⟨i, hi⟩ : ∃ i, e i ≠ true := by simpa [not_forall] using hall
        obtain ⟨k, hk⟩ := hv i
        apply mul_eq_zero_of_right
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        cases hb : e i <;> simp_all [walkBit]
    · simp
  · rw [if_neg hv]
    obtain ⟨i, hi⟩ : ∃ i, ∀ k, v k ≠ i := by
      by_contra! h
      exact hv h
    let flip (e : I → Bool) := Function.update e i (!e i)
    have split (e : I → Bool) : (∏ j, s (e j)) =
        s (e i) * ∏ j ∈ Finset.univ.erase i, s (e j) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    apply Finset.sum_ninvolution flip
    · intro e
      have hm : (∏ k, (walkBit (flip e (v k)) : R)) =
          ∏ k, (walkBit (e (v k)) : R) := by
        apply Finset.prod_congr rfl
        intro k _
        simp [flip, Function.update_of_ne (hi k)]
      have hw : (∏ j, s (flip e j)) = -(∏ j, s (e j)) := by
        rw [split (flip e), split e]
        have hr : (∏ j ∈ Finset.univ.erase i, s (flip e j)) =
            ∏ j ∈ Finset.univ.erase i, s (e j) := by
          apply Finset.prod_congr rfl
          intro j hj
          simp [flip, Function.update_of_ne (Finset.mem_erase.mp hj).1]
        have hn : s (flip e i) = -s (e i) := by
          cases hb : e i <;> simp [flip, s, walkBit, hb] <;> ring
        rw [hr, hn, neg_mul]
      rw [hw, hm]
      ring
    · intro e _ he
      have h := congrFun he i
      cases hb : e i <;> simp [flip, hb] at h
    · simp
    · intro e
      funext j
      by_cases hj : j = i
      · subst j
        simp [flip]
      · simp [flip, Function.update_of_ne hj]

#check Fin.consEquiv
#check Fin.sum_univ_succ
#check Fin.prod_univ_succ
#check Fintype.sum_equiv
#check Equiv.sum_comp
#check Equiv.sum_comp_emb
#check MvPolynomial.monomial_mul
#check MvPolynomial.coeff_monomial
#check Finsupp.finset_sum_apply
#check Finite.surjective_iff_bijective
```
