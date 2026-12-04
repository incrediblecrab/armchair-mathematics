```lean
open Polynomial
open scoped BigOperators

#check Multiset.countP
#check Multiset.countP_map
#check Multiset.map_coe
#check Multiset.toList
#check Multiset.coe_toList
#check List.ofFn_get
#check List.ofFn_getElem
#check List.map_get_finRange
#check List.ofFn_eq_map
#check Fin.univ_val_map
#check List.toFinset_finRange
#check Multiset.map_finRange
#check Fin.univ_val
#check Finset.card_filter
#check Finset.card_eq_sum_ones
#check Finset.filter_val
#check Polynomial.roots_prod
#check Polynomial.roots_multiset_prod
#check Polynomial.roots_X_sub_C
#check Finset.prod_ne_zero_iff
#check isClosed_iUnion_of_finite
#check Polynomial.funext
#check Polynomial.Monic.ne_zero
#check List.length_toList
#check Multiset.length_toList

private theorem hp_enum_exists {d : ℕ} (s : Multiset ℂ) (h : s.card = d) :
    ∃ a : Fin d → ℂ, Finset.univ.val.map a = s := by
  subst d
  let l := s.toList
  have hn : l.length = s.card := by simp [l]
  let a : Fin s.card → ℂ := fun i => l.get (i.cast hn.symm)
  refine ⟨a, ?_⟩
  have he : List.ofFn a = l := by
    apply List.ext_getElem
    · simp [hn]
    · intro i hi hj
      simp [a, List.get_eq_getElem]
  first
  | simpa [List.ofFn_eq_map, l] using congrArg (fun v : List ℂ => (v : Multiset ℂ)) he
  | exact?

private theorem hp_factor_roots {d : ℕ} (a : Fin d → ℂ) :
    (∏ i, (X - C (a i))).roots = Finset.univ.val.map a := by
  classical
  have hs (s : Finset (Fin d)) :
      (∏ i ∈ s, (X - C (a i))).roots = s.val.map a := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Polynomial.roots_mul, Polynomial.roots_X_sub_C, ih]
      · simp [Finset.insert_val_of_notMem hj]
      · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Finset.prod_ne_zero_iff.mpr
          fun i _ => Polynomial.X_sub_C_ne_zero _)
  exact hs _
```
