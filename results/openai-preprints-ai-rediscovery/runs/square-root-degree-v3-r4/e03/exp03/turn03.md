```lean
private theorem graph15_shell_bound {u h₁ h₂ h₃ h₄ h₅ K : ℤ}
    (hu : -1 ≤ u) (b₂ : h₂ ≤ 105) (b₄ : h₄ ≤ 1365) (b₅ : h₅ ≤ 3003)
    (eK : K = -45*u + 17*h₁ - 5*h₂ + h₃)
    (e₄ : h₄ = -210*u + 84*h₁ - 28*h₂ + 7*h₃)
    (e₅ : h₅ = -924*u + 350*h₁ - 105*h₂ + 20*h₃) :
    K ≤ 168 ∧ (2 ∣ K → 5 ∣ h₁ → 5 ∣ h₂ → 5 ∣ h₃ → K ≤ 160) := by
  have he : 154*K = 7*h₅ + 2*h₄ - 42*u + 21*h₂ := by
    rw [eK, e₄, e₅]
    ring
  omega

private def g15Supp {ι : Type*} [Fintype ι] (x : Cube ι) : Finset ι :=
  Finset.univ.filter (fun i => x i = true)

private def g15Equiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Cube ι ≃ Finset ι where
  toFun := g15Supp
  invFun := fun s i => decide (i ∈ s)
  left_inv x := by
    funext i
    cases h : x i <;> simp [g15Supp, h]
  right_inv s := by ext i; simp [g15Supp]

#check Finset.prod_one_add
#check Finset.prod_add_one
#check Finset.prod_add
#check Finset.sum_powerset_apply_card
#check Finset.powerset_univ
#check Finset.univ_powerset
#check Finset.powerset_union
#check Finset.sum_powerset_insert
#check Finset.powerset_disjUnion
#check Finset.sum_product
#check Finset.card_sdiff_of_subset
#check Finset.prod_ite
#check Finset.prod_ite_one
#check Finset.prod_eq_zero
#check Equiv.sum_comp
#check Fintype.card_pi
#check Finset.sum_bij
#check Finset.sum_bij'
#check Finset.prod_mul_distrib
#check Finset.sum_range_succ
```
