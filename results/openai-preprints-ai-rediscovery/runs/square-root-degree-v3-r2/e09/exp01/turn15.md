```lean
private theorem tw_group_factors {ι κ R : Type*} [Fintype κ] [DecidableEq κ]
    [CommMonoid R] (s : Finset ι) (cl : ι → κ) (v : κ → R) :
    (∏ i ∈ s, v (cl i)) =
      ∏ j : κ, (v j) ^ (s.filter (fun i => cl i = j)).card := by
  classical
  calc
    _ = ∏ i ∈ s, ∏ j : κ, (if cl i = j then v j else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      simp
    _ = ∏ j : κ, ∏ i ∈ s, (if cl i = j then v j else 1) := Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      rw [← Finset.prod_filter]
      simp

-- With w = (1,9,81) on eight bits, the encoded degree distinguishes
-- every three-class mask signature. No symmetry of the truth table is used.
theorem signature_walsh_row {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (cl : ι → κ) (w : κ → ℕ)
    (x : Cube ι) (d : ℕ) :
    (∏ q : κ × Bool,
      (1 + Polynomial.monomial (w q.1) (sign q.2)) ^
        (Finset.univ.filter (fun i => (cl i, x i) = q)).card).coeff d =
      ∑ t ∈ Finset.univ.filter (fun t : Finset ι => (∑ i ∈ t, w (cl i)) = d),
        character t x := by
  classical
  let v (q : κ × Bool) : Polynomial ℝ := 1 + Polynomial.monomial (w q.1) (sign q.2)
  have hgroup := tw_group_factors (Finset.univ : Finset ι) (fun i => (cl i,x i)) v
  have hprod (t : Finset ι) :
      (∏ i ∈ t, Polynomial.monomial (w (cl i)) (sign (x i))) =
        Polynomial.monomial (∑ i ∈ t, w (cl i)) (character t x) := by
    induction t using Finset.induction_on with
    | empty => simp [character]
    | @insert j t hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ch_ins hj, ih,
        Polynomial.monomial_mul_monomial]
  have he : (∏ i : ι, v (cl i, x i)) =
      ∑ t : Finset ι, Polynomial.monomial (∑ i ∈ t, w (cl i)) (character t x) := by
    dsimp only [v]
    rw [Finset.prod_one_add]
    simp only [Finset.powerset_univ, hprod]
  change (∏ q : κ × Bool, (v q) ^ _).coeff d = _
  rw [← hgroup, he, Polynomial.finset_sum_coeff]
  simp [Polynomial.coeff_monomial, Finset.sum_filter, eq_comm]
```
