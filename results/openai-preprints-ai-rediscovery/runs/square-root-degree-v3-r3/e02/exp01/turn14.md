```lean
noncomputable section

open Classical in
theorem hl_coeff_exp {ι : Type*} [Fintype ι] [I : Fintype (Cube ι)]
    (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff f s = (Fintype.card (Cube ι) : ℝ)⁻¹ *
      ∑ x : Cube ι, f x * character s x := by
  have h (J : Fintype (Cube ι)) :
      @average _ J (fun x => f x * character s x) =
      @average _ I (fun x => f x * character s x) :=
    congrArg (fun T => @average _ T (fun x => f x * character s x))
      (Subsingleton.elim J I)
  exact h _

open Classical in
theorem hl_inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s : Finset ι, fourierCoeff f s * character s x) = f x := by
  classical
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  have K (y : Cube ι) :
      (∑ s : Finset ι, character s y * character s x) =
        if y = x then (2 : ℝ)^Fintype.card ι else 0 := by
    have e : (∏ i, (1 + sign (y i) * sign (x i))) =
        ∑ s : Finset ι, character s y * character s x := by
      rw [Finset.prod_one_add, hp]
      simp only [character, Finset.prod_mul_distrib]
    rw [← e]
    split_ifs with h
    · subst y
      have g (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
        cases hh : x i <;> norm_num [sign, hh]
      simp only [g, Finset.prod_const, Finset.card_univ]
    · obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := by
        by_contra! h'
        exact h (funext h')
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases h1 : y i <;> cases h2 : x i <;> simp_all [sign]
  have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by simp [Cube]
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ y : Cube ι, f y * (character s y * character s x) := by
      simp only [hl_coeff_exp, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ y : Cube ι, f y * (∑ s : Finset ι, character s y * character s x) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp [K, hc, mul_ite, mul_left_comm]

theorem hl_coeff_sum {ι κ : Type*} [Fintype ι] (u : Finset κ)
    (F : κ → Cube ι → ℝ) (t : Finset ι) :
    fourierCoeff (fun y => ∑ i ∈ u, F i y) t = ∑ i ∈ u, fourierCoeff (F i) t := by
  classical
  simp only [hl_coeff_exp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

def hlJoin (ι κ : Type*) : (Cube κ × Cube ι) ≃ Cube (ι ⊕ κ) where
  toFun p := Sum.elim p.2 p.1
  invFun z := (fun j => z (.inr j), fun i => z (.inl i))
  left_inv p := by cases p; rfl
  right_inv z := by funext i; cases i <;> rfl

theorem hl_join_coeff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Cube (ι ⊕ κ) → ℝ) (s : Finset ι) (t : Finset κ) :
    fourierCoeff f (s.disjSum t) =
      fourierCoeff (fun y => fourierCoeff (fun x => f (Sum.elim x y)) s) t := by
  classical
  have hc : (Fintype.card (Cube (ι ⊕ κ)) : ℝ) =
      (Fintype.card (Cube κ) : ℝ) * (Fintype.card (Cube ι) : ℝ) := by
    rw [← Fintype.card_congr (hlJoin ι κ), Fintype.card_prod, Nat.cast_mul]
  have he : (∑ z, f z * character (s.disjSum t) z) =
      ∑ y : Cube κ, ∑ x : Cube ι, f (Sum.elim x y) * (character s x * character t y) := by
    calc
      _ = ∑ p : Cube κ × Cube ι,
          f (Sum.elim p.2 p.1) * (character s p.2 * character t p.1) := by
        symm
        apply Fintype.sum_equiv (hlJoin ι κ)
        intro p
        simp [character, hlJoin, Finset.prod_disjSum]
      _ = _ := Fintype.sum_prod_type _
  simp only [hl_coeff_exp, hc, he, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
  rw [mul_inv_rev]
  ring

end
```
