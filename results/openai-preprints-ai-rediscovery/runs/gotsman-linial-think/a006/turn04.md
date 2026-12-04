```lean
set_option maxHeartbeats 3000000 in
theorem polynomialThreshold_independent_directions_bessel {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : IsMultilinear p) (S : Finset (Fin n))
    (hS : ∀ m ∈ p.support, ∀ i ∈ S, ∀ j ∈ S,
      i ∈ m.support → j ∈ m.support → i = j) :
    let f := polynomialThreshold p
    ((∑ x : Cube n, f x) / (2 : ℝ)^n)^2 +
      (∑ i ∈ S, (((sensitiveVertices f i).card : ℝ) / (2 : ℝ)^n)^2) ≤ 1 := by
  classical
  let u := polynomialValue p
  let f := polynomialThreshold p
  let N := (2 : ℝ)^n
  let A (i : Fin n) : ℝ := (sensitiveVertices f i).card
  let a (i : Fin n) := A i / N
  let μ := (∑ x : Cube n, f x) / N
  have hN : 0 < N := by dsimp [N]; positivity
  have aN (i : Fin n) : a i * N = A i := div_mul_cancel₀ _ hN.ne'
  have μN : μ * N = ∑ x : Cube n, f x := div_mul_cancel₀ _ hN.ne'
  have hcard : (Fintype.card (Cube n) : ℝ) = N := by
    change (Fintype.card (Cube n) : ℝ) = (2 : ℝ)^n
    exact_mod_cast (show Fintype.card (Cube n) = 2^n by simp [Cube])
  have invol (i : Fin n) : Function.Involutive (flipAt i : Cube n → Cube n) := by
    intro x
    funext j
    by_cases h : j = i
    · subst j
      simp [flipAt]
    · simp [flipAt, h]
  have flip_sum (i : Fin n) (v : Cube n → ℝ) :
      (∑ x : Cube n, v (flipAt i x)) = ∑ x : Cube n, v x := by
    let e : Cube n ≃ Cube n := ⟨flipAt i, flipAt i, invol i, invol i⟩
    exact e.sum_comp v
  have coord_self (i : Fin n) (x : Cube n) :
      cubeCoord (flipAt i x) i = -cubeCoord x i := by
    cases h : x i <;> norm_num [cubeCoord, flipAt, h]
  have coord_other (i j : Fin n) (h : j ≠ i) (x : Cube n) :
      cubeCoord (flipAt i x) j = cubeCoord x j := by
    simp [cubeCoord, flipAt, h]
  let X (s : Finset (Fin n)) (x : Cube n) := ∏ j ∈ s, cubeCoord x j
  have fixed (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) (x : Cube n) :
      X s (flipAt i x) = X s x := by
    apply Finset.prod_congr rfl
    intro j hj
    exact coord_other i j (fun h => hi (h ▸ hj)) x
  have factor (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s) (x : Cube n) :
      X s x = cubeCoord x i * X (s.erase i) x := by
    calc
      _ = X (insert i (s.erase i)) x := by rw [Finset.insert_erase hi]
      _ = _ := by simp [X]
  have eval_u (x : Cube n) :
      u x = ∑ m ∈ p.support, p.coeff m * X m.support x := by
    change MvPolynomial.eval (cubeCoord x) p = _
    conv_lhs => rw [MvPolynomial.as_sum p]
    simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
    apply Finset.sum_congr rfl
    intro m hm
    apply congrArg (fun z : ℝ => p.coeff m * z)
    apply Finset.prod_congr rfl
    intro j hj
    have h₀ := Finsupp.mem_support_iff.mp hj
    have h₁ := hp m hm j
    rw [show m j = 1 by omega, pow_one]
  let D (i : Fin n) (x : Cube n) := ∑ m ∈ p.support,
    if i ∈ m.support then p.coeff m * X (m.support.erase i) x else 0
  have diff (i : Fin n) (x : Cube n) :
      u x - u (flipAt i x) = 2 * cubeCoord x i * D i x := by
    rw [eval_u x, eval_u (flipAt i x)]
    simp only [D, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hi : i ∈ m.support
    · have hn : i ∉ m.support.erase i := by simp
      rw [if_pos hi, factor m.support i hi x, factor m.support i hi (flipAt i x),
        coord_self, fixed _ i hn x]
      ring
    · rw [if_neg hi, fixed _ i hi x]
      ring
  have Dfixed (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (x : Cube n) :
      D i (flipAt j x) = D i x := by
    apply Finset.sum_congr rfl
    intro m hm
    by_cases h : i ∈ m.support
    · have hn : j ∉ m.support.erase i := by
        intro hjm
        obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hjm
        exact hne (hS m hm j hj i hi hj' h)
      simp only [if_pos h, fixed _ j hn x]
    · simp only [if_neg h]
  let r (i : Fin n) (x : Cube n) := cubeCoord x i * thresholdSign (D i x)
  have rneg (i : Fin n) (hi : i ∈ S) (x : Cube n) :
      r i (flipAt i x) = -r i x := by
    simp only [r, coord_self, Dfixed i i hi hi, neg_mul]
  have rfixed (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) (x : Cube n) :
      r i (flipAt j x) = r i x := by
    simp only [r, coord_other j i hne, Dfixed i j hi hj]
  have rsq (i : Fin n) (x : Cube n) : r i x * r i x = 1 := by
    cases hb : x i <;> by_cases hd : 0 ≤ D i x <;>
      norm_num [r, cubeCoord, hb, thresholdSign, hd]
  have fsq (x : Cube n) : (f x)^2 = 1 := by
    change (thresholdSign (u x))^2 = 1
    by_cases h : 0 ≤ u x <;> norm_num [thresholdSign, h]
  have edge (i : Fin n) (x : Cube n) :
      (f x - f (flipAt i x)) * r i x =
        if f x ≠ f (flipAt i x) then (2 : ℝ) else 0 := by
    change (thresholdSign (u x) - thresholdSign (u (flipAt i x))) *
      (cubeCoord x i * thresholdSign (D i x)) =
        if thresholdSign (u x) ≠ thresholdSign (u (flipAt i x)) then 2 else 0
    have he := diff i x
    cases hb : x i <;> by_cases hx : 0 ≤ u x <;> by_cases hy : 0 ≤ u (flipAt i x) <;>
      by_cases hd : 0 ≤ D i x <;>
      norm_num [thresholdSign, cubeCoord, hb, hx, hy, hd] at he ⊢ <;> linarith
  have rzero (i : Fin n) (hi : i ∈ S) : (∑ x : Cube n, r i x) = 0 := by
    have h := flip_sum i (r i)
    simp_rw [rneg i hi, Finset.sum_neg_distrib] at h
    linarith only [h]
  have orth (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
      (∑ x : Cube n, r i x * r j x) = 0 := by
    have h := flip_sum i (fun x => r i x * r j x)
    change (∑ x : Cube n, r i (flipAt i x) * r j (flipAt i x)) = _ at h
    simp_rw [rneg i hi, rfixed j i hj hi (Ne.symm hne), neg_mul, Finset.sum_neg_distrib] at h
    linarith only [h]
  have corr (i : Fin n) (hi : i ∈ S) : (∑ x : Cube n, f x * r i x) = A i := by
    have h := flip_sum i (fun x => f x * r i x)
    change (∑ x : Cube n, f (flipAt i x) * r i (flipAt i x)) = _ at h
    simp_rw [rneg i hi, mul_neg, Finset.sum_neg_distrib] at h
    have he : (∑ x : Cube n, f x * r i x) -
        (∑ x : Cube n, f (flipAt i x) * r i x) = 2 * A i := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul, edge]
      rw [← Finset.sum_filter]
      simp [A, sensitiveVertices] <;> ring
    linarith only [h, he]
  let G (x : Cube n) := ∑ i ∈ S, a i * r i x
  have pairing (v : Cube n → ℝ) :
      (∑ x : Cube n, v x * G x) = ∑ i ∈ S, a i * (∑ x : Cube n, v x * r i x) := by
    simp only [G, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro x _
    ring
  have Gzero : (∑ x : Cube n, G x) = 0 := by
    have h := pairing (fun _ => 1)
    simp only [one_mul] at h
    rw [h]
    exact Finset.sum_eq_zero fun i hi => by rw [rzero i hi, mul_zero]
  have corrG (i : Fin n) (hi : i ∈ S) :
      (∑ x : Cube n, r i x * G x) = a i * N := by
    rw [pairing]
    calc
      _ = ∑ j ∈ S, if j = i then a i * N else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h : j = i
        · subst j
          simp only [if_pos rfl, rsq, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one, hcard]
        · simp only [if_neg h, orth i j hi hj (Ne.symm h), mul_zero]
      _ = _ := by simp [hi]
  have EG : (∑ x : Cube n, (G x)^2) = (∑ i ∈ S, (a i)^2) * N := by
    calc
      _ = ∑ x : Cube n, G x * G x := by simp only [pow_two]
      _ = ∑ i ∈ S, a i * (∑ x : Cube n, G x * r i x) := pairing G
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        have h : (∑ x : Cube n, G x * r i x) = ∑ x : Cube n, r i x * G x :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [h, corrG i hi]
        ring
  have EF : (∑ x : Cube n, f x * G x) = (∑ i ∈ S, (a i)^2) * N := by
    rw [pairing, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [corr i hi, ← aN i]
    ring
  have residual : 0 ≤ ∑ x : Cube n, (f x - μ - G x)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have expand : (∑ x : Cube n, (f x - μ - G x)^2) =
      N - 2*μ*(∑ x : Cube n, f x) - 2*(∑ x : Cube n, f x * G x) +
        N*μ^2 + 2*μ*(∑ x : Cube n, G x) + (∑ x : Cube n, (G x)^2) := by
    calc
      _ = ∑ x : Cube n,
          (1 - 2*μ*f x - 2*(f x * G x) + μ^2 + 2*μ*G x + (G x)^2) := by
        apply Finset.sum_congr rfl
        intro x _
        nlinarith only [fsq x]
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
  rw [expand, EG, EF, Gzero, ← μN] at residual
  change μ^2 + (∑ i ∈ S, (a i)^2) ≤ 1
  apply (mul_le_mul_iff_of_pos_right hN).mp
  nlinarith only [residual]
```
