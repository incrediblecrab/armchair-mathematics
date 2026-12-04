```lean
def syndCode {A : Type*} [AddCommGroup A] {n : ℕ}
    (u : Fin n → A) (x : Cube n) : A :=
  ∑ i, if x i then 0 else u i

private def syndTwist {n : ℕ} (z : Cube n) : Cube n ≃ Cube n where
  toFun x i := if z i then x i else !(x i)
  invFun x i := if z i then x i else !(x i)
  left_inv x := by
    funext i
    cases h : z i <;> simp [h]
  right_inv x := by
    funext i
    cases h : z i <;> simp [h]

private theorem syndCode_twist {A : Type*} [AddCommGroup A] {n : ℕ}
    (u : Fin n → A) (hu : ∀ i, u i + u i = 0) (z x : Cube n) :
    syndCode u (syndTwist z x) = syndCode u z + syndCode u x := by
  unfold syndCode
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hz : z i <;> cases hx : x i <;> simp [syndTwist, hz, hx, hu]

private theorem syndCode_flip {A : Type*} [AddCommGroup A] {n : ℕ}
    (u : Fin n → A) (hu : ∀ i, u i + u i = 0) (i : Fin n) (x : Cube n) :
    syndCode u (flipAt i x) = syndCode u x + u i := by
  classical
  have h (k : Fin n) :
      (if flipAt i x k then (0 : A) else u k) =
        (if x k then 0 else u k) + (if k = i then u i else 0) := by
    by_cases hk : k = i
    · subst k
      cases hx : x i <;> simp [flipAt, hx, hu]
    · simp [flipAt, hk]
  simp only [syndCode, h, Finset.sum_add_distrib]
  simp

private theorem syndUniform {A : Type*} [AddCommGroup A] [Fintype A] {n : ℕ}
    (u : Fin n → A) (hu : ∀ i, u i + u i = 0)
    (hs : Function.Surjective (syndCode u)) (q : A → ℝ) :
    (∑ x : Cube n, q (syndCode u x)) * (Fintype.card A : ℝ) =
      (2 : ℝ)^n * ∑ a, q a := by
  classical
  have hc : Fintype.card (Cube n) = 2^n := by simp [Cube, Fintype.card_pi]
  have h₁ (a : A) :
      (∑ x : Cube n, q (a + syndCode u x)) = ∑ x : Cube n, q (syndCode u x) := by
    obtain ⟨z, hz⟩ := hs a
    calc
      _ = ∑ x : Cube n, q (syndCode u (syndTwist z x)) := by
        simp only [syndCode_twist u hu, hz]
      _ = _ := (syndTwist z).sum_comp (fun x => q (syndCode u x))
  have h₂ (x : Cube n) : (∑ a, q (a + syndCode u x)) = ∑ a, q a := by
    let e : A ≃ A :=
      { toFun := fun a => a + syndCode u x
        invFun := fun a => a - syndCode u x
        left_inv := by intro a; simp
        right_inv := by intro a; simp }
    exact e.sum_comp q
  calc
    _ = ∑ a : A, ∑ x : Cube n, q (a + syndCode u x) := by
      simp [h₁, nsmul_eq_mul, mul_comm]
    _ = ∑ x : Cube n, ∑ a : A, q (a + syndCode u x) := Finset.sum_comm
    _ = _ := by simp [h₂, hc, nsmul_eq_mul]

noncomputable def syndPolynomial {A J : Type*} [Zero A] [Fintype J] {n : ℕ}
    (m : J → (Fin n →₀ ℕ)) (b : J → A → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ j, MvPolynomial.monomial (m j) (b j 0)

private theorem syndCharacter {A : Type*} [AddCommGroup A] {n : ℕ}
    (u : Fin n → A) (e : Fin n →₀ ℕ) (b : A → ℝ)
    (hb : ∀ a i, b (a + u i) = b a * (-1 : ℝ)^(e i)) (a : A) (x : Cube n) :
    b (a + syndCode u x) = b a * ∏ i, (cubeCoord x i)^(e i) := by
  classical
  have H (T : Finset (Fin n)) : ∀ t : A,
      b (t + ∑ i ∈ T, (if x i then 0 else u i)) =
        b t * ∏ i ∈ T, (cubeCoord x i)^(e i) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      intro t
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ← add_assoc, ih]
      cases h : x i <;> simp [h, cubeCoord, hb, mul_assoc]
  exact H Finset.univ a

private theorem syndEvaluation {A J : Type*} [AddCommGroup A] [Fintype J] {n : ℕ}
    (u : Fin n → A) (m : J → (Fin n →₀ ℕ)) (b : J → A → ℝ)
    (hb : ∀ j a i, b j (a + u i) = b j a * (-1 : ℝ)^(m j i))
    (x : Cube n) :
    polynomialValue (syndPolynomial m b) x = ∑ j, b j (syndCode u x) := by
  classical
  have hprod (e : Fin n →₀ ℕ) :
      (e.prod fun i k => (cubeCoord x i)^k) = ∏ i, (cubeCoord x i)^(e i) := by
    change (∏ i ∈ e.support, (cubeCoord x i)^(e i)) = _
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    have he : e i = 0 := by simpa using hi
    simp [he]
  simp only [polynomialValue, syndPolynomial, map_sum, MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro j _
  have hj := syndCharacter u (m j) (b j) (hb j) 0 x
  rw [zero_add] at hj
  rw [hj]
  exact congrArg (fun s : ℝ => b j 0 * s) (hprod (m j))

noncomputable def syndBoundary {A : Type*} [AddCommGroup A] [Fintype A] {n : ℕ}
    (u : Fin n → A) (f : A → ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ a, if f a ≠ f (a + u i) then (1 : ℝ) else 0

-- A witness can be specified on a smaller syndrome table. Repeated columns
-- count with multiplicity in both the monomial degrees and the boundary.
theorem syndExactWitness {A J : Type*} [AddCommGroup A] [Fintype A] [Fintype J]
    {n d : ℕ} (u : Fin n → A) (hu : ∀ i, u i + u i = 0)
    (hs : Function.Surjective (syndCode u))
    (m : J → (Fin n →₀ ℕ)) (b : J → A → ℝ)
    (hm : ∀ j i, m j i ≤ 1) (hd : ∀ j, (m j).sum (fun _ k => k) ≤ d)
    (hb : ∀ j a i, b j (a + u i) = b j a * (-1 : ℝ)^(m j i)) :
    let p := syndPolynomial m b
    IsMultilinear p ∧ p.totalDegree ≤ d ∧
      averageSensitivity (polynomialThreshold p) =
        syndBoundary u (fun a => thresholdSign (∑ j, b j a)) / (Fintype.card A : ℝ) := by
  classical
  let p := syndPolynomial m b
  let f (a : A) := thresholdSign (∑ j, b j a)
  change IsMultilinear p ∧ p.totalDegree ≤ d ∧
    averageSensitivity (polynomialThreshold p) = syndBoundary u f / _
  have hsup (e : Fin n →₀ ℕ) (he : e ∈ p.support) : ∃ j, m j = e := by
    by_contra! hh
    apply (MvPolynomial.mem_support_iff.mp he)
    simp [p, syndPolynomial, MvPolynomial.coeff_monomial, hh]
  refine ⟨?_, ?_, ?_⟩
  · intro e he i
    obtain ⟨j, rfl⟩ := hsup e he
    exact hm j i
  · apply Finset.sup_le
    intro e he
    obtain ⟨j, rfl⟩ := hsup e he
    exact hd j
  · have hscore (x : Cube n) : polynomialThreshold p x = f (syndCode u x) :=
      congrArg thresholdSign (syndEvaluation u m b hb x)
    let E (i : Fin n) (a : A) : ℝ := if f a ≠ f (a + u i) then 1 else 0
    have hcnt (i : Fin n) :
        ((sensitiveVertices (polynomialThreshold p) i).card : ℝ) =
          ∑ x : Cube n, E i (syndCode u x) := by
      simp only [sensitiveVertices, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
        Finset.sum_filter, E, hscore, syndCode_flip u hu]
    have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    calc
      averageSensitivity (polynomialThreshold p) =
          ∑ i, (∑ a, E i a) / (Fintype.card A : ℝ) := by
        unfold averageSensitivity
        apply Finset.sum_congr rfl
        intro i _
        rw [hcnt i]
        apply (div_eq_div_iff (by positivity) hA).2
        simpa only [mul_comm ((2 : ℝ)^n)] using syndUniform u hu hs (E i)
      _ = syndBoundary u f / (Fintype.card A : ℝ) := by
        simp only [syndBoundary, E, div_eq_mul_inv, Finset.sum_mul]
```
