```lean
noncomputable def mfNZ (t : ℝ) : ℕ := if t = 0 then 0 else 1

theorem mfFork (a b c d : ℝ) (ht : a+b+c+d ≠ 0)
    (h : 3 ≤ mfNZ a + mfNZ b + mfNZ c + mfNZ d) :
    (a+b)*c*d ≠ 0 ∨ (c+d)*a*b ≠ 0 := by
  by_contra! hz
  simp only [mul_eq_zero] at hz
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    by_cases hc : c = 0 <;> by_cases hd : d = 0 <;>
    simp [mfNZ, ha, hb, hc, hd] at h hz <;>
    first | contradiction | rcases hz with ⟨hl,hr⟩; apply ht; linarith

theorem mfForkThree (a b c d : ℝ)
    (h : (a+b)*c*d ≠ 0 ∨ (c+d)*a*b ≠ 0) :
    3 ≤ mfNZ a + mfNZ b + mfNZ c + mfNZ d := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    by_cases hc : c = 0 <;> by_cases hd : d = 0 <;>
    simp [mfNZ, ha, hb, hc, hd] at h ⊢

noncomputable def mfSize (v : Bool → Bool → ℝ) : ℕ :=
  mfNZ (v false false) + mfNZ (v false true) +
    mfNZ (v true false) + mfNZ (v true true)

-- Two first-moment row masses and four second-moment cell masses.
-- A fork has degrees 1+2+2, not 2+2+2.
theorem mfProjectionGap {m : ℕ}
    (R : Bool → MvPolynomial (Fin m) ℝ)
    (C : Bool → Bool → MvPolynomial (Fin m) ℝ)
    (v : Cube m → Bool → Bool → ℝ) (B : Finset (Cube m))
    (hr : ∀ i, (R i).totalDegree ≤ 1) (hc : ∀ i j, (C i j).totalDegree ≤ 2)
    (her : ∀ y i, polynomialValue (R i) y = v y i false + v y i true)
    (hec : ∀ y i j, polynomialValue (C i j) y = v y i j)
    (hnorm : ∀ y, v y false false + v y false true + v y true false + v y true true = 1)
    (hbad : ∀ y, 3 ≤ mfSize (v y) → y ∈ B)
    (floorBound : ∀ q : MvPolynomial (Fin m) ℝ, q.totalDegree ≤ 5 →
      (∃ z, polynomialValue q z ≠ 0) →
      (∀ y, polynomialValue q y ≠ 0 → y ∈ B) → 2^m ≤ 32 * B.card)
    (hs : 32 * B.card < 2^m) : ∀ y, mfSize (v y) ≤ 2 := by
  intro z
  by_contra! h
  have hn : v z false false + v z false true + v z true false + v z true true ≠ 0 := by
    rw [hnorm]
    norm_num
  have fork := mfFork _ _ _ _ hn h
  have nz : ∃ i : Bool, (v z (!i) false + v z (!i) true) *
      v z i false * v z i true ≠ 0 := by
    rcases fork with hl | hr'
    · exact ⟨true,hl⟩
    · exact ⟨false,hr'⟩
  obtain ⟨i,hi⟩ := nz
  let q := R (!i) * C i false * C i true
  have hdeg : q.totalDegree ≤ 5 := by
    change (R (!i) * C i false * C i true).totalDegree ≤ 5
    have := MvPolynomial.totalDegree_mul (R (!i)) (C i false)
    have := MvPolynomial.totalDegree_mul (R (!i) * C i false) (C i true)
    have := hr (!i)
    have := hc i false
    have := hc i true
    omega
  have he (y : Cube m) : polynomialValue q y =
      (v y (!i) false + v y (!i) true) * v y i false * v y i true := by
    change (MvPolynomial.eval (cubeCoord y)) (R (!i) * C i false * C i true) = _
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (her y (!i)) (hec y i false)) (hec y i true)
  apply (Nat.not_le_of_lt hs)
  apply floorBound q hdeg ⟨z, (he z).symm ▸ hi⟩
  intro y hy
  rw [he] at hy
  apply hbad
  apply mfForkThree
  cases i with
  | false => exact Or.inr hy
  | true => exact Or.inl hy
```
