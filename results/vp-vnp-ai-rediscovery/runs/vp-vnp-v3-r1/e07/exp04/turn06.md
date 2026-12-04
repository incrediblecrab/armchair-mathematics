```lean
abbrev bpExp (V : Type) (n : ℕ) := {a : V →₀ ℕ // Finsupp.degree a = n}

noncomputable instance bpExpFintype (V : Type) [Fintype V] (n : ℕ) :
    Fintype (bpExp V n) := by
  classical
  let e (a : bpExp V n) (i : V) : Fin (n+1) :=
    ⟨a.val i, Nat.lt_succ_of_le ((Finsupp.le_degree i a.val).trans_eq a.property)⟩
  apply Fintype.ofInjective e
  intro a b hab
  apply Subtype.ext
  ext i
  exact congrArg Fin.val (congrFun hab i)

noncomputable def bpMon (K V : Type) [CommSemiring K] (n : ℕ) (a : bpExp V n) :
    MvPolynomial V K := monomial a.val 1

noncomputable def bpLinear {K V I : Type} [CommSemiring K] [Fintype I]
    (L : I → MvPolynomial V K) (u : I → K) : MvPolynomial V K :=
  ∑ i, C (u i) * L i

noncomputable def bpRead {K V I J : Type} [CommSemiring K] [Fintype I] [Fintype J]
    (L : I → MvPolynomial V K) (R : J → MvPolynomial V K)
    (A : Matrix I J K) : MvPolynomial V K :=
  ∑ i, ∑ j, C (A i j) * (L i * R j)

#check MvPolynomial.C_mul_monomial
#check MvPolynomial.coeff_monomial
#check MvPolynomial.coeff_sum
#check MvPolynomial.IsHomogeneous.sum
#check MvPolynomial.isHomogeneous_sum
#check MvPolynomial.isHomogeneous_X
#check MvPolynomial.IsHomogeneous.mul
#check MvPolynomial.ext
#check Fintype.sum_sigma'
#check Fintype.sum_equiv
#check MvPolynomial.IsHomogeneous.coeff_eq_zero
#check Matrix.rank_submatrix_le
#check Matrix.rank_eq_card_iff_isUnit_det

theorem bpRead_coeff {K V : Type} [Field K] [Fintype V] {i j : ℕ}
    (A : Matrix (bpExp V i) (bpExp V j) K) (a : V →₀ ℕ) :
    (bpRead (bpMon K V i) (bpMon K V j) A).coeff a =
      ∑ u, ∑ v, if u.val + v.val = a then A u v else 0 := by
  classical
  simp [bpRead, bpMon, monomial_mul, C_mul_monomial, coeff_sum, coeff_monomial, eq_comm]

theorem bpMon_linear_coeff {K V : Type} [Field K] [Fintype V] {n : ℕ}
    (u : bpExp V n → K) (a : V →₀ ℕ) :
    (bpLinear (bpMon K V n) u).coeff a =
      if h : Finsupp.degree a = n then u ⟨a,h⟩ else 0 := by
  classical
  simp only [bpLinear, bpMon, C_mul_monomial, mul_one, coeff_sum, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨a,h⟩ : bpExp V n)]
    · simp
    · intro b _ hb
      have hh : b.val ≠ a := fun he => hb (Subtype.ext he)
      simp [hh, Ne.symm hh]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    have hh : b.val ≠ a := fun he => h (he ▸ b.property)
    simp [hh, Ne.symm hh]

theorem bpMon_linear_repr {K V : Type} [Field K] [Fintype V] {n : ℕ}
    {q : MvPolynomial V K} (hq : q.IsHomogeneous n) :
    bpLinear (bpMon K V n) (fun u => q.coeff u.val) = q := by
  ext a
  rw [bpMon_linear_coeff]
  split_ifs with h
  · rfl
  · exact (hq.coeff_eq_zero h).symm

theorem bpMon_linear_homogeneous {K V : Type} [Field K] [Fintype V] {n : ℕ}
    (u : bpExp V n → K) :
    (bpLinear (bpMon K V n) u).IsHomogeneous n := by
  classical
  simp only [bpLinear, bpMon, C_mul_monomial, mul_one]
  have h (a : bpExp V n) : (monomial a.val (u a)).IsHomogeneous n :=
    isHomogeneous_monomial _ a.property
  exact?

theorem bp_homogeneous_origin {K V : Type} [Field K] {n : ℕ} (hn : 0 < n)
    {q : MvPolynomial V K} (hq : q.IsHomogeneous n) : constantCoeff q = 0 := by
  rw [constantCoeff_eq]
  exact hq.coeff_eq_zero (by simpa using Nat.ne_of_lt hn)
```
