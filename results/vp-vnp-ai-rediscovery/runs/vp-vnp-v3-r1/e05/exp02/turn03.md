```lean
namespace BoolDiagonal

variable {R V : Type} [CommSemiring R] {r : ℕ}

noncomputable def sample (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

noncomputable def bits (d : (V ⊕ Fin r) →₀ ℕ) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun i => d (.inr i) ≠ 0

noncomputable def oneMon (d : (V ⊕ Fin r) →₀ ℕ) (a : R) : MvPolynomial V R :=
  sample (fun _ => true) (monomial d a)

theorem sample_monomial (d : (V ⊕ Fin r) →₀ ℕ) (a : R) (e : Fin r → Bool) :
    sample e (monomial d a) =
      if ∀ i ∈ bits d, e i = true then oneMon d a else 0 := by
  classical
  by_cases h : ∀ i ∈ bits d, e i = true
  · rw [if_pos h]
    unfold oneMon sample
    rw [aeval_monomial, aeval_monomial]
    congr 1
    apply Finset.prod_congr rfl
    rintro (v | i) hi
    · rfl
    · have he := h i (by simpa [bits] using Finsupp.mem_support_iff.mp hi)
      simp [he]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi, he⟩ := h
    have hn : d (.inr i) ≠ 0 := by simpa [bits] using hi
    unfold sample
    rw [aeval_monomial]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hn)
    simp [he, hn]

theorem card_extensions (S : Finset (Fin r)) :
    (Finset.univ.filter (fun e : Fin r → Bool => ∀ i ∈ S, e i = true)).card =
      2 ^ (r - S.card) := by
  classical
  let G := Finset.univ.filter (fun e : Fin r → Bool => ∀ i ∈ S, e i = true)
  let A := (Sᶜ : Finset (Fin r))
  let E : ↥G ≃ (↥A → Bool) :=
    { toFun := fun e i => e.val i.val
      invFun := fun f =>
        ⟨fun i => if hi : i ∈ S then true else f ⟨i, by simpa [A] using hi⟩,
          by simp [G]⟩
      left_inv := by
        intro e
        apply Subtype.ext
        funext i
        have hg : ∀ j ∈ S, e.val j = true := (Finset.mem_filter.mp e.property).2
        by_cases hi : i ∈ S <;> simp [hi, hg]
      right_inv := by
        intro f
        funext i
        have hi : i.val ∉ S := by simpa [A] using i.property
        simp [hi] }
  calc
    G.card = Fintype.card ↥G := (Fintype.card_coe _).symm
    _ = Fintype.card (↥A → Bool) := Fintype.card_congr E
    _ = _ := by simp [A, Finset.card_compl]

theorem sum_sample_monomial (d : (V ⊕ Fin r) →₀ ℕ) (a : R) :
    (∑ e : Fin r → Bool, sample e (monomial d a)) =
      (2 : MvPolynomial V R) ^ (r - (bits d).card) * oneMon d a := by
  classical
  simp_rw [sample_monomial]
  rw [← Finset.sum_filter, Finset.sum_const, card_extensions, nsmul_eq_mul]
  simp

noncomputable def diagonal (p : MvPolynomial (V ⊕ Fin r) R) :
    Polynomial (MvPolynomial V R) :=
  ∑ d ∈ p.support, Polynomial.monomial (bits d).card (oneMon d (p.coeff d))

theorem sum_sample (p : MvPolynomial (V ⊕ Fin r) R) :
    (∑ e : Fin r → Bool, sample e p) =
      ∑ d ∈ p.support, (2 : MvPolynomial V R) ^ (r - (bits d).card) *
        oneMon d (p.coeff d) := by
  classical
  calc
    _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support, sample e (monomial d (p.coeff d)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← map_sum]
      exact congrArg (sample e) p.as_sum
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool, sample e (monomial d (p.coeff d)) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => sum_sample_monomial d (p.coeff d)

theorem sum_sample_eq_weighted_coeff (p : MvPolynomial (V ⊕ Fin r) R) :
    (∑ e : Fin r → Bool, sample e p) =
      ∑ j ∈ Finset.range (r + 1),
        (2 : MvPolynomial V R) ^ (r - j) * (diagonal p).coeff j := by
  classical
  rw [sum_sample]
  simp only [diagonal, Polynomial.finset_sum_coeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_eq_single (bits d).card]
  · simp
  · intro j hj hne
    simp [Polynomial.coeff_monomial, hne, Ne.symm hne]
  · intro hmiss
    have hcard : (bits d).card ≤ r := by
      simpa using (Finset.card_le_univ (bits d))
    exact (hmiss (Finset.mem_range.mpr (by omega))).elim

theorem sum_sample_eq_top [CharP R 2] (p : MvPolynomial (V ⊕ Fin r) R) :
    (∑ e : Fin r → Bool, sample e p) = (diagonal p).coeff r := by
  classical
  rw [sum_sample_eq_weighted_coeff, Finset.sum_eq_single r]
  · simp
  · intro j hj hne
    have hjr := Finset.mem_range.mp hj
    have hpos : r - j ≠ 0 := by omega
    have htwo : (2 : MvPolynomial V R) = 0 := by
      simpa only [one_add_one_eq_two] using
        (CharTwo.add_self_eq_zero (1 : MvPolynomial V R))
    simp [htwo, hpos]
  · simp

end BoolDiagonal
```
