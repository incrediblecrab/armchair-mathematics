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

theorem bits_card_le (d : (V ⊕ Fin r) →₀ ℕ) : (bits d).card ≤ r := by
  simpa using Finset.card_le_univ (bits d)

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
          by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            intro i hi
            simp [hi]⟩
      left_inv := by
        intro e
        apply Subtype.ext
        funext i
        have hg : ∀ j ∈ S, e.val j = true := (Finset.mem_filter.mp e.property).2
        by_cases hi : i ∈ S <;> simp [hi, hg]
      right_inv := by
        intro f
        funext i
        have hi : i.val ∉ S := Finset.mem_compl.mp i.property
        simp [hi] }
  calc
    G.card = Fintype.card ↥G := (Fintype.card_coe _).symm
    _ = Fintype.card (↥A → Bool) := Fintype.card_congr E
    _ = _ := by simp [A]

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

theorem coeff_sum {ι : Type} (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial V R)) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, Polynomial.coeff_add, ih]

theorem diagonal_coeff_zero (p : MvPolynomial (V ⊕ Fin r) R) {j : ℕ}
    (hj : r < j) : (diagonal p).coeff j = 0 := by
  classical
  rw [diagonal, coeff_sum]
  apply Finset.sum_eq_zero
  intro d _
  have hn := ne_of_lt ((bits_card_le d).trans_lt hj)
  simp [Polynomial.coeff_monomial, hn, Ne.symm hn]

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
  simp only [diagonal, coeff_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_eq_single (bits d).card]
  · simp
  · intro j hj hne
    simp [Polynomial.coeff_monomial, hne, Ne.symm hne]
  · intro hmiss
    exact (hmiss (Finset.mem_range.mpr (Nat.lt_succ_of_le (bits_card_le d)))).elim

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

theorem scale_half_pow {A : Type} [CommSemiring A] (u : A) (hu : 2 * u = 1)
    {j r : ℕ} (hj : j ≤ r) : (2 : A) ^ r * u ^ j = 2 ^ (r - j) := by
  calc
    _ = (2 : A) ^ (r - j) * (2 ^ j * u ^ j) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    _ = _ := by rw [← mul_pow, hu, one_pow, mul_one]

theorem sum_sample_eq_eval (p : MvPolynomial (V ⊕ Fin r) R) (u : MvPolynomial V R)
    (hu : 2 * u = 1) :
    (∑ e : Fin r → Bool, sample e p) = 2 ^ r * (diagonal p).eval u := by
  classical
  have heval (s : Finset ((V ⊕ Fin r) →₀ ℕ)) :
      (∑ d ∈ s, Polynomial.monomial (bits d).card (oneMon d (p.coeff d))).eval u =
        ∑ d ∈ s, oneMon d (p.coeff d) * u ^ (bits d).card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert d s hd ih =>
      rw [Finset.sum_insert hd, Polynomial.eval_add, ih, Finset.sum_insert hd,
        Polynomial.eval_monomial]
  rw [sum_sample, diagonal, heval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [← scale_half_pow u hu (bits_card_le d)]
  ac_rfl

theorem sum_sample_eq_half {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (p : MvPolynomial (V ⊕ Fin r) F) :
    (∑ e : Fin r → Bool, sample e p) =
      2 ^ r * (diagonal p).eval (C ((2 : F)⁻¹)) := by
  apply sum_sample_eq_eval
  simpa only [map_mul, map_ofNat, map_one] using
    congrArg (C : F →+* MvPolynomial V F) (mul_inv_cancel₀ h2)

end BoolDiagonal
```
