```lean
namespace TagSAT

def mask {n : ℕ} (e : Fin n → Bool) : Fin n →₀ ℕ :=
  ∑ i, Finsupp.single i (if e i then 1 else 0)

theorem mask_apply {n : ℕ} (e : Fin n → Bool) (i : Fin n) :
    mask e i = if e i then 1 else 0 := by
  classical
  simp [mask, Finsupp.finset_sum_apply, Finsupp.single_apply]

theorem mask_inj {n : ℕ} : Function.Injective (@mask n) := by
  intro e f h
  funext i
  have hi := congrArg (fun d : Fin n →₀ ℕ => d i) h
  simp only [mask_apply] at hi
  cases he : e i <;> cases hf : f i <;> simp_all

theorem tag_product {R : Type} [CommSemiring R] {n : ℕ} (e : Fin n → Bool) :
    (∏ i, (if e i then X i else 1 : MvPolynomial (Fin n) R)) =
      monomial (mask e) 1 := by
  classical
  unfold mask
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    change (1 : MvPolynomial (Fin n) R) = C 1
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    cases he : e i with
    | false => simp
    | true =>
      simp only [if_true, Bool.true_eq]
      change monomial (Finsupp.single i 1) (1 : R) * _ = _
      rw [monomial_mul, one_mul]

theorem tagged_coeff {R : Type} [CommSemiring R] {n : ℕ}
    (w : (Fin n → Bool) → R) (a : Fin n → Bool) :
    (∑ e : Fin n → Bool, monomial (mask e) (w e)).coeff (mask a) = w a := by
  classical
  simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, mask_inj.eq_iff]

end TagSAT
```
