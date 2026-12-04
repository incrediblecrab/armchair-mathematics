```lean
noncomputable section
namespace PencilScreen

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

def expOf (f : ι → ι) : ι →₀ ℕ := ∑ i, Finsupp.single (f i) 1

theorem exp_eq_iff (f : ι → ι) : expOf f = expOf id ↔ Function.Bijective f := by
  classical
  constructor
  · intro h
    apply (Fintype.bijective_iff_surjective_and_card f).2
    refine ⟨?_, rfl⟩
    intro j
    by_contra hj
    have hh := DFunLike.congr_fun h j
    have hn (i : ι) : f i ≠ j := fun he => hj ⟨i, he⟩
    simpa [expOf, Finsupp.finsetSum_apply, Finsupp.single_apply, hn] using hh
  · intro h
    exact (Equiv.ofBijective f h).sum_comp (fun j => Finsupp.single j 1)

def linearForm (w : ι → R) : MvPolynomial ι R :=
  ∑ j, monomial (Finsupp.single j 1) (w j)

theorem prod_mono (s : Finset ι) (f : ι → ι) (v : ι → R) :
    (∏ i ∈ s, monomial (Finsupp.single (f i) 1) (v i)) =
      monomial (∑ i ∈ s, Finsupp.single (f i) 1) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, monomial_mul]

theorem coeff_prod_forms (M : Matrix ι ι R) :
    (∏ i, linearForm (M i)).coeff (expOf id) =
      ∑ σ : Equiv.Perm ι, ∏ i, M i (σ i) := by
  classical
  unfold linearForm
  rw [Finset.prod_univ_sum, coeff_sum]
  simp only [Fintype.piFinset_univ, prod_mono, coeff_monomial]
  change (∑ f : ι → ι, if expOf f = expOf id then ∏ i, M i (f i) else 0) = _
  simp only [exp_eq_iff, ← Finset.sum_filter]
  apply Finset.sum_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
  · simp
  · intro f hf g hg h
    exact congrArg DFunLike.coe h
  · intro σ _
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, Equiv.ext fun _ => rfl⟩
  · intros
    rfl

#check Fintype.piFinset_univ
#check Int.units_eq_one_or
#check Int.units_eq_one_or_neg_one
#check Int.units_val_eq_one_or
#check Finset.sum_involution
#check Finset.sum_ninvolution
#check Finset.sum_product
#check Fintype.sum_prod_type
#check Equiv.prod_comp
#check Equiv.Perm.mul_apply
#check MvPolynomial.coeff_C_mul
#check Matrix.map_mul
#check RingHom.map_det
#check MvPolynomial.monomial_eq
#check MvPolynomial.C_mul_X_eq_monomial
#check Finset.sum_filter
end PencilScreen
end
```
