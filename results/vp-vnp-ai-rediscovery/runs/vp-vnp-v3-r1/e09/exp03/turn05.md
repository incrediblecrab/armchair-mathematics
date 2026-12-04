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
    simp [expOf, Finsupp.finsetSum_apply, Finsupp.single_apply, hn] at hh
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
  | insert i s hi ih => simp [hi, ih]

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

def pencil (A : ι → Matrix ι ι R) : Matrix ι ι (MvPolynomial ι R) :=
  fun i j => linearForm fun k => A k i j

def mixed (A : ι → Matrix ι ι R) : R := (pencil A).det.coeff (expOf id)

def viewM (A : ι → Matrix ι ι R) (σ : Equiv.Perm ι) : Matrix ι ι R :=
  fun i k => A k (σ i) i

theorem pencil_left (A : ι → Matrix ι ι R) (S : Matrix ι ι R) :
    pencil (fun k => S * A k) = (C : R →+* MvPolynomial ι R).mapMatrix S * pencil A := by
  classical
  apply Matrix.ext
  intro i j
  change (∑ k, monomial (Finsupp.single k 1) (∑ q, S i q * A k q j)) =
    ∑ q, C (S i q) * ∑ k, monomial (Finsupp.single k 1) (A k q j)
  simp only [map_sum, Finset.mul_sum, C_mul_monomial]
  exact Finset.sum_comm

theorem mixed_left (A : ι → Matrix ι ι R) (S : Matrix ι ι R) :
    mixed (fun k => S * A k) = S.det * mixed A := by
  unfold mixed
  rw [pencil_left, Matrix.det_mul, ← RingHom.map_det, coeff_C_mul]

variable [CharP R 2]

theorem sign_cast_one (σ : Equiv.Perm ι) : (↑(↑(Equiv.Perm.sign σ) : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, CharTwo.neg_eq]

theorem det_no_sign (M : Matrix ι ι R) :
    M.det = ∑ σ : Equiv.Perm ι, ∏ i, M (σ i) i := by
  simp only [Matrix.det_apply', sign_cast_one, one_mul]

theorem mixed_expand (A : ι → Matrix ι ι R) :
    mixed A = ∑ σ : Equiv.Perm ι, (viewM A σ).det := by
  classical
  rw [mixed, det_no_sign, coeff_sum]
  apply Finset.sum_congr rfl
  intro σ _
  change (∏ i, linearForm (viewM A σ i)).coeff _ = _
  rw [coeff_prod_forms, ← Matrix.det_transpose (viewM A σ), det_no_sign]
  rfl

theorem mixed_color (A : ι → Matrix ι ι R) (B : Matrix ι ι R) :
    mixed (fun c i j => ∑ k, A k i j * B k c) = mixed A * B.det := by
  classical
  rw [mixed_expand (fun (c i j : ι) => ∑ k, A k i j * B k c), mixed_expand A, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  exact Matrix.det_mul (viewM A σ) B

theorem view_inv_det (A : ι → Matrix ι ι R) (hs : ∀ k, (A k).IsSymm) (σ : Equiv.Perm ι) :
    (viewM A σ⁻¹).det = (viewM A σ).det := by
  have hh : viewM A σ⁻¹ = (viewM A σ).submatrix (⇑σ⁻¹) id := by
    ext i k
    change A k (σ⁻¹ i) i = A k (σ (σ⁻¹ i)) (σ⁻¹ i)
    simpa using (hs k).apply i (σ⁻¹ i)
  rw [hh, Matrix.det_permute, sign_cast_one, one_mul]

theorem mixed_symm (A : ι → Matrix ι ι R) (hs : ∀ k, (A k).IsSymm) :
    mixed A = (viewM A 1).det := by
  classical
  rw [mixed_expand, ← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : Equiv.Perm ι))]
  suffices hh : ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm ι), (viewM A σ).det = 0 by rw [hh, zero_add]
  apply Finset.sum_involution (fun σ _ => σ⁻¹)
  · intro σ _
    rw [view_inv_det A hs, CharTwo.add_self_eq_zero]
  · intro σ hσ hn he
    have hne := (Finset.mem_erase.mp hσ).1
    have hmove : ∃ i, σ i ≠ i := by
      by_contra! h
      exact hne (Equiv.ext h)
    obtain ⟨i, hi⟩ := hmove
    have hfix : σ (σ i) = i := by
      calc
        σ (σ i) = σ (σ⁻¹ i) := congrArg σ (congrFun (congrArg DFunLike.coe he.symm) i)
        _ = i := σ.apply_symm_apply i
    have hrow : viewM A σ (σ i) = viewM A σ i := by
      funext k
      change A k (σ (σ i)) (σ i) = A k (σ i) i
      rw [hfix]
      exact (hs k).apply _ _
    exact hn (Matrix.det_zero_of_row_eq hi hrow)
  · intro σ hσ
    simpa using hσ
  · simp

theorem symmetrizer_certificate (A : ι → Matrix ι ι R) (S : Matrix ι ι R)
    (hs : ∀ k, (S * A k).IsSymm) :
    S.det * mixed A = (fun j k => (S * A k) j j : Matrix ι ι R).det :=
  (mixed_left A S).symm.trans (mixed_symm _ hs)

end PencilScreen
end
```
