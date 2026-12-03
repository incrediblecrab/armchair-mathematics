```lean
open scoped BigOperators

private def normSpan {W R : Type*} [CommRing R] [Algebra ℂ R]
    (N : W → R) (n : ℕ) : Submodule ℂ R :=
  Submodule.span ℂ (Set.range (fun w : Fin n → W => ∏ i, N (w i)))

private theorem normSpan_one {W R : Type*} [CommRing R] [Algebra ℂ R]
    (N : W → R) : 1 ∈ normSpan N 0 := by
  convert Submodule.subset_span (Set.mem_range_self (Fin.elim0 : Fin 0 → W)) using 1
  simp

private theorem normSpan_gen {W R : Type*} [CommRing R] [Algebra ℂ R]
    (N : W → R) (w : W) : N w ∈ normSpan N 1 := by
  have h : (∏ i : Fin 1, N ((fun _ : Fin 1 => w) i)) ∈ normSpan N 1 :=
    Submodule.subset_span (Set.mem_range_self (fun _ : Fin 1 => w))
  simpa using h

private theorem normSpan_mul {W R : Type*} [CommRing R] [Algebra ℂ R]
    (N : W → R) {p q : ℕ} {x y : R}
    (hx : x ∈ normSpan N p) (hy : y ∈ normSpan N q) :
    x * y ∈ normSpan N (p + q) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      have h : (∏ i : Fin (p + q), N (Fin.append f g i)) ∈ normSpan N (p + q) :=
        Submodule.subset_span (Set.mem_range_self (Fin.append f g))
      simpa [Fin.prod_univ_add] using h
    | zero => simp
    | add x y _ _ hx hy => simpa [mul_add] using Submodule.add_mem _ hx hy
    | smul c x _ hx => simpa [mul_smul_comm] using Submodule.smul_mem _ c hx
  | zero => simp
  | add x y _ _ hx hy => simpa [add_mul] using Submodule.add_mem _ hx hy
  | smul c x _ hx => simpa [smul_mul_assoc] using Submodule.smul_mem _ c hx

#check MvPolynomial.esymm
#check MvPolynomial.psum
#check MvPolynomial.NewtonIdentities
#check MvPolynomial.psum_eq_mul_esymm_sub_sum
#check Finset.esymm
#check Polynomial.interpolate
#check Lagrange.interpolate
#check Lagrange.interpolate_eq_self
#check Polynomial.coeff_eq_sum_eval
#check Polynomial.eq_of_infinite_eval_eq
#check Polynomial.eval₂_at_apply
#check Polynomial.eval_finset_prod
#check Polynomial.coeff_prod
#check Finset.prod_add
#check Finset.sum_pow_mul_eq_add_pow
#check Equiv.Perm.sum_sign_of_cycleType
#check Matrix.permanent
#check MultilinearMap.map_sum
#check MultilinearMap.sum_apply
#check Finset.sum_bij'
```

