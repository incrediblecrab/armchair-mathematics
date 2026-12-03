```lean
open Polynomial
open scoped BigOperators

noncomputable def hpAffine {ι : Type} (p : MvPolynomial ι ℝ) (a b : ι → ℂ) :
    Polynomial ℂ :=
  MvPolynomial.eval₂ (Polynomial.C.comp Complex.ofRealHom)
    (fun i => Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) p

private def hpTop (p : Polynomial ℂ) (n : ℕ) (c : ℂ) : Prop :=
  p.natDegree ≤ n ∧ p.coeff n = c

private theorem hpTop_mul {p q : Polynomial ℂ} {n m : ℕ} {a b : ℂ}
    (hp : hpTop p n a) (hq : hpTop q m b) : hpTop (p*q) (n+m) (a*b) := by
  classical
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), ?_⟩
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (n,m)]
  · exact congrArg₂ (· * ·) hp.2 hq.2
  · intro j hj hjne
    obtain ⟨i,k⟩ := j
    have hij : i + k = n + m := Finset.mem_antidiagonal.mp hj
    by_cases h : n < i
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp.1 h)]
    · have h' : m < k := by
        by_contra! hle
        exact hjne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq.1 h')]
  · simp

private theorem hpTop_pow {p : Polynomial ℂ} {n : ℕ} {a : ℂ}
    (h : hpTop p n a) (k : ℕ) : hpTop (p^k) (n*k) (a^k) := by
  induction k with
  | zero => simp [hpTop]
  | succ k ih => simpa [pow_succ, Nat.mul_succ] using hpTop_mul ih h

private theorem hpTop_prod {J : Type} (s : Finset J)
    (P : J → Polynomial ℂ) (n : J → ℕ) (a : J → ℂ)
    (h : ∀ i ∈ s, hpTop (P i) (n i) (a i)) :
    hpTop (∏ i ∈ s, P i) (∑ i ∈ s, n i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hpTop]
  | @insert i s hi ih =>
    simpa [hi] using hpTop_mul (h i (by simp))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem hpTop_affine (a b : ℂ) :
    hpTop (C a * X + C b) 1 a := by
  refine ⟨Polynomial.natDegree_add_le_of_degree_le ?_ ?_, ?_⟩
  · exact Polynomial.natDegree_mul_le.trans (by simp)
  · simp
  · simp [Polynomial.coeff_add, Polynomial.coeff_C_mul]

theorem hpAffine_top_support {ι : Type} (p : MvPolynomial ι ℝ) (a b : ι → ℂ) (d : ℕ)
    (h : ∀ m ∈ p.support, ∑ i ∈ m.support, m i = d) :
    (hpAffine p a b).natDegree ≤ d ∧
      (hpAffine p a b).coeff d = MvPolynomial.eval₂ Complex.ofRealHom a p := by
  classical
  let L := fun i => C (a i) * X + C (b i)
  have ht (m : ι →₀ ℕ) (hm : m ∈ p.support) :
      hpTop (C (p.coeff m : ℂ) * ∏ i ∈ m.support, (L i) ^ m i) d
        ((p.coeff m : ℂ) * ∏ i ∈ m.support, (a i) ^ m i) := by
    have hC : hpTop (C (p.coeff m : ℂ)) 0 (p.coeff m : ℂ) := by simp [hpTop]
    have hprod := hpTop_prod m.support (fun i => (L i) ^ m i) (fun i => m i)
      (fun i => (a i) ^ m i) (fun i _ => by simpa [L] using hpTop_pow (hpTop_affine (a i) (b i)) (m i))
    simpa [h m hm] using hpTop_mul hC hprod
  unfold hpAffine
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  change (∑ m ∈ p.support, C (p.coeff m : ℂ) * ∏ i ∈ m.support, (L i) ^ m i).natDegree ≤ d ∧ _
  constructor
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro N hN
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun m hm =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (ht m hm).1 hN)
  · rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun m hm => (ht m hm).2

#check MvPolynomial.IsWeightedHomogeneous
#check MvPolynomial.isHomogeneous_iff
#check Finsupp.degree_apply
#check Finsupp.weight_apply
#check Polynomial.natDegree_add_le
#check Polynomial.natDegree_add_le_of_le
#check Polynomial.finsetSum_coeff
#check Polynomial.coeff_sum
#check MvPolynomial.eval₂Hom_C
#check MvPolynomial.eval₂Hom_X
```
