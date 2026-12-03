import Mathlib

namespace Problem

def P : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)


private def packWeight {m : ℕ} (N : ℕ) (f : Fin m → ℕ) : ℕ :=
  ∑ i, N ^ i.val * f i

private theorem packWeight_succ {m N : ℕ} (f : Fin (m + 1) → ℕ) :
    packWeight N f = f 0 + N * packWeight N (fun i => f i.succ) := by
  unfold packWeight
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem packWeight_inj {m N : ℕ} (hN : 0 < N) (f g : Fin m → ℕ)
    (hf : ∀ i, f i < N) (hg : ∀ i, g i < N)
    (he : packWeight N f = packWeight N g) : f = g := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    rw [packWeight_succ, packWeight_succ] at he
    have hh := congrArg (fun k => k % N) he
    have hd := congrArg (fun k => k / N) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0),
      Nat.mod_eq_of_lt (hg 0)] at hh
    simp only [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (hf 0),
      Nat.div_eq_of_lt (hg 0), zero_add] at hd
    have ht := ih (fun i => f i.succ) (fun i => g i.succ)
      (fun i => hf i.succ) (fun i => hg i.succ) hd
    funext i
    exact Fin.cases hh (fun j => congrFun ht j) i

private noncomputable def orbitMap {m : ℕ} (N : ℕ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.X ^ (N ^ i.val))

private theorem orbitMap_monomial {m N : ℕ} (v : Fin m →₀ ℕ) (c : ℂ) :
    orbitMap N (MvPolynomial.monomial v c) =
      Polynomial.C c * Polynomial.X ^ packWeight N v := by
  rw [orbitMap, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp_rw [← pow_mul]
  congr 1
  exact Finset.prod_pow_eq_pow_sum Finset.univ
    (fun i : Fin m => N ^ i.val * v i) (Polynomial.X : Polynomial ℂ)

private theorem orbit_digit_lt {m N : ℕ} {p : MvPolynomial (Fin m) ℂ}
    (hp : p.totalDegree < N) {v : Fin m →₀ ℕ} (hv : v ∈ p.support) (i : Fin m) :
    v i < N :=
  lt_of_le_of_lt ((MvPolynomial.le_degreeOf_of_mem_support i hv).trans
    (MvPolynomial.degreeOf_le_totalDegree p i)) hp

private theorem orbitMap_coeff {m N : ℕ} (p : MvPolynomial (Fin m) ℂ)
    (hp : p.totalDegree < N) (v : Fin m →₀ ℕ) (hv : v ∈ p.support) :
    (orbitMap N p).coeff (packWeight N v) = MvPolynomial.coeff v p := by
  classical
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hp
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, Polynomial.finset_sum_coeff]
  simp_rw [orbitMap_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b hb hne
    have hh : packWeight N v ≠ packWeight N b := by
      intro he
      apply hne
      ext i
      exact congrFun (packWeight_inj hN _ _ (orbit_digit_lt hp hb)
        (orbit_digit_lt hp hv) he.symm) i
    simp [hh]
  · intro h
    exact (h hv).elim

theorem constant_of_low_orbit {m N : ℕ} {p : MvPolynomial (Fin m) ℂ}
    (hp : p.totalDegree < N) {c : ℂ} (hc : orbitMap N p = Polynomial.C c) :
    p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
  classical
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hp
  apply MvPolynomial.ext
  intro v
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst v
    rfl
  · by_contra hn
    have hv := MvPolynomial.mem_support_iff.mpr hn
    have hw : packWeight N v ≠ 0 := by
      intro hz
      have he : packWeight N v = packWeight N (fun _ : Fin m => 0) := by
        simpa [packWeight] using hz
      have hd := packWeight_inj hN _ _ (orbit_digit_lt hp hv) (fun _ => hN) he
      apply h
      ext i
      exact (congrFun hd i).symm
    have hu := orbitMap_coeff p hp v hv
    rw [hc, Polynomial.coeff_C] at hu
    exact hn (by simpa [hw, Ne.symm hw] using hu.symm)



end Problem
