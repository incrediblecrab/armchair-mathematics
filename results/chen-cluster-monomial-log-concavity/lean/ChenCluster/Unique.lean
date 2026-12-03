import ChenCluster.Statement

/-!
# Laurent expansions are unique

If Σ c_α x^α = Σ c'_α x^α in ℱ, then c = c' (`expansion_unique`): shifting by a large monomial turns
both sides into polynomials, and ℚ[x] embeds in ℱ. So `LaurentLogConcave M`, which quantifies over
all expansions of M, is log-concavity of *the* Laurent expansion of M (`laurentLogConcave_iff`).
(Drafted with GPT-6.2 Astra and checked here.)
-/

namespace ChenCluster

open MvPolynomial

private lemma expansion_nat_monomial {n : ℕ} (u : Fin n →₀ ℕ) (k : ℤ) :
    monomial u (k : ℚ) =
      (k : MvPolynomial (Fin n) ℚ) * ∏ i, (X i : MvPolynomial (Fin n) ℚ) ^ u i := by
  classical
  calc
    _ = C (k : ℚ) * ∏ i ∈ u.support, (X i : MvPolynomial (Fin n) ℚ) ^ u i := by
      rw [MvPolynomial.monomial_eq]
      rfl
    _ = _ := by
      rw [map_intCast]
      congr 1
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      have h0 : u i = 0 := by simpa [Finsupp.mem_support_iff] using hi
      simp [h0]

private lemma expansion_zero {n : ℕ} (d : (Fin n → ℤ) →₀ ℤ)
    (hd : d.sum (fun a k => (k : Fn n) * lmon a) = 0) : d = 0 := by
  classical
  let m (i : Fin n) : ℕ := ∑ a ∈ d.support, (-a i).toNat
  let e (a : Fin n → ℤ) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (a i + (m i : ℤ)).toNat)
  have he (a : Fin n → ℤ) (ha : a ∈ d.support) (i : Fin n) :
      (e a i : ℤ) = a i + (m i : ℤ) := by
    have hb : (-a i).toNat ≤ m i :=
      Finset.single_le_sum
        (fun (b : Fin n → ℤ) (_ : b ∈ d.support) => Nat.zero_le ((-b i).toNat)) ha
    have hv : e a i = (a i + (m i : ℤ)).toNat :=
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply
        (fun j : Fin n => (a j + (m j : ℤ)).toNat)) i
    rw [hv]
    apply Int.toNat_of_nonneg
    omega
  have hinj {a b : Fin n → ℤ} (ha : a ∈ d.support) (hb : b ∈ d.support)
      (hab : e a = e b) : a = b := by
    funext i
    have hi : (e a i : ℤ) = (e b i : ℤ) := by rw [hab]
    rw [he a ha i, he b hb i] at hi
    exact add_right_cancel hi

  let φ : MvPolynomial (Fin n) ℚ →+* Fn n := algebraMap _ _
  have hφ : Function.Injective φ :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℚ) (Fn n)
  have hX (i : Fin n) : φ (X i) ≠ 0 := by
    intro hi
    have hne : (X i : MvPolynomial (Fin n) ℚ) ≠ 0 := by
      apply MvPolynomial.X_ne_zero
    exact hne (hφ (hi.trans (map_zero φ).symm))
  let t : Fn n := lmon (fun i => (m i : ℤ))
  have hprod (a : Fin n → ℤ) (ha : a ∈ d.support) :
      (∏ i, φ (X i) ^ (e a i)) = lmon a * t := by
    change _ = (∏ i, φ (X i) ^ (a i)) * (∏ i, φ (X i) ^ (m i : ℤ))
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← zpow_natCast, he a ha i, zpow_add₀ (hX i)]

  let p : MvPolynomial (Fin n) ℚ :=
    ∑ a ∈ d.support, monomial (e a) (d a : ℚ)
  have hp : p = 0 := by
    apply hφ
    rw [map_zero]
    calc
      φ p = ∑ a ∈ d.support, ((d a : Fn n) * lmon a) * t := by
        dsimp only [p]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro a ha
        simp only [expansion_nat_monomial, map_mul, map_intCast, map_prod, map_pow,
          hprod a ha, mul_assoc]
      _ = d.sum (fun a k => (k : Fn n) * lmon a) * t := by
        change _ = (∑ a ∈ d.support, (d a : Fn n) * lmon a) * t
        rw [Finset.sum_mul]
      _ = 0 := by rw [hd, zero_mul]

  apply Finsupp.ext
  intro a
  change d a = 0
  by_contra hn
  have ha : a ∈ d.support := Finsupp.mem_support_iff.mpr hn
  have hc : p.coeff (e a) = (d a : ℚ) := by
    calc
      p.coeff (e a) =
          ∑ b ∈ d.support, (monomial (e b) (d b : ℚ)).coeff (e a) := by
        dsimp only [p]
        first
        | apply MvPolynomial.coeff_sum
        | exact map_sum (MvPolynomial.lcoeff ℚ (e a)) _ _
      _ = (monomial (e a) (d a : ℚ)).coeff (e a) := by
        apply Finset.sum_eq_single_of_mem a ha
        intro b hb hba
        have hne : e b ≠ e a := fun h => hba (hinj hb ha h)
        simp [MvPolynomial.coeff_monomial, hne, Ne.symm hne]
      _ = _ := by simp [MvPolynomial.coeff_monomial]
  have h0 : (d a : ℚ) = 0 := by simpa [hp] using hc.symm
  exact hn (by exact_mod_cast h0)

/-- Laurent expansions are unique. -/
theorem expansion_unique {n : ℕ} {M : Fn n} {c c' : (Fin n → ℤ) →₀ ℤ}
    (h : IsLaurentExpansion M c) (h' : IsLaurentExpansion M c') : c = c' := by
  classical
  let E (f : (Fin n → ℤ) →₀ ℤ) : Fn n :=
    f.sum (fun a k => (k : Fn n) * lmon a)
  have heq : E c = E c' := Eq.trans (Eq.symm h) h'
  have hadd (f g : (Fin n → ℤ) →₀ ℤ) : E (f + g) = E f + E g := by
    dsimp only [E]
    apply Finsupp.sum_add_index <;> intros <;> simp [add_mul]
  have hz : E (c - c') + E c' = 0 + E c' := by
    rw [← hadd, sub_add_cancel, zero_add, heq]
  exact sub_eq_zero.mp (expansion_zero (c - c') (add_right_cancel hz))

/-- For M with Laurent expansion c, "M is log-concave" means "c is log-concave". -/
theorem laurentLogConcave_iff {n : ℕ} {M : Fn n} {c : (Fin n → ℤ) →₀ ℤ}
    (hc : IsLaurentExpansion M c) : LaurentLogConcave M ↔ LogConcave c :=
  ⟨fun h => h c hc, fun h c' hc' => expansion_unique hc hc' ▸ h⟩

end ChenCluster
