```lean
open scoped BigOperators

theorem finite_head_interpolant
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {d : ℕ} (T : H →L[ℂ] H) (z : H) (u : Fin d → H)
    (b h : Fin d → ℂ) (hb : ∀ j, b j ≠ 0)
    (hp : ∀ j : Fin d, (T ^ (j : ℕ)) z = b j • u j)
    (hn : (∑ j, h j • u j) ≠ 0) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧
      (Polynomial.aeval T p) z = ∑ j, h j • u j := by
  let p : Polynomial ℂ := ∑ j : Fin d,
    Polynomial.C (h j / b j) * Polynomial.X ^ (j : ℕ)
  have he : (Polynomial.aeval T p) z = ∑ j, h j • u j := by
    simp [p, mul_apply_eq_comp, hp, smul_smul, hb]
  refine ⟨p, ?_, he⟩
  intro hz
  exact hn (by simpa [hz] using he.symm)

theorem cut_strip_poly_of_strip_linear
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (M : Submodule ℂ H)
    (hlin : ∀ (a : ℂ) (x : H), T x - a • x ∈ M → x ∈ M) :
    ∀ (p : Polynomial ℂ), p ≠ 0 → ∀ x : H,
      (Polynomial.aeval T p) x ∈ M → x ∈ M := by
  suffices h : ∀ d : ℕ, ∀ p : Polynomial ℂ, p.natDegree = d → p ≠ 0 →
      ∀ x : H, (Polynomial.aeval T p) x ∈ M → x ∈ M by
    exact fun p => h _ p rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hd hp x hx
    by_cases h0 : p.natDegree = 0
    · have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hn : p.coeff 0 ≠ 0 := by
        intro hz
        exact hp (by simpa [hz] using hC)
      rw [hC, Polynomial.aeval_C, ContinuousLinearMap.algebraMap_apply] at hx
      simpa [smul_smul, hn] using M.smul_mem (p.coeff 0)⁻¹ hx
    · have hdeg : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp]
        exact_mod_cast h0
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hdeg
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
      have hn : q ≠ 0 := by
        rintro rfl
        exact hp (by simpa using hq)
      have hlt : q.natDegree < d := by
        rw [← hd, hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hn,
          Polynomial.natDegree_X_sub_C]
        omega
      apply ih _ hlt q rfl hn x
      apply hlin a
      simpa only [hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        mul_apply_eq_comp, sub_apply, ContinuousLinearMap.algebraMap_apply] using hx

theorem rank_one_head_membership
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {d : ℕ} (T : H →L[ℂ] H) (z : H) (u : Fin d → H)
    (b h : Fin d → ℂ) (hb : ∀ j, b j ≠ 0)
    (hp : ∀ j : Fin d, (T ^ (j : ℕ)) z = b j • u j)
    (hn : (∑ j, h j • u j) ≠ 0) (M : Submodule ℂ H)
    (hinv : ∀ x ∈ M, T x ∈ M)
    (hlin : ∀ (a : ℂ) (x : H), T x - a • x ∈ M → x ∈ M) :
    (∑ j, h j • u j) ∈ M ↔ z ∈ M := by
  constructor
  · intro hx
    obtain ⟨p, hne, he⟩ := finite_head_interpolant T z u b h hb hp hn
    exact cut_strip_poly_of_strip_linear T M hlin p hne z (he ▸ hx)
  · intro hz
    have hpow (k : ℕ) : (T ^ k) z ∈ M := by
      induction k with
      | zero => simpa using hz
      | succ k ih => simpa only [pow_succ' T, mul_apply_eq_comp] using hinv _ ih
    apply M.sum_mem
    intro j _
    have hj := hpow (j : ℕ)
    rw [hp] at hj
    exact M.smul_mem _ (by simpa [smul_smul, hb j] using M.smul_mem (b j)⁻¹ hj)
```
