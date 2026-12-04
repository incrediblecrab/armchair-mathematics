```lean
open MvPolynomial

set_option maxHeartbeats 800000 in
theorem exchange_square_critical_ideal {m : ℕ}
    (p : MvPolynomial (Fin (m + 1)) ℂ)
    (φ : MvPolynomial (Fin (m + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hφ : φ (X 0) = X 0 -
      aeval (Fin.cases ((X 0 : MvPolynomial (Fin (m + 1)) ℂ) ^ 2)
        (fun j : Fin m => X j.succ)) p) :
    Ideal.span (insert (1 - 4 * X 0 * (pderiv 0 p) ^ 2)
      (Set.range (fun j : Fin m => pderiv j.succ p))) = ⊤ := by
  classical
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let t : R := X 0
  let d : R := pderiv 0 p
  let S : R →ₐ[ℂ] R := aeval (Fin.cases (t ^ 2) (fun j : Fin m => X j.succ))
  change φ t = t - S p at hφ
  have sX (i : Fin (m + 1)) :
      S (X i) = (Fin.cases (t ^ 2) (fun j : Fin m => X j.succ) : Fin (m + 1) → R) i :=
    MvPolynomial.aeval_X _ _
  have s0 : S t = t ^ 2 := by simpa only [t, Fin.cases_zero] using sX 0
  have ss (j : Fin m) : S (X j.succ) = X j.succ := by
    simpa only [Fin.cases_succ] using sX j.succ
  let J : Ideal R := Ideal.span (insert (1 - 4 * t * d ^ 2)
    (Set.range (fun j : Fin m => pderiv j.succ p)))
  let A := R ⧸ J
  let q := Ideal.Quotient.mkₐ ℂ J
  have hcrit (j : Fin m) : q (pderiv j.succ p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (show pderiv j.succ p ∈ J from Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  have hrel : 1 - 4 * q t * q d ^ 2 = 0 := by
    have h : q (1 - 4 * t * d ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (show 1 - 4 * t * d ^ 2 ∈ J from Ideal.subset_span (Or.inl rfl))
    simpa only [map_sub, map_one, map_mul, map_ofNat, map_pow] using h
  let y : A := 2 * q t * q d
  have hy : y ^ 2 = q t := by
    dsimp only [y]
    linear_combination -(q t) * hrel
  have hdy : 2 * y * q d = 1 := by
    dsimp only [y]
    linear_combination -hrel
  let v : R →ₐ[ℂ] A := aeval (Fin.cases y (fun j : Fin m => q (X j.succ)))
  have vX (i : Fin (m + 1)) :
      v (X i) = (Fin.cases y (fun j : Fin m => q (X j.succ)) : Fin (m + 1) → A) i :=
    MvPolynomial.aeval_X _ _
  have vt : v t = y := by simpa only [t, Fin.cases_zero] using vX 0
  have vs : v.comp S = q := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change v (S t) = q t
      rw [s0, map_pow, vt, hy]
    · change v (S (X j.succ)) = q (X j.succ)
      rw [ss]
      simpa only [Fin.cases_succ] using vX j.succ
  have hvs (g : R) : v (S g) = q g := DFunLike.congr_fun vs g
  let D (g : R) : A := v (φ (pderiv 0 (φ.symm g)))
  have DC (c : ℂ) : D (C c) = 0 := by
    change v (φ (pderiv 0 (φ.symm (C c)))) = 0
    rw [show φ.symm (C c) = C c from φ.symm.commutes c]
    simp
  have Da (f g : R) : D (f + g) = D f + D g := by simp only [D, map_add]
  have Ds (f g : R) : D (f - g) = D f - D g := by simp only [D, map_sub]
  have Dm (f g : R) : D (f * g) = v f * D g + v g * D f := by
    simp [D, Derivation.leibniz, smul_eq_mul]
  have sC (c : ℂ) : S (C c) = C c := S.commutes c
  have chain (f : R) :
      D (S f) = ∑ j : Fin (m + 1), q (pderiv j f) * D (S (X j)) := by
    induction f using MvPolynomial.induction_on with
    | C c => simp [sC, DC]
    | add f g hf hg =>
      simp only [map_add, Da, add_mul, Finset.sum_add_distrib, ← hf, ← hg]
    | mul_X f j hf =>
      have hj : ∑ i : Fin (m + 1), q (pderiv i (X j)) * D (S (X i)) = D (S (X j)) := by
        rw [Finset.sum_eq_single j]
        · simp [MvPolynomial.pderiv_X]
        · intro i _ hi
          simp [MvPolynomial.pderiv_X, hi, Ne.symm hi]
        · simp
      simp only [map_mul S, Dm, hvs, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
        add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hj, ← hf]
  have off : ∀ j : Fin (m + 1), j ≠ 0 → q (pderiv j p) = 0 :=
    Fin.cases (fun h => (h rfl).elim) (fun j _ => hcrit j)
  have red : D (S p) = q d * D (S t) :=
    (chain p).trans (Finset.sum_eq_single (0 : Fin (m + 1))
      (fun j _ hj => by rw [off j hj, zero_mul]) (by simp))
  have hφD : D (φ t) = 1 := by
    change v (φ (pderiv 0 (φ.symm (φ (X 0))))) = 1
    rw [AlgEquiv.symm_apply_apply]
    simp [MvPolynomial.pderiv_X]
  have e : (1 : A) = D t - q d * (y * D t + y * D t) := calc
    1 = D (φ t) := hφD.symm
    _ = _ := by rw [hφ, Ds, red, s0, pow_two, Dm, vt]
  have hone : (1 : A) = 0 := by linear_combination e - (D t) * hdy
  change J = ⊤
  apply top_unique
  intro g _
  apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
  change q g = 0
  calc
    q g = q g * 1 := (mul_one _).symm
    _ = 0 := by rw [hone, mul_zero]
```
