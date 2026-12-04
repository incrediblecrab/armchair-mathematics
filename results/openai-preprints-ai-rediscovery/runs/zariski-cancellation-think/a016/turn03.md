```lean
open MvPolynomial

set_option maxHeartbeats 1000000 in
theorem polynomial_of_principal_point
    {σ A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (ι : A →ₐ[ℂ] MvPolynomial σ ℂ) (hι : Function.Injective ι)
    (χ : A →ₐ[ℂ] ℂ) (p : A) (hp : p ≠ 0) (hχ : χ p = 0)
    (hdiv : ∀ a : A, χ a = 0 → p ∣ a) :
    Nonempty (A ≃ₐ[ℂ] Polynomial ℂ) := by
  classical
  let R := MvPolynomial σ ℂ
  let S : R →ₐ[ℂ] Polynomial R := MvPolynomial.aeval fun i : σ =>
    Polynomial.C (X i : R) * Polynomial.X
  let E (d : R) : Polynomial R →ₐ[ℂ] R :=
    Polynomial.eval₂AlgHom (AlgHom.id ℂ R) d (fun _ => Commute.all _ _)
  let J : R →ₐ[ℂ] ℂ := MvPolynomial.aeval (0 : σ → ℂ)
  have sx (i : σ) : S (X i) = Polynomial.C (X i : R) * Polynomial.X :=
    MvPolynomial.aeval_X _ _
  have jx (i : σ) : J (X i) = 0 := MvPolynomial.aeval_X _ _
  have ec (d r : R) : E d (Polynomial.C r) = r := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have ex (d : R) : E d Polynomial.X = d := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have h₁ : (E 1).comp S = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    change E 1 (S (X i)) = X i
    rw [sx, map_mul, ec, ex, mul_one]
  have h₀ : (E 0).comp S = (Algebra.ofId ℂ R).comp J := by
    apply MvPolynomial.algHom_ext
    intro i
    change E 0 (S (X i)) = (Algebra.ofId ℂ R) (J (X i))
    rw [sx, map_mul, ex, mul_zero, jx, map_zero]
  have left (r : R) : E 1 (S r) = r := DFunLike.congr_fun h₁ r
  let I := S.comp ι
  have hI : Function.Injective I := by
    intro a b hab
    exact hι ((left (ι a)).symm.trans ((congrArg (E 1) hab).trans (left (ι b))))
  have ic (c : ℂ) : I (algebraMap ℂ A c) = Polynomial.C (C c : R) := I.commutes c
  have hd : 0 < (I p).natDegree := by
    by_contra! hn
    have hc : I p = Polynomial.C ((I p).coeff 0) := by
      apply Polynomial.ext
      intro k
      by_cases hk : k = 0
      · subst k; simp
      · have hk' : (I p).natDegree < k := by omega
        simp [Polynomial.coeff_C, hk, Ne.symm hk, Polynomial.coeff_eq_zero_of_natDegree_lt hk']
    have hflat : E 1 (I p) = E 0 (I p) := by rw [hc]; simp only [ec]
    have he : ι p = algebraMap ℂ R (J (ι p)) :=
      (left (ι p)).symm.trans (hflat.trans (DFunLike.congr_fun h₀ (ι p)))
    have he' : p = algebraMap ℂ A (J (ι p)) := hι (he.trans (ι.commutes _).symm)
    have hz : J (ι p) = 0 := by
      simpa only [AlgHom.commutes, Algebra.algebraMap_self_apply] using
        (congrArg χ he').symm.trans hχ
    exact hp (he'.trans (by rw [hz, map_zero]))
  have hpI : I p ≠ 0 := by
    intro h
    simpa [h] using hd
  let F : Polynomial ℂ →ₐ[ℂ] A := Polynomial.aeval p
  have FC (c : ℂ) : F (Polynomial.C c) = algebraMap ℂ A c := Polynomial.aeval_C p c
  have FX : F Polynomial.X = p := Polynomial.aeval_X p
  have hsurj : Function.Surjective F := by
    intro a
    generalize he : (I a).natDegree = k
    induction k using Nat.strong_induction_on generalizing a with
    | h k ih =>
      let c := χ a
      obtain ⟨b, hb⟩ := hdiv (a - algebraMap ℂ A c) (by simp [c])
      by_cases hb0 : b = 0
      · have ha : a = algebraMap ℂ A c := sub_eq_zero.mp (by simpa [hb0] using hb)
        exact ⟨Polynomial.C c, (FC c).trans ha.symm⟩
      have hbI : I b ≠ 0 := fun h => hb0 (hI (h.trans (map_zero I).symm))
      have hprod := Polynomial.natDegree_mul hpI hbI
      have eqn : I a - Polynomial.C (C c : R) = I p * I b := by
        simpa only [map_sub, map_mul, ic] using congrArg I hb
      have hle : (I p * I b).natDegree ≤ k := by
        rw [← eqn]
        exact (Polynomial.natDegree_sub_le _ _).trans (by simp [he])
      obtain ⟨f, hf⟩ := ih (I b).natDegree (by omega) b rfl
      refine ⟨Polynomial.C c + Polynomial.X * f, ?_⟩
      rw [map_add, map_mul, FC, FX, hf]
      linear_combination -hb
  have hker (f : Polynomial ℂ) (hf : F f = 0) : f = 0 := by
    generalize he : f.natDegree = k
    induction k using Nat.strong_induction_on generalizing f with
    | h k ih =>
      obtain ⟨g, hg⟩ := Polynomial.X_dvd_sub_C (p := f)
      have hh := congrArg (fun r : Polynomial ℂ => χ (F r)) hg
      change χ (F (f - Polynomial.C (f.coeff 0))) = χ (F (Polynomial.X * g)) at hh
      have hc : f.coeff 0 = 0 := by
        simpa only [map_sub, map_mul, FC, FX, hf, map_zero, AlgHom.commutes,
          Algebra.algebraMap_self_apply, hχ, zero_mul, zero_sub, neg_eq_zero] using hh
      have heq : f = Polynomial.X * g := by simpa [hc] using hg
      by_cases hg0 : g = 0
      · simpa [hg0] using heq
      have hFg : F g = 0 := by
        rw [heq, map_mul, FX] at hf
        exact (mul_eq_zero.mp hf).resolve_left hp
      have hlt : g.natDegree < k := by
        rw [heq, Polynomial.natDegree_mul Polynomial.X_ne_zero hg0,
          Polynomial.natDegree_X] at he
        omega
      exact (hg0 (ih _ hlt g hFg rfl)).elim
  exact ⟨(AlgEquiv.ofBijective F
    ⟨fun f g h => sub_eq_zero.mp (hker _ (by rw [map_sub, h, sub_self])), hsurj⟩).symm⟩

section
variable {R : Type} [CommRing R] (I : Ideal R)
set_option maxHeartbeats 1500000 in
#find _ + ringKrullDim (R ⧸ I) ≤ ringKrullDim R
set_option maxHeartbeats 1500000 in
#find ringKrullDim (R ⧸ I) + _ ≤ ringKrullDim R
set_option maxHeartbeats 1500000 in
#find I.height = 1 ↔ _
set_option maxHeartbeats 1500000 in
#find _ ↔ ringKrullDim R ≤ 1
set_option maxHeartbeats 1500000 in
#find (_ ≃+* _) → ringKrullDim _ = ringKrullDim _
end
```
