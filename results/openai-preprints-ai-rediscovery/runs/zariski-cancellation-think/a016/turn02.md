```lean
open MvPolynomial

theorem polynomial_of_principal_point
    {σ A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (ι : A →ₐ[ℂ] MvPolynomial σ ℂ) (hι : Function.Injective ι)
    (χ : A →ₐ[ℂ] ℂ) (p : A) (hp : p ≠ 0) (hχ : χ p = 0)
    (hdiv : ∀ a : A, χ a = 0 → p ∣ a) :
    Nonempty (A ≃ₐ[ℂ] Polynomial ℂ) := by
  classical
  let F : Polynomial ℂ →ₐ[ℂ] A := Polynomial.aeval p
  have hχF : χ.comp F = Polynomial.aeval (0 : ℂ) := by
    apply Polynomial.algHom_ext
    simpa [F] using hχ
  have hp' : ι p ≠ 0 := fun h => hp (hι (h.trans (map_zero ι).symm))
  have hd : 0 < (ι p).totalDegree := by
    by_contra! h
    have hz : (ι p).totalDegree = 0 := Nat.eq_zero_of_le_zero h
    have he : ι p = C ((ι p).coeff 0) := by
      first | exact MvPolynomial.eq_C_of_totalDegree_zero hz | exact?
    have he' : p = algebraMap ℂ A ((ι p).coeff 0) :=
      hι (he.trans (ι.commutes _).symm)
    have hc : (ι p).coeff 0 = 0 := by
      simpa only [he', AlgHom.commutes, Algebra.algebraMap_self_apply] using
        (show χ (algebraMap ℂ A ((ι p).coeff 0)) = 0 from
          (congrArg χ he').symm.trans hχ)
    exact hp (he'.trans (by rw [hc, map_zero]))
  have hsurj : Function.Surjective F := by
    intro a
    generalize he : (ι a).totalDegree = k
    induction k using Nat.strong_induction_on generalizing a with
    | h k ih =>
      let c := χ a
      obtain ⟨b, hb⟩ := hdiv (a - algebraMap ℂ A c) (by simp [c])
      by_cases hb0 : b = 0
      · refine ⟨Polynomial.C c, ?_⟩
        simpa [F] using (sub_eq_zero.mp (by simpa [hb0] using hb)).symm
      have hb' : ι b ≠ 0 := fun h => hb0 (hι (h.trans (map_zero ι).symm))
      have hprod : (ι p * ι b).totalDegree =
          (ι p).totalDegree + (ι b).totalDegree := by
        first | exact MvPolynomial.totalDegree_mul_of_isDomain hp' hb' | exact?
      have eqn : ι a - C c = ι p * ι b := by
        simpa only [map_sub, map_mul, AlgHom.commutes] using congrArg ι hb
      have hle : (ι p * ι b).totalDegree ≤ k := by
        rw [← eqn]
        first
        | exact (MvPolynomial.totalDegree_sub _ _).trans (by simp [he])
        | rw [sub_eq_add_neg]
          exact (MvPolynomial.totalDegree_add _ _).trans (by simp [he])
      obtain ⟨f, hf⟩ := ih (ι b).totalDegree (by omega) b rfl
      refine ⟨Polynomial.C c + Polynomial.X * f, ?_⟩
      change F _ = a
      rw [map_add, map_mul, hf]
      change algebraMap ℂ A c + p * b = a
      linear_combination -hb
  have hker (f : Polynomial ℂ) (hf : F f = 0) : f = 0 := by
    generalize he : f.natDegree = k
    induction k using Nat.strong_induction_on generalizing f with
    | h k ih =>
      have hc : f.coeff 0 = 0 := by
        have h := DFunLike.congr_fun hχF f
        simpa [AlgHom.comp_apply, hf, Polynomial.aeval_def] using h.symm
      obtain ⟨g, hg⟩ : Polynomial.X ∣ f := by
        first | exact Polynomial.X_dvd_iff.mpr hc | exact?
      by_cases hg0 : g = 0
      · simp [hg, hg0]
      have hFg : F g = 0 := by
        rw [hg, map_mul] at hf
        exact (mul_eq_zero.mp hf).resolve_left (by simpa [F] using hp)
      have hdg : g.natDegree < k := by
        rw [hg, Polynomial.natDegree_mul Polynomial.X_ne_zero hg0,
          Polynomial.natDegree_X] at he
        omega
      exact (hg0 (ih _ hdg g hFg rfl)).elim
  exact ⟨(AlgEquiv.ofBijective F
    ⟨fun f g h => sub_eq_zero.mp (hker _ (by rw [map_sub, h, sub_self])), hsurj⟩).symm⟩

#find ringKrullDim (MvPolynomial _ _) = _
#find ringKrullDim (Polynomial _) = _
#find _ ≤ Order.krullDim _
```
