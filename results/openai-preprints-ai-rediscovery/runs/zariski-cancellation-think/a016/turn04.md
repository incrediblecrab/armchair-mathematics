```lean
open MvPolynomial

set_option maxHeartbeats 1000000 in
theorem polynomial_of_principal_point
    {σ A : Type} [CommRing A] [Algebra ℂ A]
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
        simp [Polynomial.coeff_C, hk, Polynomial.coeff_eq_zero_of_natDegree_lt hk']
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
    simp [h] at hd
  let F : Polynomial ℂ →ₐ[ℂ] A := Polynomial.aeval p
  have FC (c : ℂ) : F (Polynomial.C c) = algebraMap ℂ A c := Polynomial.aeval_C p c
  have FX : F Polynomial.X = p := Polynomial.aeval_X p
  have hsurj : Function.Surjective F := by
    intro a
    generalize he : (I a).natDegree = k
    induction k using Nat.strong_induction_on generalizing a with
    | ind k ih =>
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
    | ind k ih =>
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
        have hprod := congrArg I hf
        rw [map_mul, map_zero, mul_eq_zero] at hprod
        apply hI
        rw [map_zero]
        exact hprod.resolve_left hpI
      have hlt : g.natDegree < k := by
        rw [heq, Polynomial.natDegree_mul Polynomial.X_ne_zero hg0,
          Polynomial.natDegree_X] at he
        omega
      exact (hg0 (by apply ih _ hlt <;> first | assumption | rfl)).elim
  exact ⟨(AlgEquiv.ofBijective F
    ⟨fun f g h => sub_eq_zero.mp (hker _ (by rw [map_sub, h, sub_self])), hsurj⟩).symm⟩

set_option maxHeartbeats 1500000 in
private theorem principal_kernel_of_plane_to_line
    {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (hd : ringKrullDim R = 2) (hC : ringKrullDim ℂ = 0)
    (f : R →+* Polynomial ℂ) (hs : Function.Surjective f) :
    ∃ p : R, p ≠ 0 ∧ f p = 0 ∧ ∀ a : R, f a = 0 → p ∣ a := by
  classical
  obtain ⟨a, ha, hfa⟩ : ∃ a : R, a ≠ 0 ∧ f a = 0 := by
    by_contra h
    have hi : Function.Injective f := by
      intro x y hxy
      apply sub_eq_zero.mp
      by_contra hn
      exact h ⟨x - y, hn, by rw [map_sub, hxy, sub_self]⟩
    have he := (RingEquiv.ofBijective f ⟨hi, hs⟩).ringKrullDim
    rw [hd, Polynomial.ringKrullDim_of_isNoetherianRing, hC] at he
    norm_num at he
  have factor (x : R) : x ≠ 0 → f x = 0 → ∃ p : R, Prime p ∧ f p = 0 := by
    first
    | induction x using UniqueFactorizationMonoid.induction_on_prime
    | induction x using WfDvdMonoid.induction_on_irreducible
    · simp
    · rename_i u
      intro _ hu
      exfalso
      first
      | exact (u.isUnit.map f).ne_zero hu
      | exact (u.map f).ne_zero hu
    · intro hn hx
      have hab := not_or.mp (mt mul_eq_zero.mpr hn)
      rw [map_mul, mul_eq_zero] at hx
      rcases hx with hh | hh <;> first
        | exact ⟨_, ‹Prime _›, hh⟩
        | exact ⟨_, (‹Irreducible _›).prime, hh⟩
        | solve_by_elim [hab.1, hab.2]
  obtain ⟨p, hp, hfp⟩ := factor a ha hfa
  let t : R →+* ℂ := (Polynomial.constantCoeff : Polynomial ℂ →+* ℂ).comp f
  let P₀ : PrimeSpectrum R := ⟨⊥, inferInstance⟩
  let P₁ : PrimeSpectrum R := ⟨Ideal.span {p}, by
    first | exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp | exact?⟩
  let P₂ : PrimeSpectrum R := ⟨RingHom.ker f, by
    first | infer_instance | exact RingHom.ker_isPrime _ | exact Ideal.comap_isPrime _ _⟩
  let P₃ : PrimeSpectrum R := ⟨RingHom.ker t, by
    first | infer_instance | exact RingHom.ker_isPrime _ | exact Ideal.comap_isPrime _ _⟩
  have h₀₁ : P₀ < P₁ := by
    change (⊥ : Ideal R) < Ideal.span {p}
    apply lt_of_le_of_ne bot_le
    intro he
    have hm : p ∈ (Ideal.span {p} : Ideal R) := Ideal.subset_span (by simp)
    rw [← he] at hm
    exact hp.ne_zero hm
  have h₁₂ : P₁ ≤ P₂ := by
    change Ideal.span {p} ≤ RingHom.ker f
    apply Ideal.span_le.mpr
    intro x hx
    obtain rfl : x = p := Set.mem_singleton_iff.mp hx
    exact hfp
  have h₂₃ : P₂ < P₃ := by
    apply lt_of_le_of_ne
    · change RingHom.ker f ≤ RingHom.ker t
      intro x hx
      change Polynomial.constantCoeff (f x) = 0
      rw [show f x = 0 from hx, map_zero]
    · intro he
      obtain ⟨y, hy⟩ := hs Polynomial.X
      have hm : y ∈ P₃.asIdeal := by
        change (f y).coeff 0 = 0
        rw [hy]
        exact Polynomial.coeff_X_zero
      rw [← he] at hm
      exact Polynomial.X_ne_zero (hy.symm.trans (show f y = 0 from hm))
  have heq : P₁ = P₂ := by
    by_contra hn
    let s : Order.LTSeries (PrimeSpectrum R) :=
      ⟨3, ![P₀, P₁, P₂, P₃], by
        intro i
        fin_cases i
        · exact h₀₁
        · exact lt_of_le_of_ne h₁₂ hn
        · exact h₂₃⟩
    have hh : 3 ≤ ringKrullDim R := s.length_le_krullDim
    rw [hd] at hh
    norm_num at hh
  refine ⟨p, hp.ne_zero, hfp, fun x hx => ?_⟩
  have hm : x ∈ P₂.asIdeal := hx
  rw [← heq] at hm
  exact Ideal.mem_span_singleton.mp hm

set_option maxHeartbeats 1500000 in
theorem cancellation_of_plane_cylinder (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) := by
  classical
  let B := MvPolynomial (Fin 2) ℂ
  let ι : A →ₐ[ℂ] B := e.toAlgHom.comp Polynomial.CAlgHom
  have hι : Function.Injective ι := e.injective.comp Polynomial.C_injective
  let χ : A →ₐ[ℂ] ℂ := (MvPolynomial.aeval (0 : Fin 2 → ℂ)).comp ι
  let f : B →+* Polynomial ℂ :=
    (Polynomial.mapRingHom χ.toRingHom).comp e.symm.toAlgHom.toRingHom
  have hs : Function.Surjective f := by
    intro g
    refine ⟨e (g.map (algebraMap ℂ A)), ?_⟩
    change (e.symm (e (g.map (algebraMap ℂ A)))).map χ.toRingHom = g
    rw [e.symm_apply_apply]
    apply Polynomial.ext
    intro j
    simpa only [Polynomial.coeff_map] using χ.commutes (g.coeff j)
  have hC : ringKrullDim ℂ = 0 := by first | (simp; done) | exact?
  have hd : ringKrullDim B = 2 := by
    change ringKrullDim (MvPolynomial (Fin 2) ℂ) = 2
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, hC]
    first | (norm_num; done) | (norm_num [ENat.card_eq_coe_fintype_card]; done) | decide
  obtain ⟨p, hp, hfp, hg⟩ := principal_kernel_of_plane_to_line hd hC f hs
  let u := e.symm p
  let b := u.coeff 0
  have hu : u ≠ 0 := fun h => hp (e.symm.injective (h.trans (map_zero e.symm).symm))
  have hmap : u.map χ.toRingHom = 0 := hfp
  have hc (j : ℕ) : χ (u.coeff j) = 0 := by
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
      congrArg (fun q : Polynomial ℂ => q.coeff j) hmap
  have hdiv (a : A) (ha : χ a = 0) : b ∣ a := by
    have hfa : f (e (Polynomial.C a)) = 0 := by
      change (e.symm (e (Polynomial.C a))).map χ.toRingHom = 0
      rw [e.symm_apply_apply, Polynomial.map_C]
      change Polynomial.C (χ a) = 0
      rw [ha, map_zero]
    obtain ⟨v, hv⟩ := hg _ hfa
    have hv' : Polynomial.C a = u * e.symm v := by
      simpa only [map_mul, e.symm_apply_apply] using congrArg e.symm hv
    refine ⟨(e.symm v).coeff 0, ?_⟩
    simpa [b, Polynomial.coeff_mul] using
      congrArg (fun q : Polynomial A => q.coeff 0) hv'
  have hb : b ≠ 0 := by
    intro h
    apply hu
    apply Polynomial.ext
    intro j
    simpa [h] using hdiv _ (hc j)
  obtain ⟨T⟩ := polynomial_of_principal_point ι hι χ b hb (hc 0) hdiv
  refine ⟨T.trans ?_⟩
  let F : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ := Polynomial.aeval (X 0)
  let G : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval fun _ => Polynomial.X
  have FX : F Polynomial.X = X 0 := Polynomial.aeval_X _
  have GX (j : Fin 1) : G (X j) = Polynomial.X := MvPolynomial.aeval_X _ _
  apply AlgEquiv.ofAlgHom F G
  · apply MvPolynomial.algHom_ext
    intro j
    change F (G (X j)) = X j
    rw [GX, FX, Subsingleton.elim j (0 : Fin 1)]
  · apply Polynomial.algHom_ext
    change G (F Polynomial.X) = Polynomial.X
    rw [FX, GX]
```
