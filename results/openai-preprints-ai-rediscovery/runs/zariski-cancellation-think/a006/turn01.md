```lean
private theorem reverse_polynomial_compositional_inverse
    {S : Type*} [CommRing S] (f g : Polynomial S)
    (h : f.comp g = Polynomial.X) : g.comp f = Polynomial.X := by
  classical
  nontriviality S
  let c := g.eval 0
  have ev (p : Polynomial S) : (p.comp g).eval 0 = p.eval c := by
    simp [c, Polynomial.eval_comp]
  have hfc : f.IsRoot c := by
    change f.eval c = 0
    rw [← ev f, h, Polynomial.eval_X]
  obtain ⟨k, hk⟩ := Polynomial.dvd_iff_isRoot.mpr hfc
  have hk' : (g - Polynomial.C c) * k.comp g = Polynomial.X := by
    calc
      _ = ((Polynomial.X - Polynomial.C c) * k).comp g := by
        simp [Polynomial.mul_comp, Polynomial.sub_comp]
      _ = f.comp g := by rw [← hk]
      _ = _ := h
  -- Substitution by g is injective even when S has nilpotents:
  -- g - C c divides X, so it can be cancelled at each root-factor removal.
  have ker : ∀ d (p : Polynomial S), p.natDegree = d → p.comp g = 0 → p = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro p hd hp
      have hpc : p.IsRoot c := by
        change p.eval c = 0
        rw [← ev p, hp, Polynomial.eval_zero]
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hpc
      by_cases hz : q = 0
      · simp [hq, hz]
      have hprod : (g - Polynomial.C c) * q.comp g = 0 := by
        simpa [hq, Polynomial.mul_comp, Polynomial.sub_comp] using hp
      have hx : Polynomial.X * q.comp g = 0 := by
        calc
          _ = k.comp g * ((g - Polynomial.C c) * q.comp g) := by
            rw [← hk']
            ring
          _ = 0 := by rw [hprod, mul_zero]
      have hqg : q.comp g = 0 := by
        ext i
        have hi := congrArg (fun z : Polynomial S => z.coeff (i + 1)) hx
        simpa [Polynomial.coeff_X_mul] using hi
      have hl : (Polynomial.X - Polynomial.C c).leadingCoeff * q.leadingCoeff ≠ 0 := by
        rw [(Polynomial.monic_X_sub_C c).leadingCoeff, one_mul]
        exact Polynomial.leadingCoeff_ne_zero.mpr hz
      have hlt : q.natDegree < d := by
        rw [← hd, hq, Polynomial.natDegree_mul' hl, Polynomial.natDegree_X_sub_C]
        omega
      rw [hq, ih _ hlt q rfl hqg, mul_zero]
  apply sub_eq_zero.mp
  apply ker _ _ rfl
  simp [Polynomial.sub_comp, Polynomial.comp_assoc, h]

/-- If a relative cylinder slice specializes to a polynomial in just one
variable, that polynomial has a two-sided compositional inverse. In particular,
for a slice `a*y + f(x)`, take `σ` to be reduction modulo `(a)` itself;
no squarefree reduction or characteristic assumption is needed. -/
theorem inverse_of_univariate_specialization_of_cylinder_slice
    {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing S]
    (e : Polynomial A ≃ₐ[R] Polynomial (Polynomial R))
    (σ : R →+* S) (f : Polynomial S)
    (hs : (e Polynomial.X).map (Polynomial.mapRingHom σ) = Polynomial.C f) :
    ∃ g : Polynomial S, f.comp g = Polynomial.X ∧ g.comp f = Polynomial.X := by
  let k : A →+* R :=
    ((Polynomial.constantCoeff : Polynomial R →+* R).comp
      (Polynomial.constantCoeff : Polynomial (Polynomial R) →+* Polynomial R)).comp
      (e.toRingEquiv.toRingHom.comp Polynomial.C)
  have hk (r : R) : k (algebraMap R A r) = r := by
    have hr := e.commutes r
    change e (Polynomial.C (algebraMap R A r)) = Polynomial.C (Polynomial.C r) at hr
    change Polynomial.constantCoeff
      (Polynomial.constantCoeff (e (Polynomial.C (algebraMap R A r)))) = r
    rw [hr] <;> simp
  let t := σ.comp k
  let H : Polynomial (Polynomial R) →+* Polynomial S :=
    (Polynomial.mapRingHom t).comp e.symm.toRingEquiv.toRingHom
  have hC (r : R) : H (Polynomial.C (Polynomial.C r)) = Polynomial.C (σ r) := by
    have hr := e.symm.commutes r
    change e.symm (Polynomial.C (Polynomial.C r)) = Polynomial.C (algebraMap R A r) at hr
    change (e.symm (Polynomial.C (Polynomial.C r))).map t = Polynomial.C (σ r)
    rw [hr, Polynomial.map_C]
    exact congrArg Polynomial.C (congrArg σ (hk r))
  let g := H (Polynomial.C Polynomial.X)
  let E : Polynomial S →+* Polynomial S := Polynomial.eval₂RingHom Polynomial.C g
  have inner : E.comp (Polynomial.mapRingHom σ) = H.comp Polynomial.C := by
    apply Polynomial.ringHom_ext
    · intro r
      change E ((Polynomial.C r).map σ) = H (Polynomial.C (Polynomial.C r))
      rw [Polynomial.map_C, hC]
      change Polynomial.eval₂ Polynomial.C g (Polynomial.C (σ r)) = _
      simp
    · change E (Polynomial.X.map σ) = g
      rw [Polynomial.map_X]
      change Polynomial.eval₂ Polynomial.C g Polynomial.X = g
      simp
  let F : Polynomial (Polynomial S) →+* Polynomial S :=
    Polynomial.eval₂RingHom E (H Polynomial.X)
  have outer : F.comp (Polynomial.mapRingHom (Polynomial.mapRingHom σ)) = H := by
    apply Polynomial.ringHom_ext
    · intro q
      change F ((Polynomial.C q).map (Polynomial.mapRingHom σ)) = H (Polynomial.C q)
      rw [Polynomial.map_C]
      change Polynomial.eval₂ E (H Polynomial.X) (Polynomial.C (q.map σ)) = _
      rw [Polynomial.eval₂_C]
      exact DFunLike.congr_fun inner q
    · change F (Polynomial.X.map (Polynomial.mapRingHom σ)) = H Polynomial.X
      rw [Polynomial.map_X]
      change Polynomial.eval₂ E (H Polynomial.X) Polynomial.X = _
      simp
  have hfg : f.comp g = Polynomial.X := by
    calc
      f.comp g = F (Polynomial.C f) := by
        change E f = Polynomial.eval₂ E (H Polynomial.X) (Polynomial.C f)
        simp
      _ = F ((e Polynomial.X).map (Polynomial.mapRingHom σ)) := congrArg F hs.symm
      _ = H (e Polynomial.X) := DFunLike.congr_fun outer _
      _ = Polynomial.X := by
        change (e.symm (e Polynomial.X)).map t = _
        simp
  exact ⟨g, hfg, reverse_polynomial_compositional_inverse f g hfg⟩
```
