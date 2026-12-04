```lean
private theorem projection_factor_of_constant {R : Type} [CommRing R] [IsDomain R]
    {p : Polynomial R} {a : R} (ha : a ≠ 0) (hd : p ∣ Polynomial.C a) :
    p = Polynomial.C (p.coeff 0) := by
  obtain ⟨q, hq⟩ := hd
  have hn : Polynomial.C a ≠ 0 := by simpa using ha
  have hp0 : p ≠ 0 := by
    intro hz
    exact hn (by simpa only [hz, zero_mul] using hq)
  have hq0 : q ≠ 0 := by
    intro hz
    exact hn (by simpa only [hz, mul_zero] using hq)
  have he := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hp0 hq0] at he
  exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)

theorem cylinder_base_splits_under_hyperplane_projection
    {A B : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing B] [IsDomain B] [Algebra ℂ B]
    (e : Polynomial A ≃ₐ[ℂ] Polynomial B)
    (hstable : ∀ a : A, ∃ b : A,
      e (Polynomial.C b) = Polynomial.C ((e (Polynomial.C a)).coeff 0)) :
    (∃ H : A ≃ₐ[ℂ] B, ∀ a : A, e (Polynomial.C a) = Polynomial.C (H a)) ∨
    ((∃ t : A, e (Polynomial.C t) = Polynomial.X) ∧
      ∀ p : Polynomial B, (∃ a : A, e (Polynomial.C a) = p) ↔
        ∀ j : ℕ, ∃ a : A, e (Polynomial.C a) = Polynomial.C (p.coeff j)) := by
  classical
  let S : Subalgebra ℂ (Polynomial B) :=
    (e.toAlgHom.comp (Polynomial.CAlgHom : A →ₐ[ℂ] Polynomial A)).range
  have hproj {p : Polynomial B} (hp : p ∈ S) : Polynomial.C (p.coeff 0) ∈ S := by
    obtain ⟨a, ha⟩ := hp
    change e (Polynomial.C a) = p at ha
    rw [← ha]
    exact hstable a
  have hfactor {p q : Polynomial B} (hpq : p * q ∈ S) (hn : p * q ≠ 0) :
      p ∈ S := by
    obtain ⟨a, ha⟩ := hpq
    change e (Polynomial.C a) = p * q at ha
    have ha0 : a ≠ 0 := by
      intro hz
      exact hn (by rw [← ha, hz, map_zero, map_zero])
    have hd : e.symm p ∣ Polynomial.C a := by
      refine ⟨e.symm q, ?_⟩
      simpa only [e.symm_apply_apply, map_mul] using congrArg e.symm ha
    have he := projection_factor_of_constant ha0 hd
    refine ⟨(e.symm p).coeff 0, ?_⟩
    change e (Polynomial.C ((e.symm p).coeff 0)) = p
    rw [← he, e.apply_symm_apply]
  have hdvd (p : Polynomial B) : Polynomial.X ∣ p - Polynomial.C (p.coeff 0) :=
    Polynomial.X_dvd_sub_C (p := p)
  by_cases hx : (Polynomial.X : Polynomial B) ∈ S
  · right
    refine ⟨hx, ?_⟩
    have hcoeff (j : ℕ) : ∀ p : Polynomial B, p ∈ S → Polynomial.C (p.coeff j) ∈ S := by
      induction j with
      | zero => exact fun _ hp => hproj hp
      | succ j ih =>
        intro p hp
        obtain ⟨q, hq⟩ := hdvd p
        have hprod := S.sub_mem hp (hproj hp)
        rw [hq, mul_comm Polynomial.X q] at hprod
        have hmem : q ∈ S := by
          by_cases hz : q = 0
          · rw [hz]; exact S.zero_mem
          · exact hfactor hprod (mul_ne_zero hz Polynomial.X_ne_zero)
        have hc : p.coeff (j + 1) = q.coeff j := by
          rw [mul_comm Polynomial.X q] at hq
          simpa [Polynomial.coeff_C, Polynomial.coeff_mul_X] using
            congrArg (fun r : Polynomial B => r.coeff (j + 1)) hq
        rw [hc]
        exact ih q hmem
    intro p
    change p ∈ S ↔ ∀ j : ℕ, Polynomial.C (p.coeff j) ∈ S
    constructor
    · exact fun hp j => hcoeff j p hp
    · intro h
      rw [p.as_sum_support_C_mul_X_pow]
      exact S.sum_mem fun j _ => S.mul_mem (h j) (S.pow_mem hx j)
  · left
    have hfix (a : A) : e (Polynomial.C a) = Polynomial.C ((e (Polynomial.C a)).coeff 0) := by
      have hp : e (Polynomial.C a) ∈ S := ⟨a, rfl⟩
      obtain ⟨q, hq⟩ := hdvd (e (Polynomial.C a))
      have hprod := S.sub_mem hp (hproj hp)
      by_contra hnc
      have hn := sub_ne_zero.mpr hnc
      rw [hq] at hprod hn
      exact hx (hfactor hprod hn)
    have hs : ¬ ∃ b : B, e (Polynomial.X : Polynomial A) = Polynomial.C b := by
      rintro ⟨b, hb⟩
      have hc (p : Polynomial A) : ∃ v : B, e p = Polynomial.C v := by
        induction p using Polynomial.induction_on with
        | C a => exact ⟨_, hfix a⟩
        | add p q hp hq =>
          obtain ⟨v, hv⟩ := hp
          obtain ⟨w, hw⟩ := hq
          exact ⟨v + w, by rw [map_add, hv, hw, map_add]⟩
        | monomial j a ih =>
          obtain ⟨v, hv⟩ := ih
          exact ⟨v * b, by rw [pow_succ, ← mul_assoc, map_mul, hv, hb, map_mul]⟩
      obtain ⟨v, hv⟩ := hc (e.symm Polynomial.X)
      rw [e.apply_symm_apply] at hv
      simpa [Polynomial.coeff_C] using congrArg (fun p : Polynomial B => p.coeff 1) hv
    let F : A →ₐ[ℂ] B := ((qc_cc B).comp e.toAlgHom).comp Polynomial.CAlgHom
    let G : B →ₐ[ℂ] A := ((qc_cc A).comp e.symm.toAlgHom).comp Polynomial.CAlgHom
    have hF (a : A) : e (Polynomial.C a) = Polynomial.C (F a) := hfix a
    have hGF (a : A) : G (F a) = a := by
      change (e.symm (Polynomial.C (F a))).coeff 0 = a
      rw [← hF, e.symm_apply_apply, Polynomial.coeff_C_zero]
    have hFG (b : B) : F (G b) = b := by
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := e.symm (Polynomial.C b))
      change e.symm (Polynomial.C b) - Polynomial.C (G b) = Polynomial.X * q at hq
      have hd : e Polynomial.X ∣ Polynomial.C (b - F (G b)) := by
        refine ⟨e q, ?_⟩
        simpa only [map_sub, map_mul, e.apply_symm_apply, hF] using congrArg e hq
      by_contra hn
      exact hs ⟨_, projection_factor_of_constant (sub_ne_zero.mpr (Ne.symm hn)) hd⟩
    exact ⟨AlgEquiv.ofAlgHom F G (AlgHom.ext fun b => hFG b) (AlgHom.ext fun a => hGF a), hF⟩
```
