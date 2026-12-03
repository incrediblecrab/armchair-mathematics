```lean
open scoped Polynomial

theorem poleDescent_surjective
    {k B R : Type*} [Field k] [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]
    (b : B →ₐ[k] R) (F : R) (pole : R → ℕ)
    (hconst : ∀ (r : R) (s : B), pole (r - b s) ≤ pole r)
    (hgrow : ∀ q : R, q ≠ 0 → pole q < pole (F * q))
    (hres : ∀ r : R, ∃ s : B, r - b s ∈ Ideal.span {F}) :
    Function.Surjective (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)) := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have lift : ∀ d : ℕ, ∀ r : R, pole r = d → ∃ p, E p = r := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro r hd
      obtain ⟨s, hs⟩ := hres r
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hs
      have hEC : E (Polynomial.C s) = b s := by simp [E, Polynomial.eval₂AlgHom_apply]
      by_cases hz : q = 0
      · rw [hz, mul_zero, sub_eq_zero] at hq
        exact ⟨_, hEC.trans hq.symm⟩
      have hlt : pole q < d := calc
        pole q < pole (F * q) := hgrow _ hz
        _ = pole (r - b s) := congrArg pole hq.symm
        _ ≤ pole r := hconst _ _
        _ = d := hd
      obtain ⟨p, hp⟩ := ih _ hlt q rfl
      have hEX : E Polynomial.X = F := by simp [E, Polynomial.eval₂AlgHom_apply]
      refine ⟨Polynomial.C s + Polynomial.X * p, ?_⟩
      rw [map_add, map_mul, hEC, hEX, hp, ← hq]
      abel
  exact fun r => lift _ r rfl

theorem isCoordinate_of_poleDescent {m : ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℂ)
    (e : (MvPolynomial (Fin (m + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hsec : ∀ s, e (Ideal.Quotient.mk (Ideal.span {F}) (b s)) = s)
    (pole : MvPolynomial (Fin (m + 1)) ℂ → ℕ)
    (hconst : ∀ r s, pole (r - b s) ≤ pole r)
    (hgrow : ∀ q, q ≠ 0 → pole q < pole (F * q)) :
    IsCoordinate (m + 1) F := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  let ρ := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have hρb (s) : ρ (b s) = s := hsec s
  have hqF : Ideal.Quotient.mk (Ideal.span {F}) F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hρF : ρ F = 0 := by
    change e (Ideal.Quotient.mk (Ideal.span {F}) F) = 0
    rw [hqF, map_zero]
  have hF : F ≠ 0 := by
    have hd := Problem.quotientPolynomial_totalDegree_pos (n := m + 1) (by omega) (F := F) ⟨e⟩
    intro hz
    simp [hz] at hd
  have hEC (s) : E (Polynomial.C s) = b s := by simp [E, Polynomial.eval₂AlgHom_apply]
  have hEX : E Polynomial.X = F := by simp [E, Polynomial.eval₂AlgHom_apply]
  have red (p : (MvPolynomial (Fin m) ℂ)[X]) : ρ (E p) = p.coeff 0 := calc
    ρ (E p) = ρ (E (Polynomial.X * p.divX + Polynomial.C (p.coeff 0))) :=
      congrArg (fun t => ρ (E t)) (Polynomial.X_mul_divX_add p).symm
    _ = _ := by simp only [map_add, map_mul, hEX, hEC, hρF, hρb, zero_mul, zero_add]
  have hinj : Function.Injective E := by
    apply (injective_iff_map_eq_zero E).2
    intro p
    refine Polynomial.recOnHorner (M := fun t => E t = 0 → t = 0) p (fun _ => rfl) ?_ ?_
    · intro t a ht ha _ hz
      have h := red (t + Polynomial.C a)
      rw [hz, map_zero] at h
      exact (ha (by simpa [ht] using h.symm)).elim
    · intro t _ ih hz
      rw [map_mul, hEX] at hz
      rw [ih ((mul_eq_zero.mp hz).resolve_right hF), zero_mul]
  have hsurj : Function.Surjective E := by
    apply poleDescent_surjective b F pole hconst hgrow
    intro r
    refine ⟨ρ r, Ideal.Quotient.eq.mp (e.injective ?_)⟩
    exact (hsec _).symm
  have hbij : Function.Bijective E := ⟨hinj, hsurj⟩
  refine ⟨(MvPolynomial.finSuccEquiv ℂ m).trans (AlgEquiv.ofBijective E hbij), 0, ?_⟩
  rw [AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero]
  exact hEX

noncomputable def gapFiberEquivUnits {A : Type*} [CommRing A] (c : Aˣ) (r : ℕ) :
    {p : A × A // p.1 + p.2 * p.1 ^ (r + 1) = (c : A)} ≃ Aˣ := by
  have hu (p : {p : A × A // p.1 + p.2 * p.1 ^ (r+1) = (c : A)}) :
      IsUnit p.val.1 := by
    have he : p.val.1 * (1 + p.val.2 * p.val.1 ^ r) = (c : A) := calc
      _ = p.val.1 + p.val.2 * p.val.1 ^ (r+1) := by rw [pow_succ]; ring
      _ = _ := p.property
    exact isUnit_of_mul_isUnit_left (he.symm ▸ c.isUnit)
  refine
    { toFun := fun p => (hu p).unit
      invFun := fun u => ⟨((u : A), ((c : A) - (u : A)) * (↑(u⁻¹) : A) ^ (r+1)), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change (u : A) + (((c : A) - (u : A)) * (↑(u⁻¹) : A) ^ (r+1)) *
        (u : A) ^ (r+1) = (c : A)
    rw [mul_assoc, ← mul_pow]
    simp
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · exact (hu p).unit_spec
    · let u := (hu p).unit
      change ((c : A) - (u : A)) * (↑(u⁻¹) : A) ^ (r+1) = p.val.2
      have hx : (u : A) = p.val.1 := (hu p).unit_spec
      have ha : (c : A) - (u : A) = p.val.2 * (u : A) ^ (r+1) := calc
        _ = (p.val.1 + p.val.2 * p.val.1 ^ (r+1)) - (u : A) :=
          congrArg (fun v : A => v - (u : A)) p.property.symm
        _ = _ := by rw [hx]; ring
      rw [ha, mul_assoc, ← mul_pow]
      simp
  · intro u
    apply Units.ext
    exact (hu _).unit_spec

def gapLineFiberEquiv {A : Type*} (c : A) :
    {p : A × A // p.1 = c} ≃ A where
  toFun p := p.val.2
  invFun t := ⟨(c, t), rfl⟩
  left_inv := by
    rintro ⟨⟨x, t⟩, h⟩
    change x = c at h
    subst x
    rfl
  right_inv _ := rfl
```
