import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


theorem divLift_chart_termination
    {K A B S : Type*} [CommRing K] [CommRing A] [CommRing B] [CommRing S]
    [Algebra K A] [Algebra K B] [Algebra K S]
    (e : Polynomial B ≃ₐ[K] A) (π : A →ₐ[K] S)
    (hs : Function.Surjective π)
    (hker : ∀ a, π a = 0 ↔ e Polynomial.X ∣ a) :
    ∃ (σ : S →ₐ[K] A) (δ : A → A),
      (∀ s, π (σ s) = s) ∧
      (∀ a, a = σ (π a) + e Polynomial.X * δ a) ∧
      ∀ a, ∃ k : ℕ, (δ^[k]) a = 0 := by
  let c : B →ₐ[K] Polynomial B :=
    { Polynomial.C with commutes' := fun _ => rfl }
  let g := (π.comp e.toAlgHom).comp c
  have hx : π (e Polynomial.X) = 0 := (hker _).mpr dvd_rfl
  have residue (p : Polynomial B) : π (e p) = g (p.coeff 0) := by
    change π (e p) = π (e (Polynomial.C (p.coeff 0)))
    have h := congrArg (fun q => π (e q)) (Polynomial.divX_mul_X_add p)
    simpa only [map_add, map_mul, hx, mul_zero, zero_add] using h.symm
  have gi : Function.Injective g := by
    intro b₁ b₂ hb
    apply sub_eq_zero.mp
    have hz : π (e (Polynomial.C (b₁ - b₂))) = 0 := by
      change g (b₁ - b₂) = 0
      rw [map_sub, hb, sub_self]
    obtain ⟨q, hq⟩ := (hker _).mp hz
    have h := congrArg (fun a => (e.symm a).eval 0) hq
    simpa [map_mul] using h
  have gs : Function.Surjective g := by
    intro s
    obtain ⟨a, rfl⟩ := hs s
    exact ⟨(e.symm a).coeff 0, by simpa using (residue (e.symm a)).symm⟩
  let t := AlgEquiv.ofBijective g ⟨gi, gs⟩
  let σ := (e.toAlgHom.comp c).comp t.symm.toAlgHom
  let δ := fun a => e (e.symm a).divX
  refine ⟨σ, δ, ?_, ?_, ?_⟩
  · intro s
    exact t.apply_symm_apply s
  · intro a
    let p := e.symm a
    have hr : π a = t (p.coeff 0) := by
      change π a = g (p.coeff 0)
      simpa only [p, AlgEquiv.apply_symm_apply] using residue p
    have hc : σ (π a) = e (Polynomial.C (p.coeff 0)) := by
      change e (Polynomial.C (t.symm (π a))) = _
      rw [hr, t.symm_apply_apply]
    rw [hc]
    calc
      a = e p := (e.apply_symm_apply a).symm
      _ = e (p.divX * Polynomial.X + Polynomial.C (p.coeff 0)) :=
        congrArg e (Polynomial.divX_mul_X_add p).symm
      _ = _ := by simp only [map_add, map_mul, p, δ, add_comm, mul_comm]
  · have step (k : ℕ) (a : A) (j : ℕ) :
        (e.symm ((δ^[k]) a)).coeff j = (e.symm a).coeff (j + k) := by
      induction k generalizing a with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply, ih]
        simp [δ, Polynomial.coeff_divX, Nat.add_assoc]
    intro a
    refine ⟨(e.symm a).natDegree + 1, e.symm.injective ?_⟩
    rw [map_zero]
    ext j
    rw [step, Polynomial.coeff_zero]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega

theorem divLift_termination_of_coordinate
    (n : ℕ) (F : MvPolynomial (Fin (n+1)) ℂ) (hcoord : IsCoordinate (n+1) F)
    (π : MvPolynomial (Fin (n+1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (hs : Function.Surjective π) (hker : ∀ a, π a = 0 ↔ F ∣ a) :
    ∃ (σ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ)
      (δ : MvPolynomial (Fin (n+1)) ℂ → MvPolynomial (Fin (n+1)) ℂ),
      (∀ s, π (σ s) = s) ∧ (∀ a, a = σ (π a) + F * δ a) ∧
      ∀ a, ∃ k : ℕ, (δ^[k]) a = 0 := by
  classical
  obtain ⟨φ, i, hi⟩ := hcoord
  let E := MvPolynomial.finSuccEquiv ℂ n
  let e := (E.symm.trans (MvPolynomial.renameEquiv ℂ (Equiv.swap 0 i))).trans φ
  have h0 : E.symm Polynomial.X = MvPolynomial.X 0 := by
    apply E.injective
    rw [AlgEquiv.apply_symm_apply]
    exact MvPolynomial.finSuccEquiv_X_zero.symm
  have he : e Polynomial.X = F := by
    change φ (MvPolynomial.rename (Equiv.swap 0 i) (E.symm Polynomial.X)) = F
    rw [h0, MvPolynomial.rename_X, Equiv.swap_apply_left, hi]
  simpa only [he] using
    (divLift_chart_termination e π hs (by simpa only [he] using hker))

theorem divLift_data_of_quotient
    (n : ℕ) (F : MvPolynomial (Fin (n+1)) ℂ) (h : QuotientIsPolynomialRing (n+1) F) :
    ∃ (π : MvPolynomial (Fin (n+1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ),
      Function.Surjective π ∧ (∀ a, π a = 0 ↔ F ∣ a) ∧
      ∃ (σ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ)
        (δ : MvPolynomial (Fin (n+1)) ℂ → MvPolynomial (Fin (n+1)) ℂ),
        (∀ b, π (σ b) = b) ∧ (∀ a, a = σ (π a) + F * δ a) := by
  classical
  obtain ⟨e⟩ := h
  let I := Ideal.span {F}
  let π := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I)
  have hs : Function.Surjective π := e.surjective.comp (Ideal.Quotient.mk_surjective (I := I))
  have hk (a) : π a = 0 ↔ F ∣ a := by
    change e (Ideal.Quotient.mk I a) = 0 ↔ F ∣ a
    rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  choose q hq using fun i : Fin n => hs (MvPolynomial.X i)
  let σ := MvPolynomial.aeval q
  have hσ : π.comp σ = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change π (MvPolynomial.aeval q (MvPolynomial.X i)) = MvPolynomial.X i
    rw [MvPolynomial.aeval_X, hq]
  have hr (b) : π (σ b) = b := DFunLike.congr_fun hσ b
  have hd (a) : F ∣ a - σ (π a) := (hk _).mp (by rw [map_sub, hr, sub_self])
  choose δ hδ using hd
  exact ⟨π, hs, hk, σ, δ, hr, fun a => by rw [← hδ a]; ring⟩

#check Polynomial.natDegree_map_le
#check Polynomial.mapRingHom
#check Polynomial.natDegree_lt_iff_coeff_eq_zero



end Problem
