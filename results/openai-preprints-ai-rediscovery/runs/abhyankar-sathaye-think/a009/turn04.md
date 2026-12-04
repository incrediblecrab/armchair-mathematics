```lean
open MvPolynomial
open scoped Polynomial

-- Only one direction of the proposed change of generators needs checking:
-- the old variables must be polynomial expressions in the new ones modulo F.
set_option maxHeartbeats 1600000 in
theorem quotient_of_residue_generators {m : ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℂ)
    (u : Fin m → MvPolynomial (Fin (m + 1)) ℂ)
    (v : Fin (m + 1) → MvPolynomial (Fin m) ℂ)
    (hdeg : 0 < ((finSuccEquiv ℂ m) F).natDegree)
    (hgen : ∀ i, F ∣ X i - aeval u (v i)) :
    QuotientIsPolynomialRing (m + 1) F := by
  classical
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let B := MvPolynomial (Fin m) ℂ
  let e := finSuccEquiv ℂ m
  let I : Ideal R := Ideal.span {F}
  let π := Ideal.Quotient.mkₐ ℂ I
  let s : B →ₐ[ℂ] (R ⧸ I) := π.comp (aeval u)
  let t : R →ₐ[ℂ] B := aeval v
  have htX (i : Fin (m + 1)) : t (X i) = v i := aeval_X _ _
  have hst : s.comp t = π := by
    apply MvPolynomial.algHom_ext
    intro i
    change s (t (X i)) = π (X i)
    rw [htX]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hgen i))).symm
  have hsurj : Function.Surjective s := by
    intro a
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I a
    exact ⟨t r, DFunLike.congr_fun hst r⟩

  let c : B →ₐ[ℂ] R := e.symm.toAlgHom.comp Polynomial.CAlgHom
  let j := π.comp c
  have hj : Function.Injective j := by
    intro a b hab
    change Ideal.Quotient.mk I (e.symm (Polynomial.C a)) =
      Ideal.Quotient.mk I (e.symm (Polynomial.C b)) at hab
    obtain ⟨d, hd⟩ : F ∣ e.symm (Polynomial.C a) - e.symm (Polynomial.C b) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hab)
    have hdiv : e F ∣ Polynomial.C (a - b) := by
      refine ⟨e d, ?_⟩
      simpa only [map_sub, AlgEquiv.apply_symm_apply, map_mul] using congrArg e hd
    by_contra hn
    have hne : (Polynomial.C (a - b) : B[X]) ≠ 0 := by
      simpa using (sub_ne_zero.mpr hn : a - b ≠ 0)
    have hle := Polynomial.natDegree_le_of_dvd hdiv hne
    rw [Polynomial.natDegree_C] at hle
    exact (not_lt_of_ge hle) hdeg

  let b := t.comp c
  have hsb (a : B) : s (b a) = j a := DFunLike.congr_fun hst (c a)
  have hinj : Function.Injective s := by
    apply (injective_iff_map_eq_zero s).2
    intro K hK
    by_contra hn
    -- A nonzero relation K would provide an extra independent variable over b(B).
    let E := Polynomial.eval₂AlgHom b K (fun _ => Commute.all _ _)
    have hC (a : B) : E (Polynomial.C a) = b a := by
      simp [E, Polynomial.eval₂AlgHom_apply]
    have hX : E Polynomial.X = K := by simp [E, Polynomial.eval₂AlgHom_apply]
    have red (p : B[X]) : s (E p) = j (p.coeff 0) := calc
      s (E p) = s (E (Polynomial.X * p.divX + Polynomial.C (p.coeff 0))) :=
        congrArg (fun r => s (E r)) (Polynomial.X_mul_divX_add p).symm
      _ = _ := by simp only [map_add, map_mul, hC, hX, hsb, hK, zero_mul, zero_add]
    have hE : Function.Injective E := by
      apply (injective_iff_map_eq_zero E).2
      intro p
      refine Polynomial.recOnHorner (M := fun r => E r = 0 → r = 0) p
        (fun _ => rfl) ?_ ?_
      · intro r a hr ha _ hz
        have h := red (r + Polynomial.C a)
        rw [hz, map_zero] at h
        have h0 : j a = 0 := by simpa [hr] using h.symm
        exact (ha (hj (h0.trans (map_zero j).symm))).elim
      · intro r _ ih hz
        rw [map_mul, hX] at hz
        rw [ih ((mul_eq_zero.mp hz).resolve_right hn), zero_mul]
    let θ : R →ₐ[ℂ] B := E.comp e.toAlgHom
    have hi : Function.Injective θ := hE.comp e.injective
    have dim (n : ℕ) : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) = (n : Cardinal) := by
      simpa only [Cardinal.mk_fin] using
        (IsTranscendenceBasis.mvPolynomial (Fin n) ℂ).cardinalMk_eq_trdeg.symm
    have bound : Algebra.trdeg ℂ R ≤ Algebra.trdeg ℂ B := by
      first
      | exact θ.trdeg_le_of_injective hi
      | exact θ.trdeg_le hi
      | exact Algebra.trdeg_le_of_injective θ hi
      | simpa using θ.lift_trdeg_le_of_injective hi
      | simpa using θ.lift_trdeg_le hi
      | have he : (aeval (fun i : Fin (m + 1) => θ (X i)) : R →ₐ[ℂ] B) = θ := by
          apply MvPolynomial.algHom_ext
          intro i
          exact aeval_X _ _
        have hai : AlgebraicIndependent ℂ (fun i : Fin (m + 1) => θ (X i)) := by
          change Function.Injective (aeval (fun i : Fin (m + 1) => θ (X i)) : R →ₐ[ℂ] B)
          rwa [he]
        have hcard : Cardinal.mk (Fin (m + 1)) ≤ Algebra.trdeg ℂ B := by
          first
          | exact hai.cardinalMk_le_trdeg
          | exact hai.le_trdeg
          | simpa using hai.lift_cardinalMk_le_lift_trdeg
          | exact?
        simpa only [R, dim, Cardinal.mk_fin] using hcard
      | exact?
    change Algebra.trdeg ℂ (MvPolynomial (Fin (m + 1)) ℂ) ≤
      Algebra.trdeg ℂ (MvPolynomial (Fin m) ℂ) at bound
    rw [dim (m + 1), dim m] at bound
    have impossible : m + 1 ≤ m := by exact_mod_cast bound
    omega
  exact ⟨(AlgEquiv.ofBijective s ⟨hinj, hsurj⟩).symm⟩

theorem russell_quotient_of_residue_generators (m : ℕ)
    (F : MvPolynomial (Fin (m + 4)) ℂ)
    (hF : F = X 0 + X 0 ^ 2 * X (0 : Fin (m + 3)).succ +
      X (0 : Fin (m + 2)).succ.succ ^ 2 + X (1 : Fin (m + 2)).succ.succ ^ 3)
    (u : Fin (m + 3) → MvPolynomial (Fin (m + 4)) ℂ)
    (v : Fin (m + 4) → MvPolynomial (Fin (m + 3)) ℂ)
    (hgen : ∀ i, F ∣ X i - aeval u (v i)) :
    QuotientIsPolynomialRing (m + 4) F := by
  refine quotient_of_residue_generators (m := m + 3) F u v ?_ hgen
  let e := finSuccEquiv ℂ (m + 3)
  change 0 < (e F).natDegree
  have hc : (e F).coeff 1 = 1 := by
    simp only [e, hF, map_add, map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
    simp only [← map_pow Polynomial.C]
    simp [Polynomial.coeff_X_pow]
  by_contra hn
  have hz : (e F).coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact one_ne_zero (hc.symm.trans hz)
```
