```lean
open MvPolynomial

-- It suffices that the chart generate the ambient ring after passing to
-- the fraction field of the lifted quotient parameters.
set_option maxHeartbeats 1600000 in
theorem isCoordinate_of_generic_residue_chart {n : ℕ}
    {F : MvPolynomial (Fin (n + 1)) ℂ}
    (e : (MvPolynomial (Fin (n + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ]
      MvPolynomial (Fin n) ℂ)
    (E : Polynomial (MvPolynomial (Fin n) ℂ) →ₐ[ℂ]
      MvPolynomial (Fin (n + 1)) ℂ)
    (hX : E Polynomial.X = F)
    (hC : ∀ b, e (Ideal.Quotient.mk (Ideal.span {F}) (E (Polynomial.C b))) = b)
    (hgeneric : ∀ i : Fin (n + 1), ∃ b : MvPolynomial (Fin n) ℂ, b ≠ 0 ∧
      ∃ p : Polynomial (MvPolynomial (Fin n) ℂ),
        E (Polynomial.C b) * X i = E p) :
    IsCoordinate (n + 1) F := by
  classical
  let A := MvPolynomial (Fin (n + 1)) ℂ
  let B := MvPolynomial (Fin n) ℂ
  let q : A →ₐ[ℂ] (A ⧸ Ideal.span {F}) := Ideal.Quotient.mkₐ ℂ _
  let π : A →ₐ[ℂ] B := e.toAlgHom.comp q
  have hπC (b : B) : π (E (Polynomial.C b)) = b := hC b
  have hker (a : A) : π a = 0 ↔ F ∣ a := by
    constructor
    · intro h
      have hq : q a = 0 := e.injective (h.trans (map_zero e).symm)
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    · intro h
      have hq : q a = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
      change e (q a) = 0
      rw [hq, map_zero]
  have hπF : π F = 0 := (hker F).mpr (dvd_refl _)
  have hF : F ≠ 0 := by
    have hp := _root_.Problem.Problem.quotientPolynomial_totalDegree_pos
      (n := n + 1) (by omega) (F := F) ⟨e⟩
    intro h
    simp [h] at hp
  have hbne (b : B) (hb : b ≠ 0) : E (Polynomial.C b) ≠ 0 := by
    intro h
    have he := hπC b
    rw [h, map_zero] at he
    exact hb he.symm

  have horner (S : Polynomial B → Prop) (hz : S 0)
      (hs : ∀ (c : B) (p : Polynomial B), S p → S (Polynomial.C c + Polynomial.X * p))
      (p : Polynomial B) : S p := by
    suffices aux : ∀ k : ℕ, ∀ v : Polynomial B, v.natDegree = k → S v from
      aux _ p rfl
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hk
      have hdvd : Polynomial.X ∣ v - Polynomial.C (v.coeff 0) := by
        first
        | exact Polynomial.X_dvd_iff.mpr (by simp)
        | exact Polynomial.X_dvd_iff_coeff_zero.mpr (by simp)
        | refine ⟨v.divX, ?_⟩
          apply sub_eq_iff_eq_add.mpr
          simpa [mul_comm, add_comm] using (Polynomial.divX_mul_X_add v).symm
      obtain ⟨w, hw⟩ := hdvd
      have he : v = Polynomial.C (v.coeff 0) + Polynomial.X * w := by
        linear_combination hw
      rw [he]
      apply hs
      by_cases hw0 : w = 0
      · simpa only [hw0] using hz
      · have hd := Polynomial.natDegree_sub_le v (Polynomial.C (v.coeff 0))
        have hm : (Polynomial.X * w).natDegree = 1 + w.natDegree := by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hw0, Polynomial.natDegree_X]
        rw [hw, hm] at hd
        simp only [Polynomial.natDegree_C, Nat.max_zero] at hd
        exact ih _ (by omega) w rfl

  have htriv (p : Polynomial B) : E p = 0 → p = 0 := by
    refine horner (fun v => E v = 0 → v = 0) ?_ ?_ p
    · intro _
      rfl
    · intro c v ih h
      rw [map_add, map_mul, hX] at h
      have hc : c = 0 := by
        simpa only [map_add, map_mul, hπC, hπF, zero_mul, add_zero, map_zero]
          using congrArg π h
      subst c
      simp only [map_zero, zero_add] at h
      have hv := ih ((mul_eq_zero.mp h).resolve_left hF)
      rw [hv, map_zero, mul_zero, zero_add]
  have hinj : Function.Injective E := by
    intro u v huv
    exact sub_eq_zero.mp (htriv (u - v) (by rw [map_sub, huv, sub_self]))

  -- Strip the constant coefficient. The same denominator clears the
  -- quotient by F, but its numerator has lost one power of X.
  have saturated (p : Polynomial B) : ∀ (b : B) (a : A), b ≠ 0 →
      E (Polynomial.C b) * a = E p → ∃ v : Polynomial B, E v = a := by
    refine horner (fun p => ∀ (b : B) (a : A), b ≠ 0 →
      E (Polynomial.C b) * a = E p → ∃ v : Polynomial B, E v = a) ?_ ?_ p
    · intro b a hb h
      rw [map_zero] at h
      have ha := (mul_eq_zero.mp h).resolve_left (hbne b hb)
      exact ⟨0, (map_zero E).trans ha.symm⟩
    · intro c v ih b a hb h
      rw [map_add, map_mul, hX] at h
      have hc : b * π a = c := by
        simpa only [map_add, map_mul, hπC, hπF, zero_mul, add_zero] using congrArg π h
      have hdiv : F ∣ a - E (Polynomial.C (π a)) :=
        (hker _).mp (by rw [map_sub, hπC, sub_self])
      obtain ⟨z, hz⟩ := hdiv
      have hconst : E (Polynomial.C c) =
          E (Polynomial.C b) * E (Polynomial.C (π a)) := by
        rw [← hc, map_mul, map_mul]
      rw [hconst] at h
      have hzv : E (Polynomial.C b) * z = E v := by
        apply mul_left_cancel₀ hF
        linear_combination h - E (Polynomial.C b) * hz
      obtain ⟨w, hw⟩ := ih b z hb hzv
      refine ⟨Polynomial.C (π a) + Polynomial.X * w, ?_⟩
      rw [map_add, map_mul, hX, hw]
      linear_combination -hz

  have hsurj : Function.Surjective E := by
    intro a
    induction a using MvPolynomial.induction_on
    next c =>
      exact ⟨algebraMap ℂ (Polynomial B) c, E.commutes c⟩
    next u v hu hv =>
      obtain ⟨p, hp⟩ := hu
      obtain ⟨w, hw⟩ := hv
      exact ⟨p + w, by rw [map_add, hp, hw]⟩
    next u i hu =>
      obtain ⟨b, hb, v, hv⟩ := hgeneric i
      obtain ⟨w, hw⟩ := saturated v b (X i) hb hv
      obtain ⟨p, hp⟩ := hu
      exact ⟨p * w, by rw [map_mul, hp, hw]⟩
  refine ⟨(MvPolynomial.finSuccEquiv ℂ n).trans (AlgEquiv.ofBijective E ⟨hinj, hsurj⟩),
    0, ?_⟩
  change E (MvPolynomial.finSuccEquiv ℂ n (X (0 : Fin (n + 1)))) = F
  first
  | rw [MvPolynomial.finSuccEquiv_X_zero, hX]
  | simpa using hX
```
