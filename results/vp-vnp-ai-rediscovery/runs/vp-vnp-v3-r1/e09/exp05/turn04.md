```lean
theorem probe_integer_normalize {T : Type} (p : MvPolynomial T ℤ) (hp : p ≠ 0) :
    ∃ (g : ℤ) (q : MvPolynomial T ℤ), p = C g * q ∧
      ∀ (K : Type) [Field K], MvPolynomial.map (Int.castRingHom K) q ≠ 0 := by
  classical
  let I : Ideal ℤ := Ideal.span (Set.range p.coeff)
  let g := Submodule.IsPrincipal.generator I
  have hc (d : T →₀ ℕ) : ∃ a : ℤ, p.coeff d = a * g :=
    (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp
      (Ideal.subset_span (Set.mem_range_self d))
  choose a ha using hc
  let q : MvPolynomial T ℤ := ∑ d ∈ p.support, monomial d (a d)
  have heq : p = C g * q := by
    calc
      p = ∑ d ∈ p.support, monomial d (p.coeff d) := p.as_sum
      _ = ∑ d ∈ p.support, C g * monomial d (a d) := by
        apply Finset.sum_congr rfl
        intro d _
        ext m
        simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
          mul_ite, mul_zero, ha d, mul_comm g (a d)]
      _ = C g * q := by rw [q, Finset.mul_sum]
  have hg0 : g ≠ 0 := by
    intro hz
    exact hp (by simpa [hz] using heq)
  refine ⟨g, q, heq, ?_⟩
  intro K inst hz
  let J : Ideal ℤ := {
    carrier := {z | ∃ b : ℤ, (b : K) = 0 ∧ z = g * b}
    zero_mem' := ⟨0, by simp, by simp⟩
    add_mem' := by
      rintro x y ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
      exact ⟨b + c, by simp [hb, hc], by ring⟩
    smul_mem' := by
      rintro k x ⟨b, hb, rfl⟩
      exact ⟨k * b, by simp [hb], by change k * (g * b) = g * (k * b); ring⟩ }
  have hij : I ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨d, rfl⟩
    refine ⟨q.coeff d, ?_, ?_⟩
    · simpa [MvPolynomial.coeff_map] using
        congrArg (fun u : MvPolynomial T K => u.coeff d) hz
    · simpa only [MvPolynomial.coeff_C_mul] using
        congrArg (fun u : MvPolynomial T ℤ => u.coeff d) heq
  have hg : g ∈ I :=
    (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mpr ⟨1, (one_smul _ _).symm⟩
  obtain ⟨b, hb, hgb⟩ := hij hg
  have hb1 : b = 1 := mul_left_cancel₀ hg0
    (show g * b = g * 1 by simpa using hgb.symm)
  simp [hb1] at hb

theorem probe_generic_kernel {T K : Type} [Field K] (θ : MvPolynomial T ℤ →+* K)
    (hθ : ∀ q : MvPolynomial T ℤ,
      (∀ (L : Type) [Field L], MvPolynomial.map (Int.castRingHom L) q ≠ 0) → θ q ≠ 0)
    (p : MvPolynomial T ℤ) (hz : θ p = 0) :
    MvPolynomial.map (Int.castRingHom K) p = 0 := by
  by_contra h
  have hp : p ≠ 0 := by rintro rfl; simp at h
  obtain ⟨g, q, he, hq⟩ := probe_integer_normalize p hp
  have hc : θ.comp (C : ℤ →+* MvPolynomial T ℤ) = Int.castRingHom K :=
    Subsingleton.elim _ _
  have hcg : θ (C g) = (g : K) := DFunLike.congr_fun hc g
  rw [he, map_mul, hcg] at hz
  have hg := (mul_eq_zero.mp hz).resolve_right (hθ q hq)
  exact h (by rw [he]; simp [hg])

#check AlgebraicIndependent.of_comp
#check AlgebraicIndependent.restrict
#check AlgebraicIndependent.option_iff
#check AlgebraicIndependent.union
#check IsTranscendenceBasis.sum
#check IsTranscendenceBasis.trans
#check AlgebraicIndependent.comp
#check IntermediateField.algebraicIndependent_iff
#check IsAlgebraic.tower_top
#check Algebra.IsAlgebraic.tower_top
#check Subfield.closure_empty
#check RingHom.rangeRestrict
#check MvPolynomial.map_surjective
```
