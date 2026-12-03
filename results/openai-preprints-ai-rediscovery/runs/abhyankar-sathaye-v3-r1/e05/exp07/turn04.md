```lean
open scoped Polynomial

section OnePlace

variable {k B R K : Type*} [Field k] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R] [Field K] [Algebra k K]

theorem onePlaceLift_bijective
    (b : B →ₐ[k] R) (F : R) (θ : R →ₐ[k] K[X]) (ι : B →ₐ[k] K)
    (hinj : Function.Injective θ) (hi : Function.Injective ι)
    (hX : θ F = Polynomial.X) (hb : ∀ s, θ (b s) = Polynomial.C (ι s))
    (hres : ∀ r : R, ∃ s : B, r - b s ∈ Ideal.span {F}) :
    Function.Bijective (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)) := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  change Function.Bijective E
  have hEC (s : B) : E (Polynomial.C s) = b s := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have hEX : E Polynomial.X = F := by simp [E, Polynomial.eval₂AlgHom_apply]
  have hmap : θ.comp E = Polynomial.mapAlgHom ι := by
    apply Polynomial.algHom_ext'
    · apply DFunLike.ext
      intro s
      change θ (E (Polynomial.C s)) = Polynomial.map ι.toRingHom (Polynomial.C s)
      rw [hEC, hb, Polynomial.map_C]
      rfl
    · change θ (E Polynomial.X) = Polynomial.map ι.toRingHom Polynomial.X
      rw [hEX, hX, Polynomial.map_X]
  have hm (p : B[X]) : θ (E p) = Polynomial.map ι.toRingHom p :=
    DFunLike.congr_fun hmap p
  constructor
  · intro p q hpq
    apply Polynomial.map_injective ι.toRingHom hi
    rw [← hm, ← hm, hpq]
  · have lift : ∀ d : ℕ, ∀ r : R, (θ r).natDegree = d → ∃ p, E p = r := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro r hd
        obtain ⟨s, hs⟩ := hres r
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hs
        by_cases h0 : q = 0
        · rw [h0, mul_zero, sub_eq_zero] at hq
          exact ⟨Polynomial.C s, (hEC s).trans hq.symm⟩
        have hθq : θ q ≠ 0 := fun h => h0 (hinj (h.trans (map_zero θ).symm))
        have heq : θ r - θ (b s) = Polynomial.X * θ q := by
          simpa only [map_sub, map_mul, hX] using congrArg θ hq
        have hbound := Polynomial.natDegree_sub_le (θ r) (θ (b s))
        rw [heq, Polynomial.natDegree_X_mul hθq, hb, Polynomial.natDegree_C,
          Nat.max_zero, hd] at hbound
        obtain ⟨p, hp⟩ := ih _ (by omega : (θ q).natDegree < d) q rfl
        refine ⟨Polynomial.C s + Polynomial.X * p, ?_⟩
        rw [map_add, map_mul, hEC, hEX, hp, ← hq]
        abel
    exact fun r => lift _ r rfl

end OnePlace

theorem isCoordinate_of_onePlaceLift {m : ℕ} (F : MvPolynomial (Fin (m + 1)) ℂ)
    (e : (MvPolynomial (Fin (m + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hsec : ∀ s, e (Ideal.Quotient.mk (Ideal.span {F}) (b s)) = s)
    {K : Type*} [Field K] [Algebra ℂ K]
    (θ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] K[X])
    (ι : MvPolynomial (Fin m) ℂ →ₐ[ℂ] K)
    (hinj : Function.Injective θ) (hi : Function.Injective ι)
    (hX : θ F = Polynomial.X) (hb : ∀ s, θ (b s) = Polynomial.C (ι s)) :
    IsCoordinate (m + 1) F := by
  have hres (r : MvPolynomial (Fin (m + 1)) ℂ) :
      ∃ s, r - b s ∈ Ideal.span {F} := by
    refine ⟨e (Ideal.Quotient.mk (Ideal.span {F}) r), Ideal.Quotient.eq.mp (e.injective ?_)⟩
    exact (hsec _).symm
  let h := onePlaceLift_bijective b F θ ι hinj hi hX hb hres
  refine ⟨(MvPolynomial.finSuccEquiv ℂ m).trans (AlgEquiv.ofBijective _ h), 0, ?_⟩
  rw [AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero, AlgEquiv.ofBijective_apply]
  simp [Polynomial.eval₂AlgHom_apply]

#check Polynomial.natDegree_comp
#check Polynomial.natDegree_mul
#check Polynomial.eq_C_of_natDegree_eq_zero
#check Polynomial.comp_C
#check Polynomial.C_comp
#check Polynomial.X_comp
#check Polynomial.eval₂_eq_eval_map
#check IsFractionRing.div_surjective
```

