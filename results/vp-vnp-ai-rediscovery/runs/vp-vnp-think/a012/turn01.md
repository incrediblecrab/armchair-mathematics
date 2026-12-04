```lean
private theorem descent_computes_map {R S V : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {p : MvPolynomial V R} {s : ℕ} (h : Computes p s) :
    Computes (MvPolynomial.map φ p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  refine ⟨fun i => MvPolynomial.map φ (l i), ?_, k, hk,
    congrArg (MvPolynomial.map φ) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
  · exact Or.inl ⟨v, by simp [hv]⟩
  · exact Or.inr (Or.inl ⟨φ a, by simp [ha]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hm]⟩))

private theorem descent_finite_model {F E V : Type} [Field F] [Field E] [Algebra F E]
    {f : MvPolynomial V F} {s : ℕ} (h : Computes (MvPolynomial.map (algebraMap F E) f) s) :
    ∃ t : Finset E,
      Computes (MvPolynomial.map (algebraMap F (Algebra.adjoin F (↑t : Set E))) f) s := by
  classical
  obtain ⟨l, hl, k, hk, hout⟩ := h
  let c (i : ℕ) : E := if h : ∃ a : E, l i = C a then h.choose else 0
  let t := (Finset.range s).image c
  let A := Algebra.adjoin F (↑t : Set E)
  let φ : A →+* E := A.val.toRingHom
  have hc (i : ℕ) (hi : i < s) (ha : ∃ a : E, l i = C a) :
      ∃ b : A, MvPolynomial.map φ (C b : MvPolynomial V A) = l i := by
    have hm : c i ∈ A := by
      apply Algebra.subset_adjoin
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    refine ⟨⟨c i, hm⟩, ?_⟩
    rw [MvPolynomial.map_C]
    change C (c i) = l i
    simpa only [c, dif_pos ha] using ha.choose_spec.symm
  have hr (i : ℕ) : i < s → ∃ q : MvPolynomial V A, MvPolynomial.map φ q = l i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rcases hl i hi with ⟨v, hv⟩ | ha | ⟨u, hu, v, hv, hadd⟩ | ⟨u, hu, v, hv, hmul⟩
      · exact ⟨X v, by simpa only [MvPolynomial.map_X] using hv.symm⟩
      · obtain ⟨b, hb⟩ := hc i hi ha
        exact ⟨C b, hb⟩
      · obtain ⟨p, hp⟩ := ih u hu (hu.trans hi)
        obtain ⟨q, hq⟩ := ih v hv (hv.trans hi)
        exact ⟨p + q, by rw [map_add, hp, hq, hadd]⟩
      · obtain ⟨p, hp⟩ := ih u hu (hu.trans hi)
        obtain ⟨q, hq⟩ := ih v hv (hv.trans hi)
        exact ⟨p * q, by rw [map_mul, hp, hq, hmul]⟩
  let L (i : ℕ) : MvPolynomial V A := if hi : i < s then (hr i hi).choose else 0
  have hL (i : ℕ) (hi : i < s) : MvPolynomial.map φ (L i) = l i := by
    simpa only [L, dif_pos hi] using (hr i hi).choose_spec
  have hφ : Function.Injective (MvPolynomial.map (σ := V) φ) := by
    apply MvPolynomial.map_injective
    exact fun _ _ hab => Subtype.ext hab
  have hbase (p : MvPolynomial V F) :
      MvPolynomial.map φ (MvPolynomial.map (algebraMap F A) p) =
        MvPolynomial.map (algebraMap F E) p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.map_C] <;> rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v hp => simp only [map_mul, MvPolynomial.map_X, hp]
  refine ⟨t, L, ?_, k, hk, hφ ((hL k hk).trans (hout.trans (hbase f).symm))⟩
  intro i hi
  rcases hl i hi with ⟨v, hv⟩ | ha | ⟨u, hu, v, hv, hadd⟩ | ⟨u, hu, v, hv, hmul⟩
  · exact Or.inl ⟨v, hφ (by simpa only [hL i hi, MvPolynomial.map_X] using hv)⟩
  · obtain ⟨b, hb⟩ := hc i hi ha
    exact Or.inr (Or.inl ⟨b, hφ ((hL i hi).trans hb.symm)⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨u, hu, v, hv, hφ ?_⟩))
    simpa only [map_add, hL i hi, hL u (hu.trans hi), hL v (hv.trans hi)] using hadd
  · refine Or.inr (Or.inr (Or.inr ⟨u, hu, v, hv, hφ ?_⟩))
    simpa only [map_mul, hL i hi, hL u (hu.trans hi), hL v (hv.trans hi)] using hmul

set_option maxHeartbeats 2000000 in
theorem computes_map_iff_of_isAlgClosed {F E V : Type} [Field F] [Field E] [Algebra F E]
    [IsAlgClosed F] (f : MvPolynomial V F) (s : ℕ) :
    Computes (MvPolynomial.map (algebraMap F E) f) s ↔ Computes f s := by
  classical
  refine ⟨?_, descent_computes_map (algebraMap F E)⟩
  intro h
  obtain ⟨t, ht⟩ := descent_finite_model h
  let A := Algebra.adjoin F (↑t : Set E)
  change Computes (MvPolynomial.map (algebraMap F A) f) s at ht
  letI : Algebra.FiniteType F A := by
    have hfg : (Algebra.adjoin F (↑t : Set E)).FG := ⟨t, rfl⟩
    first
    | infer_instance
    | exact hfg.finiteType
    | exact (Subalgebra.fg_iff_finiteType _).mp hfg
    | exact Subalgebra.fg_iff_finiteType.mp hfg
    | exact?
  obtain ⟨m, hm⟩ : ∃ m : Ideal A, m.IsMaximal := Ideal.exists_maximal A
  letI : m.IsMaximal := hm
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  letI : Algebra.FiniteType F (A ⧸ m) := by
    first
    | infer_instance
    | apply Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F m)
      exact Ideal.Quotient.mk_surjective
  letI : Algebra.IsAlgebraic F (A ⧸ m) := by
    have hfield : IsField (A ⧸ m) := Field.toIsField _
    first
    | infer_instance
    | haveI : Module.Finite F (A ⧸ m) := by first | infer_instance | exact?
      infer_instance
    | haveI : Algebra.IsIntegral F (A ⧸ m) := by first | infer_instance | exact?
      infer_instance
    | exact?
  let ψ : (A ⧸ m) →ₐ[F] F := by
    first | apply IsAlgClosed.lift <;> assumption | exact?
  let ρ : A →ₐ[F] F := ψ.comp (Ideal.Quotient.mkₐ F m)
  have hback (p : MvPolynomial V F) :
      MvPolynomial.map ρ.toRingHom (MvPolynomial.map (algebraMap F A) p) = p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      simpa only [MvPolynomial.map_C] using
        congrArg (C : F → MvPolynomial V F) (ρ.commutes a)
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v hp => simp only [map_mul, MvPolynomial.map_X, hp]
  simpa only [hback] using descent_computes_map ρ.toRingHom ht
```
