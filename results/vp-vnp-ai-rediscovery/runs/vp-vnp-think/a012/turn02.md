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
    | ind i ih =>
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

#find RingHom.FiniteType _ → RingHom.IsIntegral _
#find _ → ((Ideal.Quotient.mk _).comp _).IsIntegral
#find _ → Algebra.IsIntegral _ (_ ⧸ _)

set_option maxHeartbeats 3000000 in
private theorem descent_zariski (F L : Type) [Field F] [Field L] [Algebra F L]
    [hft : Algebra.FiniteType F L] : Algebra.IsAlgebraic F L := by
  classical
  have hfield : IsField L := Field.toIsField _
  have hbasefield : IsField F := Field.toIsField _
  have hfg : (⊤ : Subalgebra F L).FG := hft.out
  try
    have hft' : (algebraMap F L).FiniteType := by
      first
      | exact RingHom.finiteType_algebraMap.mpr hft
      | exact hft
      | exact?
  first
  | infer_instance
  | exact?
  | have h : (algebraMap F L).IsIntegral := by
      first | exact? | apply? <;> first | assumption | infer_instance | exact?
    exact ⟨fun x => (show IsIntegral F x from h x).isAlgebraic⟩
  | have h : (algebraMap F L).Finite := by
      first | exact? | apply? <;> first | assumption | infer_instance | exact?
    have h' := h.isIntegral
    exact ⟨fun x => (show IsIntegral F x from h' x).isAlgebraic⟩
  | haveI : Module.Finite F L := by
      first | exact? | apply? <;> first | assumption | infer_instance | exact?
    infer_instance
  | have h : Algebra.IsIntegral F L := by
      first | exact? | apply? <;> first | assumption | infer_instance | exact?
    exact ⟨fun x => (h.isIntegral x).isAlgebraic⟩
  | obtain ⟨n, π, hπ⟩ : ∃ (n : ℕ) (π : MvPolynomial (Fin n) F →ₐ[F] L),
          Function.Surjective π := by
      first
      | exact Algebra.FiniteType.iff_quotient_mvPolynomial'.mp hft
      | exact Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
      | exact Algebra.FiniteType.iff_quotient_mvPolynomial.mp hft
      | exact?
    let I := RingHom.ker π.toRingHom
    have hmax : I.IsMaximal := by
      dsimp [I]
      first | exact RingHom.ker_isMaximal_of_surjective π.toRingHom hπ | exact?
    letI : I.IsMaximal := hmax
    have hI : ((Ideal.Quotient.mk I).comp (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)).IsIntegral := by
      first | exact? | apply? <;> first | assumption | infer_instance | exact?
    let ψ : (MvPolynomial (Fin n) F ⧸ I) →ₐ[F] L :=
      Ideal.Quotient.liftₐ I π (fun _ hp => hp)
    constructor
    intro x
    obtain ⟨p, rfl⟩ := hπ x
    have hh : IsIntegral F (Ideal.Quotient.mk I p) := hI _
    exact (hh.map ψ).isAlgebraic

set_option maxHeartbeats 2000000 in
theorem computes_over_algClosed_of_computes_over_extension
    {F E K V : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    [IsAlgClosed K] {f : MvPolynomial V F} {s : ℕ}
    (h : Computes (MvPolynomial.map (algebraMap F E) f) s) :
    Computes (MvPolynomial.map (algebraMap F K) f) s := by
  classical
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
  letI : Algebra.IsAlgebraic F (A ⧸ m) := descent_zariski F (A ⧸ m)
  let ψ : (A ⧸ m) →ₐ[F] K := by first | exact IsAlgClosed.lift | exact?
  let ρ := ψ.comp (Ideal.Quotient.mkₐ F m)
  have hback (p : MvPolynomial V F) :
      MvPolynomial.map ρ.toRingHom (MvPolynomial.map (algebraMap F A) p) =
        MvPolynomial.map (algebraMap F K) p := by
    induction p using MvPolynomial.induction_on with
    | C a => exact congrArg (C : K → MvPolynomial V K) (ρ.commutes a)
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v hp => simp only [map_mul, MvPolynomial.map_X, hp]
  simpa only [hback] using descent_computes_map ρ.toRingHom ht
```
