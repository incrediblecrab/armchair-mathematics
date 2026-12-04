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
    simpa only [c, dite_eq_left ha] using ha.choose_spec.symm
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
    simpa only [L, dite_eq_left hi] using (hr i hi).choose_spec
  have hφ : Function.Injective (MvPolynomial.map (σ := V) φ) := by
    apply MvPolynomial.map_injective
    exact fun _ _ hab => Subtype.ext hab
  have hbase (p : MvPolynomial V F) :
      MvPolynomial.map φ (MvPolynomial.map (algebraMap F A) p) =
        MvPolynomial.map (algebraMap F E) p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.map_C]; rfl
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

private theorem descent_zariski (F L : Type) [Field F] [Field L] [Algebra F L]
    [hft : Algebra.FiniteType F L] : Algebra.IsAlgebraic F L := by
  classical
  obtain ⟨n, π, hπ⟩ : ∃ (n : ℕ) (π : MvPolynomial (Fin n) F →ₐ[F] L),
      Function.Surjective π := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  let I := RingHom.ker π.toRingHom
  letI : I.IsMaximal := RingHom.ker_isMaximal_of_surjective π.toRingHom hπ
  have hI := MvPolynomial.quotient_mk_comp_C_isIntegral_of_isJacobsonRing I
  let ψ : (MvPolynomial (Fin n) F ⧸ I) →ₐ[F] L :=
    Ideal.Quotient.liftₐ I π (fun _ hp => hp)
  constructor
  intro x
  obtain ⟨p, rfl⟩ := hπ x
  have hh : IsIntegral F (Ideal.Quotient.mk I p) := hI _
  exact (hh.map ψ).isAlgebraic

private theorem descent_embedding (F L K : Type) [Field F] [Field L] [Field K]
    [Algebra F L] [Algebra F K] [Algebra.IsAlgebraic F L] [IsAlgClosed K] :
    Nonempty (L →ₐ[F] K) := by
  classical
  first
  | exact ⟨IsAlgClosed.lift (M := K) (R := F) (S := L)⟩
  | apply IntermediateField.nonempty_algHom_of_splits
    intro x
    constructor
    · have hx : IsAlgebraic F x := by
        first | exact Algebra.IsAlgebraic.isAlgebraic x | exact?
      first | exact hx.isIntegral | exact Algebra.IsIntegral.isIntegral x | exact?
    · first | exact IsAlgClosed.splits _ | exact?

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
  obtain ⟨ψ⟩ := descent_embedding F (A ⧸ m) K
  let ρ := ψ.comp (Ideal.Quotient.mkₐ F m)
  have hback (p : MvPolynomial V F) :
      MvPolynomial.map ρ.toRingHom (MvPolynomial.map (algebraMap F A) p) =
        MvPolynomial.map (algebraMap F K) p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.map_C]
      exact congrArg (C : K → MvPolynomial V K) (ρ.commutes a)
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p v hp => simp only [map_mul, MvPolynomial.map_X, hp]
  simpa only [hback] using descent_computes_map ρ.toRingHom ht

private theorem descent_map_bits {F E V : Type} [Field F] [Field E] (φ : F →+* E)
    {r : ℕ} (e : Fin r → Bool) (p : MvPolynomial (V ⊕ Fin r) F) :
    MvPolynomial.map φ
        (aeval (Sum.elim (X : V → MvPolynomial V F) (fun i => if e i then 1 else 0)) p) =
      aeval (Sum.elim (X : V → MvPolynomial V E) (fun i => if e i then 1 else 0))
        (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul]
    refine congrArg₂ (fun a b : MvPolynomial V E => a * b) hp ?_
    cases v with
    | inl v => simp
    | inr i => cases h : e i <;> simp [h]

private theorem descent_degree_map_le {F E V : Type} [Field F] [Field E]
    (φ : F →+* E) (p : MvPolynomial V F) :
    (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  classical
  first
  | exact MvPolynomial.totalDegree_map_le φ p
  | exact MvPolynomial.totalDegree_map_le p φ
  | exact MvPolynomial.totalDegree_map φ p
  | exact MvPolynomial.totalDegree_map p φ
  | have hs : (MvPolynomial.map φ p).support ⊆ p.support := by
      first
      | exact MvPolynomial.support_map_subset φ p
      | exact MvPolynomial.support_map_subset p φ
      | apply MvPolynomial.support_map_subset
      | intro d hd
        by_contra hn
        have hz : p.coeff d = 0 := by
          by_contra hz
          apply hn
          first
          | exact MvPolynomial.mem_support_iff.mpr hz
          | exact Finsupp.mem_support_iff.mpr hz
          | simpa using hz
        have hm : (MvPolynomial.map φ p).coeff d ≠ 0 := by
          first
          | exact MvPolynomial.mem_support_iff.mp hd
          | exact Finsupp.mem_support_iff.mp hd
          | simpa using hd
        apply hm
        first | simpa [hz] | simpa only [MvPolynomial.coeff_map, hz, map_zero]
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro d hd
    exact Finset.le_sup (hs hd)

theorem strict_over_extension_of_hard_over_algClosed
    {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    [IsAlgClosed K] (f : Family F) (hf : f ∈ VNP F)
    (hhard : ∀ a : ℕ, ∃ n, ¬ Computes
      (MvPolynomial.map (algebraMap F K) (f.poly n)) (n ^ a + a)) :
    VP E ⊂ VNP E := by
  classical
  let φ := algebraMap F E
  let f' : Family E := { vars := f.vars, poly := fun n => MvPolynomial.map φ (f.poly n) }
  have hf' : f' ∈ VNP E := by
    obtain ⟨r, g, ⟨a, ha⟩, he⟩ := hf
    refine ⟨r, fun n => MvPolynomial.map φ (g n), ⟨a, fun n => ?_⟩, fun n => ?_⟩
    · obtain ⟨hv, hd, hs⟩ := ha n
      exact ⟨hv, (descent_degree_map_le φ (g n)).trans hd, descent_computes_map φ hs⟩
    · change MvPolynomial.map φ (f.poly n) = _
      rw [he n, map_sum]
      exact Finset.sum_congr rfl fun e _ => descent_map_bits φ e (g n)
  refine ⟨vp_subset_vnp E, ?_⟩
  intro hcollapse
  obtain ⟨a, ha⟩ := hcollapse hf'
  obtain ⟨n, hn⟩ := hhard a
  exact hn (computes_over_algClosed_of_computes_over_extension
    (F := F) (E := E) (K := K) (f := f.poly n) (ha n).2.2)

def HasHardClosureFamily (F : Type) [Field F] : Prop :=
  ∃ f : Family F, f ∈ VNP F ∧ ∀ a : ℕ, ∃ n, ¬ Computes
    (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (f.poly n)) (n ^ a + a)

private theorem descent_strict_of_hard (F E : Type) [Field F] [Field E] [Algebra F E]
    (h : HasHardClosureFamily F) : VP E ⊂ VNP E := by
  obtain ⟨f, hf, hh⟩ := h
  exact strict_over_extension_of_hard_over_algClosed (E := E) (K := AlgebraicClosure F) f hf hh

theorem P_of_hard_prime_fields (hQ : HasHardClosureFamily ℚ)
    (hp : ∀ (p : ℕ) [Fact p.Prime], HasHardClosureFamily (ZMod p)) : P := by
  intro E instE
  obtain ⟨p, hc⟩ : ∃ p : ℕ, CharP E p := ⟨ringChar E, inferInstance⟩
  letI : CharP E p := hc
  have hcases : p.Prime ∨ p = 0 := by
    first | exact CharP.char_is_prime_or_zero E p | exact?
  rcases hcases with hprime | rfl
  · letI : Fact p.Prime := ⟨hprime⟩
    letI : Algebra (ZMod p) E := by
      first
      | infer_instance
      | exact (ZMod.castHom (dvd_refl p) E).toAlgebra
      | exact ZMod.algebra _ _
    exact descent_strict_of_hard (ZMod p) E (hp p)
  · letI : CharZero E := by
      first | infer_instance | exact CharP.charP_to_charZero E | exact?
    exact descent_strict_of_hard ℚ E hQ
```
