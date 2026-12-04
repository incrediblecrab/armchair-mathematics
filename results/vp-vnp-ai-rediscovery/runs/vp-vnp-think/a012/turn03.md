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
  · exact Or.inr (Or.inl ⟨φ a, by simp [ha]⟩))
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

#check @IsAlgClosed.lift
#find Algebra.FiniteType _ _ ↔ ∃ (n : ℕ) (π : MvPolynomial (Fin n) _ →ₐ[_] _),
  Function.Surjective π
#find _ → (RingHom.ker _).IsMaximal
#find Nonempty (_ →ₐ[_] _)

set_option maxHeartbeats 2000000 in
private theorem descent_zariski (F L : Type) [Field F] [Field L] [Algebra F L]
    [hft : Algebra.FiniteType F L] : Algebra.IsAlgebraic F L := by
  classical
  obtain ⟨n, π, hπ⟩ : ∃ (n : ℕ) (π : MvPolynomial (Fin n) F →ₐ[F] L),
      Function.Surjective π := by
    first
    | exact Algebra.FiniteType.iff_quotient_mvPolynomial'.mp hft
    | exact Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
    | exact Algebra.FiniteType.iff_quotient_mvPolynomial.mp hft
    | exact?
  let I := RingHom.ker π.toRingHom
  have hmax : I.IsMaximal := by
    dsimp [I]
    first
    | exact RingHom.ker_isMaximal_of_surjective π.toRingHom hπ
    | exact Ideal.isMaximal_ker _ hπ
    | exact Ideal.isMaximal_ker_of_surjective _ hπ
    | exact?
    | change (Ideal.comap π.toRingHom (⊥ : Ideal L)).IsMaximal
      first | exact Ideal.comap_isMaximal_of_surjective _ hπ | exact?
  letI : I.IsMaximal := hmax
  have hI := MvPolynomial.quotient_mk_comp_C_isIntegral_of_isJacobsonRing I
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
  let ψ : (A ⧸ m) →ₐ[F] K := by
    first
    | apply IsAlgClosed.lift <;> first | assumption | infer_instance
    | exact Classical.choice (inferInstance : Nonempty ((A ⧸ m) →ₐ[F] K))
    | apply Classical.choice
      exact?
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
    cases v with
    | inl v => simp [hp]
    | inr i => cases h : e i <;> simp [h, hp]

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
      refine ⟨hv, ?_, descent_computes_map φ hs⟩
      change (MvPolynomial.map φ (g n)).totalDegree ≤ _
      apply le_trans _ hd
      first | exact MvPolynomial.totalDegree_map_le _ _ | exact?
    · change MvPolynomial.map φ (f.poly n) = _
      rw [he n, map_sum]
      exact Finset.sum_congr rfl fun e _ => descent_map_bits φ e (g n)
  refine ⟨vp_subset_vnp E, ?_⟩
  intro hcollapse
  obtain ⟨a, ha⟩ := hcollapse hf'
  obtain ⟨n, hn⟩ := hhard a
  exact hn (computes_over_algClosed_of_computes_over_extension
    (F := F) (E := E) (K := K) (f := f.poly n) (ha n).2.2)
```
