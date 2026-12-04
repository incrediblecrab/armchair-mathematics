```lean
set_option maxHeartbeats 2000000 in
theorem computes_descend_of_isAlgClosed
    {K L V : Type} [Field K] [IsAlgClosed K] [CommRing L] [Nontrivial L]
    [Algebra K L] {p : MvPolynomial V K} {s : ℕ}
    (hs : Computes (MvPolynomial.map (algebraMap K L) p) s) :
    Computes p s := by
  classical
  obtain ⟨l, hl, k, hk, hout⟩ := hs
  let c (i : Fin s) : L := constantCoeff (l i.val)
  let A : Subalgebra K L := Algebra.adjoin K (Set.range c)
  have hfg : A.FG := by
    refine ⟨Finset.univ.image c, ?_⟩
    simp [A]
  letI : Algebra.FiniteType K A := (Subalgebra.fg_iff_finiteType A).mp hfg
  have hpoint : Nonempty (A →ₐ[K] K) := by
    obtain ⟨M, hM⟩ : ∃ M : Ideal A, M.IsMaximal := by
      first | exact Ideal.exists_maximal A | exact?
    letI : M.IsMaximal := hM
    letI : Field (A ⧸ M) := Ideal.Quotient.field M
    letI : Algebra.FiniteType K (A ⧸ M) := by
      first
      | infer_instance
      | exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K M)
          Ideal.Quotient.mk_surjective
      | exact Algebra.FiniteType.trans K A (A ⧸ M)
    have hfield : IsField (A ⧸ M) := by
      first | exact Field.toIsField _ | exact?
    letI : Module.Finite K (A ⧸ M) := by
      first
      | infer_instance
      | exact finite_of_finite_type_of_isJacobsonRing K (A ⧸ M)
      | exact finite_of_finite_type_of_isJacobsonRing K (A ⧸ M) hfield
      | apply finite_of_finite_type_of_isJacobsonRing <;>
          first | assumption | infer_instance | exact?
      | apply (RingHom.finite_algebraMap).mp
        apply finite_of_finite_type_of_isJacobsonRing <;>
          first | assumption | infer_instance | simpa | exact?
      | exact?
    let ρ : (A ⧸ M) →ₐ[K] K := by
      first
      | exact IsAlgClosed.lift
      | apply IsAlgClosed.lift <;> infer_instance
      | exact?
    exact ⟨ρ.comp (Ideal.Quotient.mkₐ K M)⟩
  obtain ⟨φ⟩ := hpoint
  let ι : A →+* L := A.val.toRingHom
  let μ : MvPolynomial V A →+* MvPolynomial V L := MvPolynomial.map ι
  have hμ : Function.Injective μ := by
    apply MvPolynomial.map_injective
    exact fun _ _ h => Subtype.ext h
  have leaf (t : ℕ) (ht : t < s) (a : L) (ha : l t = C a) : a ∈ A := by
    have h : c ⟨t, ht⟩ ∈ A :=
      Algebra.subset_adjoin (show c ⟨t, ht⟩ ∈ Set.range c from ⟨_, rfl⟩)
    simpa [c, ha] using h
  have liftGate : ∀ t, t < s → ∃ q : MvPolynomial V A, μ q = l t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      rcases hl t ht with ⟨v, hv⟩ | ⟨a, ha⟩ |
        ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
      · exact ⟨X v, by simp [μ, hv]⟩
      · exact ⟨C (⟨a, leaf t ht a ha⟩ : A), by simp [μ, ι, ha]⟩
      · obtain ⟨u, hu⟩ := ih i hi (hi.trans ht)
        obtain ⟨v, hv⟩ := ih j hj (hj.trans ht)
        exact ⟨u + v, (map_add μ u v).trans (by rw [hu, hv, hadd])⟩
      · obtain ⟨u, hu⟩ := ih i hi (hi.trans ht)
        obtain ⟨v, hv⟩ := ih j hj (hj.trans ht)
        exact ⟨u * v, (map_mul μ u v).trans (by rw [hu, hv, hmul])⟩
  let u (t : ℕ) : MvPolynomial V A :=
    if ht : t < s then (liftGate t ht).choose else 0
  have hu (t : ℕ) (ht : t < s) : μ (u t) = l t := by
    simpa only [u, dif_pos ht] using (liftGate t ht).choose_spec
  let π : MvPolynomial V A →+* MvPolynomial V K := MvPolynomial.map φ.toRingHom
  refine ⟨fun t => π (u t), ?_, k, hk, ?_⟩
  · intro t ht
    rcases hl t ht with ⟨v, hv⟩ | ⟨a, ha⟩ |
      ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
    · have h : u t = X v := hμ (by simpa [μ] using (hu t ht).trans hv)
      exact Or.inl ⟨v, by simp [π, h]⟩
    · let b : A := ⟨a, leaf t ht a ha⟩
      have h : u t = C b := hμ (by simpa [μ, ι, b] using (hu t ht).trans ha)
      exact Or.inr (Or.inl ⟨φ b, by simp [π, h]⟩)
    · have h : u t = u i + u j := hμ (by
        rw [hu t ht, map_add, hu i (hi.trans ht), hu j (hj.trans ht), hadd])
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj,
        (congrArg π h).trans (map_add π _ _)⟩))
    · have h : u t = u i * u j := hμ (by
        rw [hu t ht, map_mul, hu i (hi.trans ht), hu j (hj.trans ht), hmul])
      exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj,
        (congrArg π h).trans (map_mul π _ _)⟩))
  · have hι : ι.comp (algebraMap K A) = algebraMap K L := RingHom.ext fun _ => rfl
    have hp : u k = MvPolynomial.map (algebraMap K A) p := by
      apply hμ
      rw [hu k hk, hout] <;> simp [μ, MvPolynomial.map_map, hι]
    have hφ : φ.toRingHom.comp (algebraMap K A) = RingHom.id K :=
      RingHom.ext fun a => by simpa using φ.commutes a
    have hid (q : MvPolynomial V K) : MvPolynomial.map (RingHom.id K) q = q := by
      induction q using MvPolynomial.induction_on <;> simp_all
    simpa [π, hp, MvPolynomial.map_map, hφ] using hid p
```
