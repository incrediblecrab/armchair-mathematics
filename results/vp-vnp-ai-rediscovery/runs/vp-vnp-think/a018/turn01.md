```lean
set_option maxHeartbeats 1600000 in
theorem computes_map_iff_of_isAlgClosed {K L V : Type}
    [Field K] [Field L] [Algebra K L] [IsAlgClosed K]
    (p : MvPolynomial V K) (s : ℕ) :
    Computes (MvPolynomial.map (algebraMap K L) p) s ↔ Computes p s := by
  classical
  have mapRun {R S : Type} [CommSemiring R] [CommSemiring S]
      (φ : R →+* S) {q : MvPolynomial V R} {b : ℕ} (hq : Computes q b) :
      Computes (MvPolynomial.map φ q) b := by
    obtain ⟨l, hl, o, ho, he⟩ := hq
    refine ⟨fun t => MvPolynomial.map φ (l t), ?_, o, ho,
      congrArg (MvPolynomial.map φ) he⟩
    intro t ht
    rcases hl t ht with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
    · exact Or.inl ⟨v, by simp [hv]⟩
    · exact Or.inr (Or.inl ⟨φ a, by simp [ha]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [h]⟩))
  refine ⟨?_, fun h => mapRun _ h⟩
  rintro ⟨l, hl, o, ho, he⟩
  let c (i : Fin s) : L :=
    if h : ∃ a : L, l i.val = C a then h.choose else 0
  have hc (i : Fin s) (h : ∃ a : L, l i.val = C a) : l i.val = C (c i) := by
    simpa only [c, dif_pos h] using h.choose_spec
  let A : Subalgebra K L := Algebra.adjoin K (Set.range c)
  let u (i : Fin s) : A := ⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let ρ : A →+* L := A.val.toRingHom
  let ι : MvPolynomial V A →+* MvPolynomial V L := MvPolynomial.map ρ
  have hρ : Function.Injective ρ := fun _ _ h => Subtype.ext h
  have hinj : Function.Injective ι := by
    first
    | exact MvPolynomial.map_injective ρ hρ
    | exact MvPolynomial.map_injective hρ
  have pre (t : ℕ) : t < s → ∃ z : MvPolynomial V A, ι z = l t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      rcases hl t ht with ⟨v, hv⟩ | hconst | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · exact ⟨X v, by simpa [ι] using hv.symm⟩
      · exact ⟨C (u ⟨t, ht⟩), by
          simpa only [ι, MvPolynomial.map_C] using (hc ⟨t, ht⟩ hconst).symm⟩
      · obtain ⟨x, hx⟩ := ih i hi (hi.trans ht)
        obtain ⟨y, hy⟩ := ih j hj (hj.trans ht)
        exact ⟨x + y, by rw [map_add, hx, hy, h]⟩
      · obtain ⟨x, hx⟩ := ih i hi (hi.trans ht)
        obtain ⟨y, hy⟩ := ih j hj (hj.trans ht)
        exact ⟨x * y, by rw [map_mul, hx, hy, h]⟩
  let z (t : ℕ) : MvPolynomial V A :=
    if ht : t < s then (pre t ht).choose else 0
  have hz (t : ℕ) (ht : t < s) : ι (z t) = l t := by
    simpa only [z, dif_pos ht] using (pre t ht).choose_spec
  have hA : Computes (MvPolynomial.map (algebraMap K A) p) s := by
    refine ⟨z, ?_, o, ho, ?_⟩
    · intro t ht
      rcases hl t ht with ⟨v, hv⟩ | hconst | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · refine Or.inl ⟨v, hinj ?_⟩
        rw [hz t ht]
        simpa [ι] using hv
      · refine Or.inr (Or.inl ⟨u ⟨t, ht⟩, hinj ?_⟩)
        rw [hz t ht]
        simpa only [ι, MvPolynomial.map_C] using hc ⟨t, ht⟩ hconst
      · refine Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, hinj ?_⟩))
        simpa only [map_add, hz t ht, hz i (hi.trans ht), hz j (hj.trans ht)] using h
      · refine Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, hinj ?_⟩))
        simpa only [map_mul, hz t ht, hz i (hi.trans ht), hz j (hj.trans ht)] using h
    · apply hinj
      rw [hz o ho, he]
      change MvPolynomial.map (algebraMap K L) p =
        MvPolynomial.map ρ (MvPolynomial.map (algebraMap K A) p)
      rw [MvPolynomial.map_map] <;> rfl
  -- Specialize the finitely many gate constants together, so all gate identities survive.
  have hfg : A.FG := by
    refine ⟨Finset.univ.image c, ?_⟩
    simp [A]
  letI : Algebra.FiniteType K A := by
    first
    | exact hfg.finiteType
    | exact Subalgebra.fg_iff_finiteType.mp hfg
    | exact (Subalgebra.fg_iff_finiteType A).mp hfg
    | dsimp only [A]; infer_instance
    | exact?
  obtain ⟨m, hm⟩ : ∃ m : Ideal A, m.IsMaximal := by
    first | exact Ideal.exists_maximal A | exact Ideal.exists_maximal | exact?
  letI : m.IsMaximal := hm
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  letI : Algebra.FiniteType K (A ⧸ m) := by
    first
    | infer_instance
    | exact Algebra.FiniteType.trans K A (A ⧸ m)
    | exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m)
        Ideal.Quotient.mk_surjective
  letI : Algebra.IsAlgebraic K (A ⧸ m) := by
    first
    | infer_instance
    | haveI : Module.Finite K (A ⧸ m) := by
        first
        | infer_instance
        | exact finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
        | exact?
      infer_instance
    | haveI : Algebra.IsIntegral K (A ⧸ m) := by exact?
      infer_instance
    | exact?
  let j : (A ⧸ m) →ₐ[K] K := by
    first | exact IsAlgClosed.lift | exact IsAlgClosed.lift K (A ⧸ m) K | exact?
  let ψ : A →ₐ[K] K := j.comp (Ideal.Quotient.mkₐ K m)
  have hre : ψ.toRingHom.comp (algebraMap K A) = RingHom.id K := by
    ext x
    exact ψ.commutes x
  have hout := mapRun ψ.toRingHom hA
  rw [MvPolynomial.map_map, hre] at hout
  simpa using hout
```
