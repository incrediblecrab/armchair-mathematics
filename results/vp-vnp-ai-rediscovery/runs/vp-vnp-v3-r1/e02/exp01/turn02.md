```lean
theorem computes_map_coeff {R S V : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) :
    Computes (map φ p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => map φ (l i), ?_, k, hk, congrArg (map φ) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, h⟩ | ⟨c, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl ⟨v, by simp [h]⟩
  · exact Or.inr (Or.inl ⟨φ c, by simp [h]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [h]⟩))

theorem computes_over_finite_adjoin {k K V : Type} [Field k] [Field K] [Algebra k K]
    (p : MvPolynomial V k) {s : ℕ} (hp : Computes (map (algebraMap k K) p) s) :
    ∃ T : Finset K, Computes (map (algebraMap k (Algebra.adjoin k (T : Set K))) p) s := by
  classical
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  let c : ℕ → K := fun t => constantCoeff (l t)
  let T := (Finset.range s).image c
  let A := Algebra.adjoin k (T : Set K)
  let ι : A →+* K := A.val.toRingHom
  have hc (t : ℕ) (ht : t < s) : c t ∈ A :=
    Algebra.subset_adjoin (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩)
  have hc' (t : ℕ) (ht : t < s) (b : K) (h : l t = C b) : b ∈ A := by
    simpa [c, h] using hc t ht
  have lifts (t : ℕ) : ∃ q : MvPolynomial V A, t < s → map ι q = l t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t < s
      · rcases hl t ht with ⟨v, h⟩ | ⟨b, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
        · exact ⟨X v, fun _ => (map_X ι v).trans h.symm⟩
        · exact ⟨C ⟨b, hc' t ht b h⟩, fun _ => (map_C ι _).trans h.symm⟩
        · obtain ⟨u, hu⟩ := ih i hi
          obtain ⟨v, hv⟩ := ih j hj
          exact ⟨u + v, fun _ => by rw [map_add, hu (hi.trans ht), hv (hj.trans ht), h]⟩
        · obtain ⟨u, hu⟩ := ih i hi
          obtain ⟨v, hv⟩ := ih j hj
          exact ⟨u * v, fun _ => by rw [map_mul, hu (hi.trans ht), hv (hj.trans ht), h]⟩
      · exact ⟨0, fun h => (ht h).elim⟩
  choose q hq using lifts
  have hinj := MvPolynomial.map_injective (σ := V) ι (fun x y h => Subtype.ext h)
  refine ⟨T, q, ?_, o, ho, hinj ?_⟩
  · intro t ht
    rcases hl t ht with ⟨v, h⟩ | ⟨b, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
    · exact Or.inl ⟨v, hinj (by rw [hq t ht, map_X, h])⟩
    · refine Or.inr (Or.inl ⟨⟨b, hc' t ht b h⟩, hinj ?_⟩)
      rw [hq t ht, map_C, h]
      rfl
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, hinj (by
        rw [hq t ht, map_add, hq i (hi.trans ht), hq j (hj.trans ht), h])⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, hinj (by
        rw [hq t ht, map_mul, hq i (hi.trans ht), hq j (hj.trans ht), h])⟩))
  · rw [hq o ho, hout, map_map]
    rfl

theorem finite_adjoin_specializes {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [IsAlgClosed L] (T : Finset K) :
    Nonempty (Algebra.adjoin k (T : Set K) →ₐ[k] L) := by
  classical
  let A := Algebra.adjoin k (T : Set K)
  letI : Algebra.FiniteType k A := A.fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset T)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  letI : M.IsMaximal := hM
  letI : Field (A ⧸ M) := Ideal.Quotient.field M
  let π := Ideal.Quotient.mkₐ k M
  letI : Algebra.FiniteType k (A ⧸ M) :=
    Algebra.FiniteType.of_surjective π Ideal.Quotient.mk_surjective
  letI : Module.Finite k (A ⧸ M) := by exact?
  exact ⟨(IsAlgClosed.lift : (A ⧸ M) →ₐ[k] L).comp π⟩
```
