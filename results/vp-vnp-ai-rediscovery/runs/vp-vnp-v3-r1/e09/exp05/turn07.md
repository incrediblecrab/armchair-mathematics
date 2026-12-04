```lean
def probePrimitive (T : Type) : Submonoid (MvPolynomial T ℤ) where
  carrier := {p | ∀ (K : Type) [Field K], MvPolynomial.map (Int.castRingHom K) p ≠ 0}
  one_mem' := by intro K _; simp
  mul_mem' := by
    intro f g hf hg K inst
    rw [map_mul]
    exact mul_ne_zero (hf K) (hg K)

theorem probe_certificate_iff {B A : Type} [CommRing B] [CommRing A]
    (j : B →+* A) (S : Submonoid B) (I : Ideal A) :
    (∃ b ∈ S, j b ∈ I) ↔
      ¬ ∃ (K : Type) (_ : Field K) (φ : A →+* K),
          I ≤ RingHom.ker φ ∧ ∀ b ∈ S, φ (j b) ≠ 0 := by
  classical
  constructor
  · rintro ⟨b, hb, hi⟩ ⟨K, inst, φ, hI, hφ⟩
    exact hφ b hb (hI hi)
  · intro hn
    by_contra h
    let U : Submonoid A := S.map j.toMonoidHom
    have hIU : Disjoint (I : Set A) (U : Set A) := by
      apply Set.disjoint_left.mpr
      intro x hx hU
      obtain ⟨b, hb, rfl⟩ := hU
      exact h ⟨b, hb, hx⟩
    obtain ⟨q, hq, hIq, hqU⟩ := Ideal.exists_le_prime_disjoint I U hIU
    letI : q.IsPrime := hq
    let K := FractionRing (A ⧸ q)
    let ι := algebraMap (A ⧸ q) K
    let φ := ι.comp (Ideal.Quotient.mk q)
    apply hn
    refine ⟨K, inferInstance, φ, ?_, ?_⟩
    · intro x hx
      change ι (Ideal.Quotient.mk q x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIq hx), map_zero]
    · intro b hb he
      have hz : Ideal.Quotient.mk q (j b) = 0 := by
        apply IsFractionRing.injective (A ⧸ q) K
        simpa [φ, ι] using he
      exact Set.disjoint_left.mp hqU (Ideal.Quotient.eq_zero_iff_mem.mp hz)
        (show j b ∈ U from ⟨b, hb, rfl⟩)

noncomputable def probeRootsIdeal (h k : ℕ) :
    Ideal (MvPolynomial (Fin h ⊕ Fin k) ℤ) :=
  Ideal.span (Set.range fun j : Fin k =>
    ∏ i : Fin h, ((X (Sum.inr j) : MvPolynomial (Fin h ⊕ Fin k) ℤ) - X (Sum.inl i)))

theorem probe_roots_threshold (h k : ℕ) :
    (∃ b ∈ probePrimitive (Fin k),
      rename (Sum.inr : Fin k → Fin h ⊕ Fin k) b ∈ probeRootsIdeal h k) ↔ h < k := by
  classical
  constructor
  · rintro ⟨b, hb, hm⟩
    by_contra hn
    have hkh : k ≤ h := Nat.le_of_not_gt hn
    let c : Fin h → MvPolynomial (Fin k) ℤ :=
      fun i => if hi : i.val < k then X ⟨i.val, hi⟩ else 0
    let α : MvPolynomial (Fin h ⊕ Fin k) ℤ →ₐ[ℤ] MvPolynomial (Fin k) ℤ :=
      aeval (Sum.elim c X)
    have hk : probeRootsIdeal h k ≤ RingHom.ker α.toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change α (∏ i : Fin h, (X (Sum.inr j) - X (Sum.inl i))) = 0
      rw [map_prod]
      let i : Fin h := ⟨j.val, lt_of_lt_of_le j.isLt hkh⟩
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [α, c, i, j.isLt]
    have hfix (p : MvPolynomial (Fin k) ℤ) :
        α (rename (Sum.inr : Fin k → Fin h ⊕ Fin k) p) = p := by
      induction p using MvPolynomial.induction_on <;> simp_all [α]
    have hz : α (rename (Sum.inr : Fin k → Fin h ⊕ Fin k) b) = 0 := hk hm
    rw [hfix] at hz
    exact hb ℚ (by rw [hz, map_zero])
  · intro hlt
    let jhom := (rename (R := ℤ) (Sum.inr : Fin k → Fin h ⊕ Fin k)).toRingHom
    apply (probe_certificate_iff jhom (probePrimitive (Fin k)) (probeRootsIdeal h k)).mpr
    rintro ⟨K, inst, φ, hI, hgen⟩
    let c : Fin h → K := fun i => φ (X (Sum.inl i))
    let t : Fin k → K := fun j => φ (X (Sum.inr j))
    have hr (j : Fin k) : ∃ i, t j = c i := by
      have hm : (∏ i : Fin h, ((X (Sum.inr j) : MvPolynomial (Fin h ⊕ Fin k) ℤ) -
          X (Sum.inl i))) ∈ probeRootsIdeal h k :=
        Ideal.subset_span (Set.mem_range_self j)
      have hz : φ (∏ i : Fin h, (X (Sum.inr j) - X (Sum.inl i))) = 0 := hI hm
      simpa [map_prod, Finset.prod_eq_zero_iff, sub_eq_zero, t, c] using hz
    have ht : Function.Injective t := by
      intro i j he
      by_contra hij
      have hp : (X i - X j : MvPolynomial (Fin k) ℤ) ∈ probePrimitive (Fin k) := by
        intro L instL hz
        have hh := congrArg (MvPolynomial.eval (fun a : Fin k => if a = i then (1 : L) else 0)) hz
        simpa [Ne.symm hij] using hh
      apply hgen _ hp
      change φ (rename (Sum.inr : Fin k → Fin h ⊕ Fin k) (X i - X j)) = 0
      simpa only [map_sub, MvPolynomial.rename_X, sub_eq_zero] using he
    choose f hf using hr
    have hf' : Function.Injective f := by
      intro i j he
      exact ht ((hf i).trans ((congrArg c he).trans (hf j).symm))
    exact (Nat.not_le_of_lt hlt) (by simpa using Fintype.card_le_of_injective f hf')

theorem probe_rank_budget {R K T : Type} [CommRing R] [Field K] [Algebra R K]
    [Nontrivial R] [Fintype T] {t : T → K} (ht : AlgebraicIndependent R t)
    (s : Finset K) [Algebra.IsAlgebraic (↥(Algebra.adjoin R (s : Set K))) K] :
    Fintype.card T ≤ s.card := by
  classical
  have hh := ht.cardinalMk_le_trdeg.trans
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk R (s : Set K))
  simpa [Cardinal.mk_fintype] using hh
```
