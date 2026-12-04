```lean
theorem patch_charZero_denominator {R : Type} [CommRing R] (I : Ideal R) :
    (¬ ∃ (K : Type) (_ : Field K) (_ : CharZero K) (φ : R →+* K),
      I ≤ RingHom.ker φ) ↔ ∃ n : ℕ, n ≠ 0 ∧ (n : R) ∈ I := by
  classical
  constructor
  · intro h
    by_contra hn
    let S : Submonoid R :=
      { carrier := {x | ∃ n : ℕ, n ≠ 0 ∧ (n : R) = x}
        one_mem' := ⟨1, by decide, Nat.cast_one⟩
        mul_mem' := by
          rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a * b, Nat.mul_ne_zero ha hb, Nat.cast_mul _ _⟩ }
    have hd : Disjoint (I : Set R) (S : Set R) := by
      apply Set.disjoint_left.mpr
      rintro x hx ⟨n, hn', rfl⟩
      exact hn ⟨n, hn', hx⟩
    obtain ⟨Q, hQ, hIQ, hQS⟩ := Ideal.exists_le_prime_disjoint I S hd
    letI : Q.IsPrime := hQ
    let K := FractionRing (R ⧸ Q)
    let φ : R →+* K := (algebraMap (R ⧸ Q) K).comp (Ideal.Quotient.mk Q)
    letI : CharZero K := charZero_of_inj_zero (by
      intro n he
      by_contra hn'
      have hq : Ideal.Quotient.mk Q (n : R) = 0 := by
        apply IsFractionRing.injective (R ⧸ Q) K
        simpa only [map_natCast, map_zero] using he
      exact Set.disjoint_left.mp hQS ((Ideal.Quotient.eq_zero_iff_mem (I := Q)).mp hq)
        (show (n : R) ∈ S from ⟨n, hn', rfl⟩))
    apply h
    refine ⟨K, inferInstance, inferInstance, φ, ?_⟩
    intro x hx
    change algebraMap (R ⧸ Q) K (Ideal.Quotient.mk Q x) = 0
    rw [(Ideal.Quotient.eq_zero_iff_mem (I := Q)).mpr (hIQ hx), map_zero]
  · rintro ⟨n, hn, hI⟩ ⟨K, inst, h0, φ, hφ⟩
    letI : Field K := inst
    letI : CharZero K := h0
    have he : φ (n : R) = 0 := hφ hI
    exact hn (by simpa using he)

theorem patch_one_iff_no_field {R : Type} [CommRing R] (I : Ideal R) :
    (1 : R) ∈ I ↔ ¬ ∃ (K : Type) (_ : Field K) (φ : R →+* K),
      I ≤ RingHom.ker φ := by
  constructor
  · rintro hi ⟨K, inst, φ, hφ⟩
    letI : Field K := inst
    have he : φ 1 = 0 := hφ hi
    simpa using he
  · intro h
    by_contra hi
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I
      (fun he => hi ((Ideal.eq_top_iff_one I).mp he))
    letI : M.IsMaximal := hM
    letI : Field (R ⧸ M) := Ideal.Quotient.field M
    apply h
    refine ⟨R ⧸ M, inferInstance, Ideal.Quotient.mk M, ?_⟩
    intro x hx
    exact (Ideal.Quotient.eq_zero_iff_mem (I := M)).mpr (hIM hx)

theorem patch_fiber_iff_no_field {R : Type} [CommRing R] (I : Ideal R) (p : ℕ) :
    (1 : R) ∈ I ⊔ Ideal.span ({(p : R)} : Set R) ↔
      ¬ ∃ (K : Type) (_ : Field K) (φ : R →+* K), (p : K) = 0 ∧ I ≤ RingHom.ker φ := by
  rw [patch_one_iff_no_field]
  apply not_congr
  constructor
  · rintro ⟨K, inst, φ, hφ⟩
    letI : Field K := inst
    refine ⟨K, inst, φ, ?_, le_trans le_sup_left hφ⟩
    have hs : Ideal.span ({(p : R)} : Set R) ≤ RingHom.ker φ := le_trans le_sup_right hφ
    have he : φ (p : R) = 0 := (Ideal.span_singleton_le_iff_mem _).mp hs
    simpa only [map_natCast] using he
  · rintro ⟨K, inst, φ, hp, hφ⟩
    letI : Field K := inst
    refine ⟨K, inst, φ, sup_le hφ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩
    change φ (p : R) = 0
    simpa only [map_natCast] using hp
```
