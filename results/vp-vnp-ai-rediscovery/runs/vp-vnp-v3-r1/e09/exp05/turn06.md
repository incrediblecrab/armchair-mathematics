```lean
theorem probe_independent_over_int_image {T K R : Type} [Field K] [CommRing R]
    [Algebra R K] (ι : ℤ →+* R) (hι : Function.Surjective ι)
    (hinj : Function.Injective (algebraMap R K))
    (θ : MvPolynomial T ℤ →+* K)
    (hker : ∀ p, θ p = 0 → MvPolynomial.map (Int.castRingHom K) p = 0) :
    AlgebraicIndependent R (fun t : T => θ (X t)) := by
  let x : T → K := fun t => θ (X t)
  have hcomp : (algebraMap R K).comp ι = Int.castRingHom K := Subsingleton.elim _ _
  have hC : θ.comp (C : ℤ →+* MvPolynomial T ℤ) = (algebraMap R K).comp ι :=
    Subsingleton.elim _ _
  have hc (z : ℤ) : θ (C z) = algebraMap R K (ι z) := DFunLike.congr_fun hC z
  have hev (p : MvPolynomial T ℤ) : aeval x (MvPolynomial.map ι p) = θ p := by
    induction p using MvPolynomial.induction_on <;> simp_all [x]
  apply algebraicIndependent_iff.mpr
  intro q hq
  obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective ι hι q
  have hz := hker p ((hev p).symm.trans hq)
  ext d
  have hz' : (Int.castRingHom K) (p.coeff d) = 0 := by
    simpa [MvPolynomial.coeff_map] using
      congrArg (fun f : MvPolynomial T K => f.coeff d) hz
  have hcoeff : ι (p.coeff d) = 0 := by
    apply hinj
    rw [map_zero, ← RingHom.comp_apply, hcomp]
    exact hz'
  simpa [MvPolynomial.coeff_map] using hcoeff

theorem probe_mul_le_ker_iff {A K : Type} [CommRing A] [Field K]
    (φ : A →+* K) (I J : Ideal A) :
    I * J ≤ RingHom.ker φ ↔ I ≤ RingHom.ker φ ∨ J ≤ RingHom.ker φ := by
  classical
  constructor
  · intro h
    by_cases hi : I ≤ RingHom.ker φ
    · exact Or.inl hi
    · right
      obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp
        (show ¬ (I : Set A) ⊆ (RingHom.ker φ : Set A) from hi)
      intro y hy
      change φ y = 0
      have hz : φ (x * y) = 0 := h (Ideal.mul_mem_mul hx hy)
      rw [map_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left hx'
  · intro h
    apply Ideal.mul_le.mpr
    intro x hx y hy
    change φ (x * y) = 0
    rw [map_mul]
    rcases h with hi | hj
    · exact mul_eq_zero_of_left (hi hx) _
    · exact mul_eq_zero_of_right _ (hj hy)

theorem probe_prod_le_ker_iff {A K L : Type} [CommRing A] [Field K]
    (φ : A →+* K) (s : Finset L) (J : L → Ideal A) :
    (∏ l ∈ s, J l) ≤ RingHom.ker φ ↔ ∃ l ∈ s, J l ≤ RingHom.ker φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · intro h
      have hz : φ 1 = 0 := h (show (1 : A) ∈ ∏ l ∈ (∅ : Finset L), J l by simp)
      simp at hz
    · simp
  | insert l s hl ih =>
    rw [Finset.prod_insert hl, probe_mul_le_ker_iff, ih]
    simp

theorem probe_pool_models {A K N L : Type} [CommRing A] [Field K]
    (φ : A →+* K) (layouts : N → Finset L) (J : N → L → Ideal A) :
    (⨆ n, ∏ l ∈ layouts n, J n l) ≤ RingHom.ker φ ↔
      ∀ n, ∃ l ∈ layouts n, J n l ≤ RingHom.ker φ := by
  simp only [iSup_le_iff, probe_prod_le_ker_iff]

theorem probe_mixed_characteristic_mem {A : Type} [CommRing A] (I : Ideal A)
    (c t u : A) (h₂ : 2 * t ∈ I) (hodd : (2 * c - 1) * u ∈ I) :
    t * u ∈ I := by
  have he : c * u * (2 * t) - t * ((2 * c - 1) * u) = t * u := by ring
  exact he ▸ I.sub_mem (I.mul_mem_left _ h₂) (I.mul_mem_left _ hodd)

#find Algebra.trdeg _ _ ≤ Cardinal.mk _
#find Algebra.trdeg _ _ + Algebra.trdeg _ _ = Algebra.trdeg _ _
#find AlgebraicIndependent _ _ ↔ AlgebraicIndependent _ _
#find AlgebraicIndependent _ _ → Cardinal.mk _ ≤ Cardinal.mk _
```
