```lean
theorem section_generic_affine_zero
    {A R K S : Type*} [CommRing A] [IsDomain A] [CommRing R] [Field K] [CommRing S]
    [Algebra A K] [IsFractionRing A K] [Algebra R S]
    (b : A →+* R) [IsLocalization ((nonZeroDivisors A).map b) S]
    (q : R →+* A) (F : R) (hqb : ∀ a, q (b a) = a)
    (hker : RingHom.ker q = Ideal.span {F}) :
    ∃ π : S →+* K, Function.Surjective π ∧
      RingHom.ker π = Ideal.span {algebraMap R S F} ∧
      ∀ r, π (algebraMap R S r) = algebraMap A K (q r) := by
  let M := (nonZeroDivisors A).map b
  let g := (algebraMap A K).comp q
  have hn {a : A} (ha : a ∈ nonZeroDivisors A) : algebraMap A K a ≠ 0 := by
    intro hz
    apply mem_nonZeroDivisors_iff_ne_zero.mp ha
    exact IsFractionRing.injective A K (hz.trans (map_zero _).symm)
  have hg (d : M) : IsUnit (g (d : R)) := by
    obtain ⟨a, ha, he⟩ := d.property
    change IsUnit (algebraMap A K (q (d : R)))
    rw [← he, hqb]
    exact isUnit_iff_ne_zero.mpr (hn ha)
  let π : S →+* K := IsLocalization.lift hg
  have hπ (r : R) : π (algebraMap R S r) = algebraMap A K (q r) :=
    IsLocalization.lift_eq hg r
  have hπb (a : A) : π (algebraMap R S (b a)) = algebraMap A K a := by rw [hπ, hqb]
  refine ⟨π, ?_, ?_, hπ⟩
  · intro k
    obtain ⟨⟨a, d⟩, hk⟩ := IsLocalization.surj (nonZeroDivisors A) k
    let w : M := ⟨b d, ⟨(d : A), d.property, rfl⟩⟩
    obtain ⟨v, hv⟩ := (IsLocalization.map_units S w).exists_left_inv
    have hvK : π v * algebraMap A K (d : A) = 1 := by
      have H := congrArg π hv
      change π (v * algebraMap R S (b (d : A))) = π 1 at H
      simpa only [map_mul, hπb, map_one] using H
    refine ⟨algebraMap R S (b a) * v, mul_right_cancel₀ (hn d.property) ?_⟩
    change k * algebraMap A K (d : A) = algebraMap A K a at hk
    rw [map_mul, hπb, mul_assoc, hvK, mul_one, hk]
  · apply le_antisymm
    · intro x hx
      change π x = 0 at hx
      obtain ⟨⟨a, d⟩, hs⟩ := IsLocalization.surj M x
      change x * algebraMap R S (d : R) = algebraMap R S a at hs
      have ha : q a = 0 := by
        apply IsFractionRing.injective A K
        have h := congrArg π hs
        rw [map_mul, hx, zero_mul, hπ] at h
        exact h.symm.trans (map_zero _).symm
      have hm : a ∈ RingHom.ker q := ha
      rw [hker] at hm
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hm
      obtain ⟨v, hv⟩ := (IsLocalization.map_units S d).exists_right_inv
      apply Ideal.mem_span_singleton.mpr
      refine ⟨algebraMap R S t * v, ?_⟩
      calc
        x = x * (algebraMap R S (d : R) * v) := by rw [hv, mul_one]
        _ = algebraMap R S F * (algebraMap R S t * v) := by
          rw [← mul_assoc, hs, ht, map_mul, mul_assoc]
    · apply Ideal.span_le.mpr
      intro t ht
      obtain rfl := Set.mem_singleton_iff.mp ht
      have hf : F ∈ RingHom.ker q := hker ▸ Ideal.subset_span (Set.mem_singleton F)
      change π (algebraMap R S F) = 0
      rw [hπ, show q F = 0 from hf, map_zero]

#check Ideal.sum_ramification_inertia
#check Ideal.ramificationIdx
#check Ideal.inertiaDeg
#check RingHom.quotientKerEquivOfSurjective
```
