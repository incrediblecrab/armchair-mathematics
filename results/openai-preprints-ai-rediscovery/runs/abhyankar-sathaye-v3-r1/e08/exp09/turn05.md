```lean
theorem section_simple_on_model
    {k D B : Type*} [Field k] [CommRing D] [CommRing B] [IsDomain B]
    [Algebra k D] [Algebra k B] (j : D →ₐ[k] B) (π : B →ₐ[k] k) (t : D)
    (ht : j t ≠ 0) (hker : RingHom.ker π = Ideal.span {j t}) :
    Function.Surjective (π.comp j) ∧
      t ∈ RingHom.ker (π.comp j) ∧ t ∉ (RingHom.ker (π.comp j)) ^ 2 := by
  let P := RingHom.ker (π.comp j)
  let J : Ideal B := Ideal.span {j t}
  have hz : π (j t) = 0 := by
    change j t ∈ RingHom.ker π
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton _)
  refine ⟨fun c => ⟨algebraMap k D c, (π.comp j).commutes c⟩, hz, ?_⟩
  have hm : Ideal.map j.toRingHom P ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change j x ∈ Ideal.span {j t}
    rw [← hker]
    exact hx
  intro h
  change t ∈ P ^ 2 at h
  have hmap := Ideal.mem_map_of_mem j.toRingHom h
  rw [pow_two, Ideal.map_mul] at hmap
  have hs : j t ∈ J * J := (mul_le_mul' hm hm) hmap
  have hd : j t * j t ∣ j t := by
    apply Ideal.mem_span_singleton.mp
    simpa only [J, Ideal.span_singleton_mul_span_singleton] using hs
  obtain ⟨d, hd⟩ := hd
  have hi : j t * d = 1 := mul_left_cancel₀ ht (calc
    j t * (j t * d) = j t * j t * d := (mul_assoc _ _ _).symm
    _ = j t := hd.symm
    _ = j t * 1 := (mul_one _).symm)
  exact zero_ne_one (by simpa only [map_mul, hz, zero_mul, map_one] using congrArg π hi)

theorem section_degree_boundary_sum
    {A D K L : Type*} [CommRing A] [CommRing D] [Algebra A D]
    [IsDedekindDomain A] [IsDedekindDomain D] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra D L] [IsFractionRing D L]
    [Algebra K L] [Algebra A L] [IsScalarTower A D L] [IsScalarTower A K L]
    [Module.Finite A D] [DecidableEq (Ideal D)]
    {p : Ideal A} [p.IsMaximal] (hp : p ≠ ⊥)
    {P : Ideal D} (hP : P ∈ IsDedekindDomain.primesOverFinset p D)
    (he : p.ramificationIdx' P = 1) (hf : p.inertiaDeg' P = 1) :
    Module.finrank K L = 1 +
      ∑ Q ∈ (IsDedekindDomain.primesOverFinset p D).erase P,
        p.ramificationIdx' Q * p.inertiaDeg' Q := by
  rw [← Ideal.sum_ramification_inertia D K L hp]
  simpa only [he, hf, one_mul] using
    (Finset.add_sum_erase (IsDedekindDomain.primesOverFinset p D)
      (fun Q => p.ramificationIdx' Q * p.inertiaDeg' Q) hP).symm

#check Ideal.ramificationIdx'
#check Ideal.inertiaDeg'
#check IsDedekindDomain.mem_primesOverFinset_iff
#find _ ≤ _ ^ (Ideal.ramificationIdx' _ _)
#find Ideal.ramificationIdx' _ _ = 1
#find Ideal.inertiaDeg' _ _ = 1
```
