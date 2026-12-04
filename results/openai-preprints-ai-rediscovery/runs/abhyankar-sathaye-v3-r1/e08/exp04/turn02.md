```lean
open scoped Polynomial

theorem exchange_graph_tail {A : Type*} [CommRing A] [IsDomain A]
    (t r : A[X]) (e : A) (ht : t ≠ 0) (he : t.eval e = 0)
    (Q : (A[X])[X])
    (hd : Polynomial.X - Polynomial.C t * Q ∣ Polynomial.X - Polynomial.C r) :
    ∃ b : A[X], Q = Polynomial.C b := by
  let F : (A[X])[X] := Polynomial.X - Polynomial.C t * Q
  let f := Polynomial.evalRingHom e
  have ht0 : f t = 0 := he
  have hmap : F.map f = Polynomial.X := by simp [F, ht0]
  have hnu : ¬ IsUnit F := by
    intro hu
    have h : IsUnit (F.map f) := hu.map (Polynomial.mapRingHom f)
    rw [hmap] at h
    exact (Polynomial.irreducible_X_sub_C (0 : A)).not_isUnit (by simpa using h)
  obtain ⟨d, hd⟩ := hd
  change Polynomial.X - Polynomial.C r = F * d at hd
  have hu := ((Polynomial.irreducible_X_sub_C r).isUnit_or_isUnit hd).resolve_left hnu
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
  obtain ⟨v, _, rfl⟩ := Polynomial.isUnit_iff.mp hc
  have hs := congrArg (Polynomial.map f) hd
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_mul, hmap,
    Polynomial.map_C] at hs
  have hv : (1 : A) = v := by
    simpa [f, Polynomial.coeff_mul_C] using
      congrArg (fun p : A[X] => p.coeff 1) hs
  subst v
  simp only [map_one, mul_one] at hd
  dsimp only [F] at hd
  have hh : Polynomial.C t * Q = Polynomial.C r := by linear_combination hd
  by_cases hQ : Q = 0
  · exact ⟨0, by simp [hQ]⟩
  have ht' : (Polynomial.C t : (A[X])[X]) ≠ 0 := by simpa using ht
  have hdeg := congrArg Polynomial.natDegree hh
  exact ⟨_, Polynomial.eq_C_of_natDegree_eq_zero (by
    simpa only [Polynomial.natDegree_mul ht' hQ, Polynomial.natDegree_C, zero_add] using hdeg)⟩
```
