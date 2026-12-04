```lean
/-- A single univariate specialization can certify that a deletion `b` and
contraction `a` have no common factor. The unit leading coefficient is
essential: it prevents the specialization from hiding a factor of `a`.

For the eight-variable Vámos basis polynomial, mark the last member of
pair D. Translate all seven other variables by `T`, then specialize their
offsets to `(0,0,0,0,1,1,1)` in pair order. The slice to test is
`a = 33*T^3 + 43*T^2 + 15*T + 1`,
`b = 4*T*(T+1)*(4*T+1)*(2*T+1)`. -/
theorem graph_coprime_of_one_slice
    {R S K : Type*} [CommRing R] [CommRing S] [IsDomain S] [Field K]
    (lift : R →+* Polynomial S) (back : Polynomial S →+* R)
    (hback : ∀ r, back (lift r) = r) (f : S →+* K) (a b : R)
    (ha : IsUnit (lift a).leadingCoeff)
    (hslice : IsRelPrime ((lift a).map f) ((lift b).map f)) :
    IsRelPrime a b := by
  intro d hda hdb
  have h₁ := map_dvd lift hda
  have h₂ := map_dvd lift hdb
  have hm : IsUnit ((lift d).map f) :=
    hslice (map_dvd (Polynomial.mapRingHom f) h₁)
      (map_dvd (Polynomial.mapRingHom f) h₂)
  obtain ⟨q, hq⟩ := h₁
  rw [hq, Polynomial.leadingCoeff_mul] at ha
  have hu : IsUnit (lift d).leadingCoeff := by
    first
    | exact (isUnit_mul.mp ha).1
    | exact isUnit_of_mul_isUnit_left ha
    | exact?
  have hn : f (lift d).leadingCoeff ≠ 0 := (hu.map f).ne_zero
  have hdeg : ((lift d).map f).natDegree = (lift d).natDegree := by
    first
    | apply Polynomial.natDegree_map_eq_of_leadingCoeff_ne_zero <;> assumption
    | exact?
  have hdvd : ((lift d).map f) ∣ (1 : Polynomial K) := by
    first
    | exact hm.dvd _
    | exact isUnit_iff_dvd_one.mp hm
  have hle := Polynomial.natDegree_le_of_dvd hdvd (one_ne_zero : (1 : Polynomial K) ≠ 0)
  rw [Polynomial.natDegree_one, hdeg] at hle
  have hzero : (lift d).natDegree = 0 := Nat.le_zero.mp hle
  have hconst : lift d = Polynomial.C (lift d).leadingCoeff := by
    change lift d = Polynomial.C ((lift d).coeff (lift d).natDegree)
    rw [hzero]
    exact Polynomial.eq_C_of_natDegree_eq_zero hzero
  have hunit : IsUnit (lift d) := by
    rw [hconst]
    exact hu.map (Polynomial.C : S →+* Polynomial S)
  simpa only [hback] using hunit.map back
```
