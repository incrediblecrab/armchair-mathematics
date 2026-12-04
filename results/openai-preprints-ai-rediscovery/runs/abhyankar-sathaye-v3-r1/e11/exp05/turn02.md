```lean
open scoped Polynomial

section GenericSlice

theorem slice_line_derivation {K : Type*} [Field K]
    (δ : Derivation K K[X] K[X]) (p : K[X]) :
    δ p = δ Polynomial.X * p.derivative := by
  have hc (a : K) : δ (Polynomial.C a) = 0 := by
    change δ (algebraMap K K[X] a) = 0
    simp
  refine Polynomial.recOnHorner
    (M := fun q => δ q = δ Polynomial.X * q.derivative) p ?_ ?_ ?_
  · simp
  · intro q a _ _ ih
    simp [hc, ih]
  · intro q _ ih
    simp only [Derivation.leibniz, smul_eq_mul, Polynomial.derivative_mul,
      Polynomial.derivative_X, ih]
    ring

theorem slice_generic_multiplier {K R : Type*} [Field K] [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (j : R →+* K[X]) (δ : Derivation K K[X] K[X])
    (hcomm : ∀ r, j (D r) = δ (j r))
    (hspan : Ideal.span (Set.range (fun r : R => j (D r))) = ⊤) :
    ∃ a : K, a ≠ 0 ∧ ∀ r, j (D r) = Polynomial.C a * (j r).derivative := by
  have hle : Ideal.span (Set.range (fun r : R => j (D r))) ≤
      Ideal.span {δ Polynomial.X} := by
    apply Ideal.span_le.mpr
    rintro _ ⟨r, rfl⟩
    exact Ideal.mem_span_singleton.mpr
      ⟨(j r).derivative, (hcomm r).trans (slice_line_derivation δ _)⟩
  rw [hspan] at hle
  obtain ⟨a, ha, he⟩ := Polynomial.isUnit_iff.mp
    (Ideal.span_singleton_eq_top.mp (top_unique hle))
  have hX : δ Polynomial.X = Polynomial.C a := by first | exact he | exact he.symm
  exact ⟨a, ha.ne_zero, fun r => by rw [hcomm, slice_line_derivation, hX]⟩

theorem slice_generic_nilpotent {K R : Type*} [Field K] [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (j : R →+* K[X]) (hj : Function.Injective j)
    (a : K) (hgen : ∀ r, j (D r) = Polynomial.C a * (j r).derivative)
    (r : R) : ∃ n : ℕ, (D : R → R)^[n] r = 0 := by
  have drop (x : R) (hn : D x ≠ 0) : (j (D x)).natDegree < (j x).natDegree := by
    have hne : j (D x) ≠ 0 := fun h => hn (hj (h.trans (map_zero j).symm))
    have hpos : (j x).natDegree ≠ 0 := by
      intro hz
      have he := Polynomial.eq_C_of_natDegree_eq_zero (p := j x) hz
      apply hne
      rw [hgen, he, Polynomial.derivative_C, mul_zero]
    have hd : (j x).derivative.natDegree < (j x).natDegree := by
      first
      | exact Polynomial.natDegree_derivative_lt hpos
      | exact Polynomial.natDegree_derivative_lt (Nat.pos_of_ne_zero hpos)
      | exact?
    rw [hgen]
    exact lt_of_le_of_lt (by simpa only [Polynomial.natDegree_C, zero_add] using
      (Polynomial.natDegree_mul_le (p := Polynomial.C a) (q := (j x).derivative))) hd
  generalize he : (j r).natDegree = d
  induction d using Nat.strong_induction_on generalizing r with
  | ind d ih =>
    by_cases hz : D r = 0
    · exact ⟨1, by simpa using hz⟩
    · obtain ⟨n, hn⟩ := ih _ (he ▸ drop r hz) (D r) rfl
      exact ⟨n+1, by simpa only [Function.iterate_succ_apply] using hn⟩

theorem slice_witness_of_nilpotent {R : Type*} [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (r : R) (hr : D r ≠ 0)
    (n : ℕ) (hn : (D : R → R)^[n] r = 0) :
    ∃ s : R, D (D s) = 0 ∧ D s ≠ 0 := by
  induction n generalizing r with
  | zero =>
    change r = 0 at hn
    exact (hr (by rw [hn, map_zero])).elim
  | succ n ih =>
    by_cases h : D (D r) = 0
    · exact ⟨r, h, hr⟩
    · exact ih (D r) h (by simpa only [Function.iterate_succ_apply] using hn)

end GenericSlice
```
