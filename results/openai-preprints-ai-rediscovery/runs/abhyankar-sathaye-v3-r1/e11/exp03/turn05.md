```lean
open scoped Polynomial

theorem pade_jet_length {K R J : Type*} [Field K] [CommRing R] [Algebra K R]
    [CommRing J] [Algebra K J] (g : R)
    [FiniteDimensional K (R ⧸ Ideal.span {g})]
    (j : R →ₐ[K] J) (hs : Function.Surjective j) (hz : j g = 0) :
    Module.finrank K J ≤ Module.finrank K (R ⧸ Ideal.span {g}) := by
  let I := Ideal.span {g}
  have kills (r : R) (hr : r ∈ I) : j r = 0 := by
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hr
    rw [hv, map_mul, hz, zero_mul]
  let l := Ideal.Quotient.liftₐ I j kills
  have hl : Function.Surjective l := by
    intro y
    obtain ⟨r, rfl⟩ := hs y
    exact ⟨Ideal.Quotient.mk I r, DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I j kills) r⟩
  first
  | exact l.toLinearMap.finrank_le_finrank_of_surjective hl
  | exact LinearMap.finrank_le_finrank_of_surjective l.toLinearMap hl

open Polynomial in
theorem pade_trunc_finrank (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (K[X] ⧸ Ideal.span {(X : K[X]) ^ n}) = n := by
  change Module.finrank K (AdjoinRoot ((X : K[X]) ^ n)) = n
  have hn : (X : K[X]) ^ n ≠ 0 := pow_ne_zero _ X_ne_zero
  first
  | simpa using (AdjoinRoot.powerBasis hn).finrank
  | simpa using (AdjoinRoot.powerBasis' (monic_X_pow n : ((X : K[X]) ^ n).Monic)).finrank
  | rw [AdjoinRoot.finrank hn]; simp
  | rw [(AdjoinRoot.powerBasis hn).finrank]; change ((X : K[X]) ^ n).natDegree = n; simp

open Polynomial in
theorem pade_exact_of_slice_length {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (N : ℕ) (t g : R)
    (j : R →ₐ[K] (K[X] ⧸ Ideal.span {(X : K[X]) ^ (N+1)}))
    (ht : j t = Ideal.Quotient.mk _ X) (hz : j g = 0)
    (hbez : g ≠ 0 → FiniteDimensional K (R ⧸ Ideal.span {g}) ∧
      Module.finrank K (R ⧸ Ideal.span {g}) ≤ N) : g = 0 := by
  by_contra hn
  obtain ⟨hfd, hbound⟩ := hbez hn
  letI : FiniteDimensional K (R ⧸ Ideal.span {g}) := hfd
  let I := Ideal.span {(X : K[X]) ^ (N+1)}
  let π := Ideal.Quotient.mkₐ K I
  have he : j.comp (Polynomial.aeval t) = π := by
    apply Polynomial.algHom_ext
    change j (Polynomial.aeval t X) = π X
    rwa [Polynomial.aeval_X]
  have hs : Function.Surjective j := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I y
    exact ⟨Polynomial.aeval t p, DFunLike.congr_fun he p⟩
  have h := pade_jet_length g j hs hz
  rw [pade_trunc_finrank] at h
  omega

#check AdjoinRoot.powerBasis
#check AdjoinRoot.powerBasis'
#check PowerBasis.finrank
#check LinearMap.finrank_le_finrank_of_surjective
```
