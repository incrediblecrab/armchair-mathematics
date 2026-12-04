```lean
open scoped Polynomial
open Polynomial

theorem modification_quadratic_irreducible {R : Type*} [CommRing R] [IsDomain R]
    (s : R) (hs : ∀ w : R, w ^ 2 ≠ s) :
    Irreducible ((X : R[X]) ^ 2 - C s) := by
  let f : R[X] := X ^ 2 - C s
  change Irreducible f
  have hd : f.natDegree = 2 := by
    have low := natDegree_add_le f (C s)
    have up := natDegree_sub_le ((X : R[X]) ^ 2) (C s)
    rw [show f + C s = X ^ 2 from sub_add_cancel _ _] at low
    change f.natDegree ≤ _ at up
    simp only [natDegree_X_pow, natDegree_C, Nat.max_zero] at low up
    omega
  have hl : f.leadingCoeff = 1 := by
    change f.coeff f.natDegree = 1
    rw [hd]
    simp [f, coeff_X_pow, coeff_C]
  have hfn : f ≠ 0 := by intro hf; simp [hf] at hd
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · intro hu
    obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hu
    rw [← hc, natDegree_C] at hd
    omega
  intro p q hpq
  have hpn : p ≠ 0 := fun h => hfn (by rw [hpq, h, zero_mul])
  have hqn : q ≠ 0 := fun h => hfn (by rw [hpq, h, mul_zero])
  have hsum : p.natDegree + q.natDegree = 2 := by
    rwa [hpq, natDegree_mul hpn hqn] at hd
  have hprod : p.leadingCoeff * q.leadingCoeff = 1 := by
    rwa [hpq, leadingCoeff_mul] at hl
  have hu : IsUnit (p.leadingCoeff * q.leadingCoeff) := hprod.symm ▸ isUnit_one
  have constant_unit (t : R[X]) (ht : t.natDegree = 0) (hut : IsUnit t.leadingCoeff) :
      IsUnit t := by
    have he : t = C t.leadingCoeff := by
      change t = C (t.coeff t.natDegree)
      rw [ht]
      exact Polynomial.eq_C_of_natDegree_eq_zero ht
    exact he ▸ hut.map C
  by_cases hp : p.natDegree = 0
  · exact Or.inl (constant_unit p hp (isUnit_of_mul_isUnit_left hu))
  by_cases hq : q.natDegree = 0
  · exact Or.inr (constant_unit q hq (isUnit_of_mul_isUnit_right hu))
  have hp1 : p.natDegree = 1 := by omega
  have ep : p = X * C p.leadingCoeff + C (p.coeff 0) := by
    have hz : p.divX.natDegree = 0 := by rw [natDegree_divX, hp1]
    have ec := Polynomial.eq_C_of_natDegree_eq_zero hz
    have hcoeff : p.divX.coeff 0 = p.leadingCoeff := by
      change p.divX.coeff 0 = p.coeff p.natDegree
      rw [hp1, coeff_divX]
    rw [hcoeff] at ec
    simpa only [ec] using (Polynomial.X_mul_divX_add p).symm
  let w := -(p.coeff 0 * q.leadingCoeff)
  have hw : w * p.leadingCoeff + p.coeff 0 = 0 := calc
    _ = -(p.coeff 0 * (p.leadingCoeff * q.leadingCoeff)) + p.coeff 0 := by dsimp [w]; ring
    _ = 0 := by rw [hprod, mul_one, neg_add_cancel]
  have hwp : p.eval w = 0 := by
    calc
      p.eval w = (X * C p.leadingCoeff + C (p.coeff 0)).eval w :=
        congrArg (Polynomial.eval w) ep
      _ = 0 := by simpa only [eval_add, eval_mul, eval_X, eval_C] using hw
  have h := congrArg (Polynomial.eval w) hpq
  change (X ^ 2 - C s).eval w = (p * q).eval w at h
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_mul, hwp, zero_mul, sub_eq_zero] at h
  exact (hs w h).elim

theorem modification_cusp_prime :
    Prime ((X : (ℂ[X])[X]) ^ 2 - (C (X : ℂ[X])) ^ 3) := by
  rw [← map_pow]
  apply Irreducible.prime
  apply modification_quadratic_irreducible
  intro w he
  have h := congrArg Polynomial.natDegree he
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, Nat.mul_one] at h
  omega

theorem modification_cusp_center_not_prime :
    ¬ (Ideal.span ({(X : (ℂ[X])[X]) ^ 2 - (C (X : ℂ[X])) ^ 3,
      C (X : ℂ[X])} : Set ((ℂ[X])[X]))).IsPrime := by
  let x : (ℂ[X])[X] := C (X : ℂ[X])
  let y : (ℂ[X])[X] := X
  let a := y ^ 2 - x ^ 3
  let J := Ideal.span ({a, x} : Set ((ℂ[X])[X]))
  let π := Polynomial.mapRingHom (Polynomial.evalRingHom (0 : ℂ))
  have hx : π x = 0 := by
    change (C (X : ℂ[X])).map (Polynomial.evalRingHom (0 : ℂ)) = 0
    simp
  have hy : π y = X := Polynomial.map_X _
  have ha : π a = X ^ 2 := by simp [a, hx, hy]
  let K := Ideal.span {(X : ℂ[X]) ^ 2}
  have hle : J ≤ Ideal.comap π K := by
    apply Ideal.span_le.mpr
    intro t ht
    change π t ∈ K
    rcases Set.mem_insert_iff.mp ht with h | h
    · rw [h, ha]
      exact Ideal.subset_span (Set.mem_singleton _)
    · rw [Set.mem_singleton_iff.mp h, hx]
      exact K.zero_mem
  have hny : y ∉ J := by
    intro h
    have hm : π y ∈ K := hle h
    rw [hy] at hm
    have hdeg := Polynomial.natDegree_le_of_dvd
      (Ideal.mem_span_singleton.mp hm) (Polynomial.X_ne_zero (R := ℂ))
    simpa using hdeg
  have hxm : x ∈ J := Ideal.subset_span (by simp)
  have ham : a ∈ J := Ideal.subset_span (by simp)
  have hx3 : x ^ 3 ∈ J := by
    rw [pow_succ]
    exact J.mul_mem_left _ hxm
  have hy2 : y * y ∈ J := by
    simpa only [a, sub_add_cancel, pow_two] using J.add_mem ham hx3
  change ¬ J.IsPrime
  intro hp
  exact (hp.mem_or_mem hy2).elim hny hny
```
