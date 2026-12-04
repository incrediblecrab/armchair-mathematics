```lean
open scoped BigOperators

theorem normalJac_shift_no_single {R : Type*} [CommRing R] [IsDomain R]
    (H : R) (hH : H ≠ 0) (q : ℤ →₀ R) (d : ℤ) (r : R)
    (he : ∀ i : ℤ, H * q (i - 1) - q i = if i = d then r else 0) :
    r = 0 := by
  classical
  have empty : ¬ q.support.Nonempty := by
    intro hn
    let a := q.support.min' hn
    let b := q.support.max' hn
    have ha : a ∈ q.support := Finset.min'_mem _ hn
    have hb : b ∈ q.support := Finset.max'_mem _ hn
    have hab : a ≤ b := Finset.min'_le _ _ hb
    have hlo : q (a - 1) = 0 := by
      by_contra h
      have hh : a ≤ a - 1 := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr h)
      omega
    have hhi : q (b + 1) = 0 := by
      by_contra h
      have hh : b + 1 ≤ b := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr h)
      omega
    have had : a = d := by
      by_contra h
      have e := he a
      rw [if_neg h, hlo, mul_zero, zero_sub, neg_eq_zero] at e
      exact Finsupp.mem_support_iff.mp ha e
    have hbd : b + 1 = d := by
      by_contra h
      have e := he (b + 1)
      rw [if_neg h, hhi, sub_zero, show b + 1 - 1 = b by omega] at e
      exact (mul_ne_zero hH (Finsupp.mem_support_iff.mp hb)) e
    omega
  have hzero (i : ℤ) : q i = 0 := by
    by_contra h
    exact empty ⟨i, Finsupp.mem_support_iff.mpr h⟩
  simpa [hzero] using (he d).symm

def NormalJacHomogeneous {R : Type*} [CommRing R]
    (p : R →+ (ℤ →₀ R)) (d : ℤ) (r : R) : Prop :=
  ∀ i : ℤ, p r i = if i = d then r else 0

theorem normalJac_residue_injective {R : Type*} [CommRing R] [IsDomain R]
    (p : R →+ (ℤ →₀ R)) (H : R) (hH : H ≠ 0)
    (hstep : ∀ (v : R) (i : ℤ), p (H * v) i = H * p v (i - 1))
    {d : ℤ} {r s : R} (hr : NormalJacHomogeneous p d r)
    (hs : NormalJacHomogeneous p d s)
    (he : Ideal.Quotient.mk (Ideal.span {H - 1}) r =
      Ideal.Quotient.mk (Ideal.span {H - 1}) s) : r = s := by
  classical
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  apply sub_eq_zero.mp
  apply normalJac_shift_no_single H hH (p q) d (r - s)
  intro i
  calc
    H * p q (i - 1) - p q i = p ((H - 1) * q) i := by
      rw [sub_mul, one_mul, map_sub]
      change _ = p (H * q) i - p q i
      rw [hstep]
    _ = p (r - s) i := congrArg (fun x : R => p x i) hq.symm
    _ = if i = d then r - s else 0 := by
      rw [map_sub]
      change p r i - p s i = _
      rw [hr i, hs i]
      split <;> simp
```
