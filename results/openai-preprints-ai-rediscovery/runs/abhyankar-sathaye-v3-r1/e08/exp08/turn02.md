```lean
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
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  apply sub_eq_zero.mp
  apply normalJac_shift_no_single H hH (p q) d (r - s)
  intro i
  calc
    H * p q (i - 1) - p q i = p ((H - 1) * q) i := by
      rw [sub_mul H 1 q, one_mul, map_sub p (H * q) q, Finsupp.sub_apply, hstep]
    _ = p (r - s) i := congrArg (fun x : R => p x i) hq.symm
    _ = if i = d then r - s else 0 := by
      rw [map_sub p r s, Finsupp.sub_apply, hr i, hs i]
      split <;> simp

theorem normalJac_power_shift {R : Type*} [CommRing R]
    (p : R →+ (ℤ →₀ R)) (H : R)
    (hstep : ∀ (v : R) (i : ℤ), p (H * v) i = H * p v (i - 1))
    {d : ℤ} {s : R} (hs : NormalJacHomogeneous p d s) (m : ℕ) :
    NormalJacHomogeneous p (d + (m : ℤ)) (H ^ m * s) := by
  induction m with
  | zero => simpa using hs
  | succ m ih =>
    intro i
    have hmul : H ^ (m + 1) * s = H * (H ^ m * s) := by rw [pow_succ', mul_assoc]
    rw [hmul, hstep, ih (i - 1)]
    by_cases hi : i = d + ((m + 1 : ℕ) : ℤ)
    · have hi' : i - 1 = d + (m : ℤ) := by omega
      rw [if_pos hi', if_pos hi]
    · have hi' : i - 1 ≠ d + (m : ℤ) := by omega
      rw [if_neg hi', if_neg hi, mul_zero]

theorem normalJac_nonnegative_piece {R : Type*} [CommRing R] [IsDomain R]
    (p : R →+ (ℤ →₀ R)) (H : R) (hH : H ≠ 0)
    (hstep : ∀ (v : R) (i : ℤ), p (H * v) i = H * p v (i - 1))
    (hlift : ∀ r : R, ∃ s : R, NormalJacHomogeneous p 0 s ∧
      Ideal.Quotient.mk (Ideal.span {H - 1}) s = Ideal.Quotient.mk (Ideal.span {H - 1}) r)
    (m : ℕ) (r : R) :
    NormalJacHomogeneous p (m : ℤ) r ↔
      ∃ s : R, NormalJacHomogeneous p 0 s ∧ r = H ^ m * s := by
  let Q := Ideal.Quotient.mk (Ideal.span {H - 1})
  have hQ : Q H = 1 := by
    have hz : Q (H - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rwa [map_sub, map_one, sub_eq_zero] at hz
  have shift (s : R) (hs : NormalJacHomogeneous p 0 s) :
      NormalJacHomogeneous p (m : ℤ) (H ^ m * s) := by
    simpa only [zero_add] using normalJac_power_shift p H hstep hs m
  constructor
  · intro hr
    obtain ⟨s, hs, he⟩ := hlift r
    have hprod : Q (H ^ m * s) = Q s := by rw [map_mul, map_pow, hQ, one_pow, one_mul]
    exact ⟨s, hs, normalJac_residue_injective p H hH hstep hr (shift s hs)
      (he.symm.trans hprod.symm)⟩
  · rintro ⟨s, hs, rfl⟩
    exact shift s hs
```
