```lean
open scoped Polynomial

theorem chart_adic_approx {A R : Type*} [CommRing A] [CommRing R]
    (E : A[X] →+* R)
    (hres : ∀ r : R, ∃ a : A, E Polynomial.X ∣ r - E (Polynomial.C a))
    (m : ℕ) (r : R) :
    ∃ p : A[X], E Polynomial.X ^ m ∣ r - E p := by
  induction m generalizing r with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨p, z, hz⟩ := ih r
    obtain ⟨a, w, hw⟩ := hres z
    refine ⟨p + Polynomial.X ^ m * Polynomial.C a, w, ?_⟩
    rw [map_add, map_mul, map_pow, pow_succ]
    linear_combination hz + (E Polynomial.X) ^ m * hw

theorem chart_adic_reflect {A R : Type*} [CommRing A] [CommRing R] [IsDomain R]
    (E : A[X] →+* R) (hn : E Polynomial.X ≠ 0)
    (hfaith : ∀ a : A, E Polynomial.X ∣ E (Polynomial.C a) → a = 0)
    (m : ℕ) (p : A[X]) :
    E Polynomial.X ^ m ∣ E p ↔ Polynomial.X ^ m ∣ p := by
  constructor
  · induction m generalizing p with
    | zero => simp
    | succ m ih =>
      rintro ⟨z, hz⟩
      rw [pow_succ', mul_assoc] at hz
      have hp : E p = E Polynomial.X * E p.divX + E (Polynomial.C (p.coeff 0)) := by
        simpa only [map_add, map_mul] using (congrArg E (Polynomial.X_mul_divX_add p)).symm
      have hc : p.coeff 0 = 0 := by
        apply hfaith
        refine ⟨E Polynomial.X ^ m * z - E p.divX, ?_⟩
        linear_combination hz - hp
      have hp' : Polynomial.X * p.divX = p := by
        simpa only [hc, map_zero, add_zero] using Polynomial.X_mul_divX_add p
      have he : E Polynomial.X * E p.divX = E Polynomial.X * (E Polynomial.X ^ m * z) := by
        rw [← map_mul, hp', hz]
      obtain ⟨u, hu⟩ := ih p.divX ⟨z, mul_left_cancel₀ hn he⟩
      exact ⟨u, by rw [← hp', hu, pow_succ', mul_assoc]⟩
  · rintro ⟨q, rfl⟩
    exact ⟨E q, by rw [map_mul, map_pow]⟩

theorem chart_adic_separated {S : Type*} [CommRing S] [IsDomain S] [IsNoetherianRing S]
    (t : S) (ht : ¬ IsUnit t) (z : S) (hz : ∀ m : ℕ, t ^ m ∣ z) : z = 0 := by
  by_cases ht0 : t = 0
  · simpa [ht0] using hz 1
  by_contra hn
  let M : Set (Ideal S) :=
    {I | ∃ a : S, a ≠ 0 ∧ (∀ m : ℕ, t ^ m ∣ a) ∧ Ideal.span {a} = I}
  obtain ⟨J, ⟨a, ha, hall, rfl⟩, hmax⟩ :=
    (wellFounded_gt : WellFounded ((· > ·) : Ideal S → Ideal S → Prop)).has_min M
      ⟨Ideal.span {z}, z, hn, hz, rfl⟩
  obtain ⟨b, hb⟩ : t ∣ a := by simpa using hall 1
  have hbn : b ≠ 0 := fun h => ha (by rw [hb, h, mul_zero])
  have hbpow (m : ℕ) : t ^ m ∣ b := by
    obtain ⟨w, hw⟩ := hall (m + 1)
    rw [hb, pow_succ', mul_assoc] at hw
    exact ⟨w, mul_left_cancel₀ ht0 hw⟩
  apply hmax (Ideal.span {b}) ⟨b, hbn, hbpow, rfl⟩
  apply lt_of_le_not_ge
  · apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    exact Ideal.mem_span_singleton.mpr ⟨t, hb.trans (mul_comm t b)⟩
  · intro h
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (h (Ideal.subset_span (Set.mem_singleton b)))
    have e : b * 1 = b * (t * u) := calc
      b * 1 = b := mul_one _
      _ = a * u := hu
      _ = b * (t * u) := by rw [hb]; ring
    exact ht (isUnit_of_dvd_one ⟨u, mul_left_cancel₀ hbn e⟩)
```
