```lean
open MvPolynomial

theorem normalJac_darboux_residue {ι : Type*}
    (D : MvPolynomial ι ℂ → MvPolynomial ι ℂ)
    (hD : ∀ x y, D (x * y) = x * D y + y * D x)
    {F : MvPolynomial ι ℂ} (hpos : 0 < F.totalDegree)
    (hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {F}) (D F)))
    {r g : MvPolynomial ι ℂ} (he : D r = g * r) (hdvd : F ∣ r) :
    r = 0 := by
  let Q := Ideal.Quotient.mk (Ideal.span {F})
  have hF : F ≠ 0 := by
    intro hz
    simp [hz] at hpos
  have hQF : Q F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hpow (m : ℕ) :
      D (F ^ (m + 1)) = C ((m + 1 : ℕ) : ℂ) * F ^ m * D F := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ F (m + 1), hD, ih, pow_succ F m, Nat.cast_succ (m + 1),
        map_add, map_one]
      ring
  have liftFactor (m : ℕ) (u : MvPolynomial ι ℂ) (hu : r = F ^ (m + 1) * u) :
      F ∣ u := by
    have hh := he
    rw [hu, hD, hpow, pow_succ F m] at hh
    have hc : F ^ m * (F * D u + (C ((m + 1 : ℕ) : ℂ) * D F) * u) =
        F ^ m * (F * (g * u)) := by
      linear_combination hh
    have hmod := congrArg Q (mul_left_cancel₀ (pow_ne_zero _ hF) hc)
    simp only [map_add, map_mul, hQF, zero_mul, zero_add] at hmod
    have hn : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hnum : IsUnit (Q (C ((m + 1 : ℕ) : ℂ))) :=
      (isUnit_iff_ne_zero.mpr hn).map (Q.comp C)
    change IsUnit (Q (D F)) at hunit
    obtain ⟨v, hv⟩ := hnum.mul hunit
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Q u = 0
    rw [← hv] at hmod
    simpa [← mul_assoc] using congrArg (fun z => ↑(v⁻¹) * z) hmod
  have big (m : ℕ) : F ^ (m + 1) ∣ r := by
    induction m with
    | zero => simpa using hdvd
    | succ m ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := liftFactor m u hu
      exact ⟨v, by rw [hu, hv, pow_succ F (m + 1), mul_assoc]⟩
  have degpow (k : ℕ) : (F ^ k).totalDegree = k * F.totalDegree := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hF) hF, ih, Nat.succ_mul]
  by_contra hr
  obtain ⟨u, hu⟩ := big r.totalDegree
  have hnon : u ≠ 0 := fun h => hr (by simpa [h] using hu)
  have h := congrArg MvPolynomial.totalDegree hu
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ hF) hnon, degpow] at h
  have hle : (r.totalDegree + 1) * 1 ≤ (r.totalDegree + 1) * F.totalDegree :=
    Nat.mul_le_mul_left _ hpos
  omega
```
