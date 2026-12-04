```lean
open MvPolynomial

section TransverseFiber

variable {ι k : Type*} [Field k] [CharZero k]

private abbrev SeRing (ι k : Type*) [Field k] := MvPolynomial ι k

theorem se_transverse_darboux_vanishing
    (D : Derivation k (SeRing ι k) (SeRing ι k)) (F g z : SeRing ι k)
    (hpos : 0 < F.totalDegree)
    (htrans : IsUnit (Ideal.Quotient.mk (Ideal.span {F}) (D F)))
    (hz : D z = g * z) (hdiv : F ∣ z) : z = 0 := by
  classical
  let R := SeRing ι k
  let π := Ideal.Quotient.mk (Ideal.span {F})
  have hπ : π F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))
  have hF : F ≠ 0 := by
    intro he
    simp [he] at hpos
  let c (m : ℕ) : R := C ((m : ℕ) : k)
  have hc (m : ℕ) : c (m + 1) = c m + 1 := by
    simp only [c, Nat.cast_succ, map_add, map_one]
  have hunit (m : ℕ) : IsUnit (π (c (m + 1)) * π (D F)) := by
    have hn : ((m + 1 : ℕ) : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    exact (((isUnit_iff_ne_zero.mpr hn).map (π.comp C)).mul htrans)
  have descent (d : ℕ) : ∀ q : R, q.totalDegree = d → ∀ m : ℕ,
      F * D q + (c (m + 1) * D F) * q = F * (g * q) → q = 0 := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro q hd m he
      have heπ := congrArg π he
      simp only [map_add, map_mul, hπ, zero_mul, zero_add] at heπ
      obtain ⟨v, hv⟩ := hunit m
      rw [← hv] at heπ
      have hqπ : π q = 0 := by
        have h := congrArg (fun t => (↑(v⁻¹) : R ⧸ Ideal.span {F}) * t) heπ
        simpa [← mul_assoc] using h
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hqπ)
      by_cases hr0 : r = 0
      · rw [hr, hr0, mul_zero]
      have hlt : r.totalDegree < d := by
        rw [hr, totalDegree_mul_of_isDomain hF hr0] at hd
        omega
      have he' : F * D r + (c (m + 1 + 1) * D F) * r = F * (g * r) := by
        apply mul_left_cancel₀ hF
        rw [hr, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at he
        rw [hc (m + 1)]
        linear_combination he
      rw [hr, ih _ hlt r rfl (m + 1) he', mul_zero]
  obtain ⟨q, hq⟩ := hdiv
  suffices q = 0 by rw [hq, this, mul_zero]
  apply descent _ q rfl 0
  rw [hq, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hz
  simp only [c, Nat.zero_add, Nat.cast_one, map_one, one_mul]
  linear_combination hz

theorem se_same_cofactor_eigenspace
    (D : Derivation k (SeRing ι k) (SeRing ι k)) (F H g : SeRing ι k)
    (hpos : 0 < F.totalDegree)
    (htrans : IsUnit (Ideal.Quotient.mk (Ideal.span {F}) (D F)))
    (hH : D H = g * H) (hH1 : F ∣ 1 - H)
    (hres : ∀ z, ∃ u, D u = 0 ∧ F ∣ z - u)
    (z : SeRing ι k) (hz : D z = g * z) :
    ∃ u, D u = 0 ∧ z = H * u := by
  obtain ⟨u, hu, hzu⟩ := hres z
  refine ⟨u, hu, sub_eq_zero.mp ?_⟩
  apply se_transverse_darboux_vanishing D F g (z - H * u) hpos htrans
  · rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hz, hH, hu]
    ring
  · have hd : F ∣ (z - u) + (1 - H) * u :=
      dvd_add hzu (dvd_mul_of_dvd_left hH1 u)
    have he : z - H * u = (z - u) + (1 - H) * u := by ring
    rwa [he]

end TransverseFiber
```
