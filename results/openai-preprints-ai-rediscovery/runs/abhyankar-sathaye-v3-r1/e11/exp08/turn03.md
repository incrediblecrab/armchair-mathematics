```lean
open scoped Polynomial

theorem deck_difference_principal {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (g : A →ₐ[k] A) (W : Set A) (h : A)
    (hfix : ∀ a ∈ W, g a = a) (hgen : Algebra.adjoin k (insert h W) = ⊤) :
    Ideal.span (Set.range fun a => g a - a) = Ideal.span {g h - h} := by
  let I := Ideal.span {g h - h}
  let q := Ideal.Quotient.mkₐ k I
  have eqmod (a : A) (ha : a ∈ Algebra.adjoin k (insert h W)) : q (g a) = q a := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
      · rw [hfix a ha]
    | algebraMap c => rw [g.commutes]
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | mul a b _ _ ha hb => simp only [map_mul, ha, hb]
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨a, rfl⟩
    exact Ideal.Quotient.eq.mp (eqmod a (by rw [hgen]; trivial))
  · rintro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact Ideal.subset_span ⟨h, rfl⟩

private theorem deck_rotation_coeff {B : Type*} [CommRing B]
    (a : B) (p : B[X]) (i : ℕ) :
    ((Polynomial.aeval (Polynomial.C a * Polynomial.X : B[X])) p).coeff i =
      p.coeff i * a ^ i := by
  let g : B[X] →ₐ[B] B[X] := Polynomial.aeval (Polynomial.C a * Polynomial.X : B[X])
  have gC (b : B) : g (Polynomial.C b) = Polynomial.C b := g.commutes b
  have gX : g Polynomial.X = Polynomial.C a * Polynomial.X := Polynomial.aeval_X _
  change (g p).coeff i = _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq, add_mul]
  | monomial n b =>
    have e : g (Polynomial.monomial n b) = Polynomial.monomial n (b * a ^ n) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, gC, map_pow, gX, mul_pow,
        ← map_pow (Polynomial.C : B →+* B[X]), ← mul_assoc, ← map_mul,
        Polynomial.C_mul_X_pow_eq_monomial]
    rw [e]
    by_cases hi : n = i
    · subst i
      simp
    · simp [Polynomial.coeff_monomial, hi, Ne.symm hi]

private theorem deck_collect_powers {B : Type*} [CommRing B]
    (m : ℕ) (p : B[X]) (hz : ∀ i, ¬ m ∣ i → p.coeff i = 0) :
    ∃ H : B[X], Polynomial.aeval (Polynomial.X ^ m : B[X]) H = p := by
  classical
  let f : B[X] →ₐ[B] B[X] := Polynomial.aeval (Polynomial.X ^ m : B[X])
  have fC (b : B) : f (Polynomial.C b) = Polynomial.C b := f.commutes b
  have fX : f Polynomial.X = Polynomial.X ^ m := Polynomial.aeval_X _
  have terms (i : ℕ) : ∃ v : B[X], f v = Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    by_cases hi : m ∣ i
    · obtain ⟨j, rfl⟩ := hi
      refine ⟨Polynomial.C (p.coeff (m * j)) * Polynomial.X ^ j, ?_⟩
      rw [map_mul, fC, map_pow, fX, pow_mul]
    · exact ⟨0, by simp only [hz i hi, map_zero, zero_mul]⟩
  choose v hv using terms
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), v i, ?_⟩
  change f _ = p
  simpa only [map_sum, hv] using p.as_sum_range_C_mul_X_pow.symm

theorem cyclic_power_basis_rigidity {B : Type*} [CommRing B] [IsDomain B]
    (m : ℕ) (ζ : B) (hζ : IsPrimitiveRoot ζ m) (hsep : IsUnit (ζ - 1))
    (h : B[X])
    (hgen : Algebra.adjoin B ({h, Polynomial.X ^ m} : Set B[X]) = ⊤) :
    ∃ (c : B) (H : B[X]), IsUnit c ∧
      h = Polynomial.C c * Polynomial.X + Polynomial.aeval (Polynomial.X ^ m : B[X]) H := by
  classical
  let g : B[X] →ₐ[B] B[X] := Polynomial.aeval (Polynomial.C ζ * Polynomial.X : B[X])
  have gX : g Polynomial.X = Polynomial.C ζ * Polynomial.X := Polynomial.aeval_X _
  have gXm : g (Polynomial.X ^ m) = Polynomial.X ^ m := by
    rw [map_pow, gX, mul_pow, ← map_pow (Polynomial.C : B →+* B[X]), hζ.pow_eq_one,
      map_one, one_mul]
  have hid := deck_difference_principal g {Polynomial.X ^ m} h
    (by rintro _ ⟨⟩; exact gXm) hgen
  have mem : g Polynomial.X - Polynomial.X ∈ Ideal.span {g h - h} := by
    rw [← hid]
    exact Ideal.subset_span ⟨Polynomial.X, rfl⟩
  have hdiv : g h - h ∣ Polynomial.C (ζ - 1) * Polynomial.X := by
    simpa only [map_sub, map_one, sub_mul, one_mul, gX] using Ideal.mem_span_singleton.mp mem
  obtain ⟨u, hu⟩ : (Polynomial.C (ζ - 1) : B[X]) ∣ 1 := (hsep.map Polynomial.C).dvd
  obtain ⟨v, hv⟩ := hdiv
  have hback : Polynomial.X = (g h - h) * (v * u) := calc
    Polynomial.X = 1 * Polynomial.X := (one_mul _).symm
    _ = (Polynomial.C (ζ - 1) * Polynomial.X) * u := by rw [hu]; ring
    _ = _ := by rw [hv, mul_assoc]
  have hfront : Polynomial.X ∣ g h - h := by
    apply Polynomial.X_dvd_iff.mpr
    change (Polynomial.aeval (Polynomial.C ζ * Polynomial.X : B[X]) h - h).coeff 0 = 0
    rw [Polynomial.coeff_sub, deck_rotation_coeff]
    simp
  obtain ⟨d, hd⟩ := hfront
  have hunit : IsUnit d := by
    have e : d * (v * u) = 1 := by
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := B))
      calc
        Polynomial.X * (d * (v * u)) = Polynomial.X := by
          rw [← mul_assoc, ← hd, ← hback]
        _ = Polynomial.X * 1 := (mul_one _).symm
    exact isUnit_of_mul_isUnit_left (e.symm ▸ isUnit_one)
  obtain ⟨a, ha, hCa⟩ := Polynomial.isUnit_iff.mp hunit
  have diff : g h - h = Polynomial.monomial 1 a := by
    rw [hd, ← hCa, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one, mul_comm]
  have coef (i : ℕ) : h.coeff i * (ζ ^ i - 1) = (Polynomial.monomial 1 a).coeff i := by
    have he := congrArg (fun p : B[X] => p.coeff i) diff
    change (Polynomial.aeval (Polynomial.C ζ * Polynomial.X : B[X]) h - h).coeff i = _ at he
    simpa only [Polynomial.coeff_sub, deck_rotation_coeff, mul_sub, mul_one] using he
  have hc : IsUnit (h.coeff 1) := by
    have he : h.coeff 1 * (ζ ^ 1 - 1) = a := by simpa using coef 1
    exact isUnit_of_mul_isUnit_left (he.symm ▸ ha)
  obtain ⟨H, hH⟩ := deck_collect_powers m (h - Polynomial.monomial 1 (h.coeff 1)) (by
    intro i hi
    by_cases he : 1 = i
    · subst i
      simp
    · have eq0 : h.coeff i * (ζ ^ i - 1) = 0 := by
        simpa [Polynomial.coeff_monomial, he, Ne.symm he] using coef i
      have hh := (mul_eq_zero.mp eq0).resolve_right
        (sub_ne_zero.mpr (fun e => hi ((hζ.pow_eq_one_iff_dvd i).mp e)))
      simp [Polynomial.coeff_monomial, he, Ne.symm he, hh])
  refine ⟨h.coeff 1, H, hc, ?_⟩
  rw [hH, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
  abel

theorem complex_cyclic_power_basis {m : ℕ} (hm : 1 < m) (h : (ℂ[X])[X])
    (hgen : Algebra.adjoin ℂ[X] ({h, Polynomial.X ^ m} : Set ((ℂ[X])[X])) = ⊤) :
    ∃ (c : ℂ) (H : (ℂ[X])[X]), c ≠ 0 ∧
      h = Polynomial.C (Polynomial.C c) * Polynomial.X +
        Polynomial.aeval (Polynomial.X ^ m : (ℂ[X])[X]) H := by
  let z := Complex.exp (2 * ↑Real.pi * Complex.I / ↑m)
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m (by omega)
  have hn : z ≠ 1 := by
    intro he
    have hd := (hz.pow_eq_one_iff_dvd 1).mp (by simp [he])
    have := Nat.le_of_dvd Nat.zero_lt_one hd
    omega
  have hC : IsPrimitiveRoot (Polynomial.C z : ℂ[X]) m := by
    constructor
    · rw [← map_pow, hz.pow_eq_one, map_one]
    · intro l hl
      apply (hz.pow_eq_one_iff_dvd l).mp
      apply Polynomial.C_injective (R := ℂ)
      simpa only [map_pow, map_one] using hl
  have hu : IsUnit ((Polynomial.C z : ℂ[X]) - 1) := by
    simpa only [map_sub, map_one] using
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map (Polynomial.C : ℂ →+* ℂ[X])
  obtain ⟨c, H, hc, he⟩ := cyclic_power_basis_rigidity m _ hC hu h hgen
  obtain ⟨a, ha, rfl⟩ := Polynomial.isUnit_iff.mp hc
  exact ⟨a, H, isUnit_iff_ne_zero.mp ha, he⟩
```
