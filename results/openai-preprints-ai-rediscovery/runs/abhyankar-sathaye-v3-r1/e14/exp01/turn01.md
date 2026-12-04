```lean
private theorem modification_factor_of_power {A : Type*} [CommRing A] [IsDomain A]
    {a : A} (ha : Prime a) (d : ℕ) :
    ∀ x y : A, x * y = a ^ d → ∃ k : ℕ, ∃ u : A, IsUnit u ∧ x = a ^ k * u := by
  induction d with
  | zero =>
    intro x y h
    have hu : IsUnit (x * y) := by rw [h, pow_zero]; exact isUnit_one
    exact ⟨0, x, isUnit_of_mul_isUnit_left hu, by simp⟩
  | succ d ih =>
    intro x y h
    have hd : a ∣ x * y := ⟨a ^ d, h.trans (pow_succ' a d)⟩
    rcases ha.dvd_or_dvd hd with ⟨v, hv⟩ | ⟨v, hv⟩
    · have he : v * y = a ^ d := mul_left_cancel₀ ha.ne_zero (calc
        a * (v * y) = x * y := by rw [hv, mul_assoc]
        _ = a * a ^ d := h.trans (pow_succ' a d))
      obtain ⟨k, u, hu, hk⟩ := ih v y he
      exact ⟨k + 1, u, hu, by rw [hv, hk, pow_succ', mul_assoc]⟩
    · have he : x * v = a ^ d := mul_left_cancel₀ ha.ne_zero (calc
        a * (x * v) = x * y := by rw [hv]; ring
        _ = a * a ^ d := h.trans (pow_succ' a d))
      exact ih x v he

theorem modification_irreducible_after_clearing {A R : Type*}
    [CommRing A] [IsDomain A] [CommRing R] [IsDomain R]
    (j : A →+* R) (hj : Function.Injective j) {a : A} (ha : Prime a)
    (hnu : ¬ IsUnit (j a))
    (clear : ∀ r : R, ∃ m : ℕ, ∃ x : A, j a ^ m * r = j x) :
    Irreducible (j a) := by
  have hn : j a ≠ 0 := fun h => ha.ne_zero (hj (h.trans (map_zero j).symm))
  refine irreducible_iff.mpr ⟨hnu, ?_⟩
  intro p q hpq
  obtain ⟨m, x, hx⟩ := clear p
  obtain ⟨n, y, hy⟩ := clear q
  have hxy : x * y = a ^ (m + n + 1) := by
    apply hj
    rw [map_mul, map_pow, ← hx, ← hy]
    calc
      _ = j a ^ (m + n) * (p * q) := by rw [pow_add]; ring
      _ = _ := by rw [← hpq, pow_succ]
  obtain ⟨k, u, hu, hk⟩ := modification_factor_of_power ha _ x y hxy
  have he : j a ^ m * p = j a ^ k * j u := by rw [hx, hk, map_mul, map_pow]
  by_cases hkm : k ≤ m
  · have hc : j a ^ (m - k) * p = j u := by
      apply mul_left_cancel₀ (pow_ne_zero k hn)
      rwa [← mul_assoc, ← pow_add, show k + (m - k) = m by omega]
    have hunit : IsUnit (j a ^ (m - k) * p) := by rw [hc]; exact hu.map j
    exact Or.inl (isUnit_of_mul_isUnit_right hunit)
  · have hd : j a ∣ p := by
      refine ⟨j a ^ (k - m - 1) * j u, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero m hn)
      calc
        _ = j a ^ k * j u := he
        _ = j a ^ (m + 1 + (k - m - 1)) * j u :=
          congrArg (fun t : ℕ => j a ^ t * j u) (by omega)
        _ = _ := by rw [pow_add, pow_succ]; ring
    obtain ⟨v, hv⟩ := hd
    have hone : (1 : R) = v * q := mul_left_cancel₀ hn (calc
      j a * 1 = p * q := by simpa only [mul_one] using hpq
      _ = j a * (v * q) := by rw [hv, mul_assoc])
    have hunit : IsUnit (v * q) := by rw [← hone]; exact isUnit_one
    exact Or.inr (isUnit_of_mul_isUnit_right hunit)

theorem modification_clear_denominators {A R : Type*} [CommRing A] [CommRing R]
    (j : A →+* R) (z : R) (a b : A) (hab : j a * z = j b)
    (hs : Function.Surjective (Polynomial.eval₂RingHom j z)) :
    ∀ r : R, ∃ m : ℕ, ∃ x : A, j a ^ m * r = j x := by
  let E := Polynomial.eval₂RingHom j z
  intro r
  obtain ⟨p, hp⟩ := hs r
  change E p = r at hp
  subst r
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨m, x, hx⟩ := ihp
    obtain ⟨n, y, hy⟩ := ihq
    refine ⟨m + n, a ^ n * x + a ^ m * y, ?_⟩
    simp only [map_add, map_mul, map_pow, ← hx, ← hy, pow_add]
    ring
  | monomial n c =>
    refine ⟨n, c * b ^ n, ?_⟩
    change j a ^ n * Polynomial.eval₂ j z (Polynomial.monomial n c) = _
    rw [Polynomial.eval₂_monomial, map_mul, map_pow, ← hab, mul_pow]
    ring
```
