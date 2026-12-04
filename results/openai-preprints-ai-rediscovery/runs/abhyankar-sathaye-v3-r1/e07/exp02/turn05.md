```lean
open scoped Polynomial

theorem exchange_additive_shear_fixes_divisor {R : Type*} [CommRing R] [IsDomain R]
    (δ : R →+* R[X]) (hzero : ∀ r : R, (δ r).coeff 0 = r)
    (hadd : ∀ (r : R) (i j : ℕ), (δ ((δ r).coeff i)).coeff j =
      (i + j).choose i • (δ r).coeff (i + j))
    (p a : R) (hmove : δ p ≠ Polynomial.C p)
    (hd : Polynomial.C a ∣ δ p - Polynomial.C p) :
    δ a = Polynomial.C a := by
  let n := (δ p).natDegree
  let c := (δ p).coeff n
  have hn : n ≠ 0 := by
    intro h
    exact hmove ((Polynomial.eq_C_of_natDegree_eq_zero (p := δ p) h).trans
      (congrArg Polynomial.C (hzero p)))
  have hp : δ p ≠ 0 := by
    intro h
    exact hn (by simp [n, h])
  have hc : c ≠ 0 := by
    change (δ p).leadingCoeff ≠ 0
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  have htop : δ c = Polynomial.C c := by
    apply Polynomial.ext
    intro j
    cases j with
    | zero => simpa using hzero c
    | succ j =>
      have hz : (δ p).coeff (n + (j + 1)) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by change n < n + (j + 1); omega)
      calc
        (δ c).coeff (j + 1) =
            (n + (j + 1)).choose n • (δ p).coeff (n + (j + 1)) := hadd p n (j + 1)
        _ = 0 := by rw [hz, smul_zero]
        _ = (Polynomial.C c).coeff (j + 1) := by simp
  have hac : a ∣ c := by
    simpa [c, Polynomial.coeff_C, hn, Ne.symm hn] using
      (Polynomial.C_dvd_iff_dvd_coeff.mp hd n)
  have hd' : δ a ∣ Polynomial.C c := by
    rw [← htop]
    obtain ⟨b, hb⟩ := hac
    exact ⟨δ b, by rw [hb, map_mul]⟩
  have hdeg : (δ a).natDegree ≤ 0 := by
    simpa only [Polynomial.natDegree_C] using
      Polynomial.natDegree_le_of_dvd hd' (show Polynomial.C c ≠ (0 : R[X]) by simpa using hc)
  exact (Polynomial.eq_C_of_natDegree_eq_zero (p := δ a) (Nat.eq_zero_of_le_zero hdeg)).trans
    (congrArg Polynomial.C (hzero a))
```
