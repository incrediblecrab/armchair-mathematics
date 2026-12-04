```lean
open Polynomial
open scoped BigOperators

private theorem marked_resolvent_norm {n R : Type*} [Fintype n] [CommRing R]
    (H : Matrix n n R) (hH : H.IsSymm) (z : n → R)
    (a b : Polynomial R) (u : n → Polynomial R)
    (hu : ∀ i, X * u i + ∑ j, C (H i j) * u j = b * C (z i))
    (hz : ∑ i, C (z i) * u i = a) :
    ∑ i, (u i)^2 = a * derivative b - b * derivative a := by
  classical
  let v (i : n) := derivative (u i)
  have dv (i : n) :
      u i + (X * v i + ∑ j, C (H i j) * v j) = derivative b * C (z i) := by
    simpa [v, derivative_mul, add_assoc, add_comm, add_left_comm, mul_comm] using
      congrArg (fun p : Polynomial R => derivative p) (hu i)
  have dz : ∑ i, C (z i) * v i = derivative a := by
    simpa [v, derivative_mul, mul_comm] using
      congrArg (fun p : Polynomial R => derivative p) hz
  have swap (f g : n → Polynomial R) :
      (∑ i, f i * (X * g i + ∑ j, C (H i j) * g j)) =
        ∑ i, g i * (X * f i + ∑ j, C (H i j) * f j) := by
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have hij : H j i = H i j := congrFun (congrFun hH i) j
      rw [hij]
      ring
  have leftEq : (∑ i, u i * (X * v i + ∑ j, C (H i j) * v j)) =
      (∑ i, C (z i) * u i) * derivative b - ∑ i, (u i)^2 := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination u i * dv i
  have rightEq : (∑ i, v i * (X * u i + ∑ j, C (H i j) * u j)) =
      b * derivative a := by
    rw [← dz, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hu i]
    ring
  have he := swap u v
  rw [leftEq, rightEq, hz] at he
  linear_combination -he

private theorem marked_resolvent_real_factors {n : Type*} [Fintype n]
    (L : List ℝ) (F : n → Polynomial ℝ) (G : Polynomial ℝ)
    (h : ∑ i, (F i)^2 =
      (L.map (fun r => (X - C r : Polynomial ℝ))).prod ^ 2 * G) :
    ∀ i, (L.map (fun r => (X - C r : Polynomial ℝ))).prod ∣ F i := by
  classical
  induction L generalizing F with
  | nil => simp
  | cons r L ih =>
    let U : Polynomial ℝ := X - C r
    let B := (L.map (fun t => (X - C t : Polynomial ℝ))).prod
    change ∑ i, (F i)^2 = (U * B)^2 * G at h
    let ev := Polynomial.evalRingHom r
    have hu : ev U = 0 := by simp [ev, U]
    have hz : ∑ i, (ev (F i))^2 = 0 := by
      simpa only [map_sum, map_mul, map_pow, hu, zero_mul, zero_pow (by decide : 2 ≠ 0)]
        using congrArg ev h
    have hd (i : n) : U ∣ F i := by
      have hle : (ev (F i))^2 ≤ ∑ j : n, (ev (F j))^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (ev (F j))) (Finset.mem_univ i)
      rw [hz] at hle
      have he : ev (F i) = 0 := by nlinarith
      exact Polynomial.dvd_iff_isRoot.mpr he
    choose Q hQ using hd
    have hU : U ≠ 0 := Polynomial.X_sub_C_ne_zero r
    have hcancel : ∑ i, (Q i)^2 = B^2 * G := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hU)
      simpa only [hQ, mul_pow, ← Finset.mul_sum, mul_assoc] using h
    intro i
    change U * B ∣ F i
    obtain ⟨q, hq⟩ := ih Q hcancel i
    exact ⟨q, by rw [hQ i, hq]; exact (mul_assoc _ _ _).symm⟩

/-- For a normalized symmetric pencil `X I + H` with a rank-one mark `z zᵀ`,
a common real-fibered determinant multiplier can be removed from the entire
resolvent numerator, not just from its marked scalar entry. The input equations
are the adjugate equations when `F = adj(X I + H) z` and `det(X I + H) = D b`. -/
theorem marked_rank_one_remove_multiplier {ι n : Type} [Fintype n]
    (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (H : Matrix n n (MvPolynomial ι ℝ)) (hH : H.IsSymm) (z : n → MvPolynomial ι ℝ)
    (D a b : Polynomial (MvPolynomial ι ℝ)) (hD : D.Monic)
    (hroots : ∀ x ∈ Set.univ.pi s, ∃ L : List ℝ,
      D.map (MvPolynomial.eval x) = (L.map (fun r => (X - C r : Polynomial ℝ))).prod)
    (F : n → Polynomial (MvPolynomial ι ℝ))
    (hF : ∀ i, X * F i + ∑ j, C (H i j) * F j = (D * b) * C (z i))
    (hz : ∑ i, C (z i) * F i = D * a) :
    ∃ Q : n → Polynomial (MvPolynomial ι ℝ),
      (∀ i, F i = D * Q i) ∧
      (∀ i, X * Q i + ∑ j, C (H i j) * Q j = b * C (z i)) ∧
      (∑ i, C (z i) * Q i = a) ∧
      ∑ i, (Q i)^2 = a * derivative b - b * derivative a := by
  classical
  let G := a * derivative b - b * derivative a
  have hnorm : ∑ i, (F i)^2 = D^2 * G := by
    calc
      _ = (D*a) * derivative (D*b) - (D*b) * derivative (D*a) :=
        marked_resolvent_norm H hH z (D*a) (D*b) F hF hz
      _ = _ := by simp only [G, derivative_mul]; ring
  have fiber (x : ι → ℝ) (hx : x ∈ Set.univ.pi s) (i : n) :
      D.map (MvPolynomial.eval x) ∣ (F i).map (MvPolynomial.eval x) := by
    obtain ⟨L, hL⟩ := hroots x hx
    let E := Polynomial.mapRingHom (MvPolynomial.eval x)
    have he : ∑ j, (E (F j))^2 = (E D)^2 * E G := by
      simpa only [map_sum, map_pow, map_mul] using congrArg E hnorm
    change ∑ j, ((F j).map (MvPolynomial.eval x))^2 =
      (D.map (MvPolynomial.eval x))^2 * G.map (MvPolynomial.eval x) at he
    rw [hL] at he ⊢
    exact marked_resolvent_real_factors L _ _ he i
  have hd (i : n) : D ∣ F i := by
    apply (Polynomial.modByMonic_eq_zero_iff_dvd hD).mp
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero]
    apply MvPolynomial.funext_set s hs
    intro x hx
    let f := MvPolynomial.eval x
    have hm : ((F i) %ₘ D).map f = (F i).map f %ₘ D.map f := by
      apply Polynomial.map_modByMonic
      assumption
    have he : ((F i) %ₘ D).map f = 0 :=
      hm.trans ((Polynomial.modByMonic_eq_zero_iff_dvd (hD.map f)).mpr (fiber x hx i))
    simpa [Polynomial.coeff_map, f] using
      congrArg (fun p : Polynomial ℝ => p.coeff k) he
  choose Q hQ using hd
  have hrow (i : n) : X * Q i + ∑ j, C (H i j) * Q j = b * C (z i) := by
    apply mul_left_cancel₀ hD.ne_zero
    calc
      D * (X * Q i + ∑ j, C (H i j) * Q j) =
          X * F i + ∑ j, C (H i j) * F j := by
        rw [mul_add, Finset.mul_sum, hQ i]
        apply congrArg₂ (· + ·)
        · ring
        · apply Finset.sum_congr rfl
          intro j _
          rw [hQ j]
          ring
      _ = (D*b) * C (z i) := hF i
      _ = _ := mul_assoc _ _ _
  have hmark : ∑ i, C (z i) * Q i = a := by
    apply mul_left_cancel₀ hD.ne_zero
    calc
      D * (∑ i, C (z i) * Q i) = ∑ i, C (z i) * F i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hQ i]
        ring
      _ = D*a := hz
  exact ⟨Q, hQ, hrow, hmark, marked_resolvent_norm H hH z a b Q hrow hmark⟩
```
