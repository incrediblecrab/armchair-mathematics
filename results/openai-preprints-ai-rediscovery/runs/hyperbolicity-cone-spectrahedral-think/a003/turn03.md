```lean
theorem graph_denominator_dvd_complementary_det {ι : Type} {m n : ℕ}
    (a b : MvPolynomial ι ℝ) (ha : a ≠ 0) (hab : IsRelPrime a b)
    (U : Matrix (Fin m) (Fin m) (MvPolynomial ι ℝ))
    (V : Matrix (Fin m) (Fin n) (MvPolynomial ι ℝ))
    (T : Matrix (Fin n) (Fin m) (MvPolynomial ι ℝ))
    (W : Matrix (Fin n) (Fin n) (MvPolynomial ι ℝ))
    (hd : Polynomial.C a * Polynomial.X + Polynomial.C b ∣
      (Matrix.fromBlocks
        ((Polynomial.X : Polynomial (MvPolynomial ι ℝ)) •
          (1 : Matrix (Fin m) (Fin m) (Polynomial (MvPolynomial ι ℝ))) +
          U.map Polynomial.C)
        (V.map Polynomial.C) (T.map Polynomial.C) (W.map Polynomial.C)).det) :
    a ∣ W.det := by
  classical
  by_cases hb : b = 0
  · have hu : IsUnit a := hab (dvd_refl a) (by rw [hb]; exact dvd_zero _)
    exact (isUnit_iff_dvd_one.mp hu).trans (one_dvd _)
  let R := MvPolynomial ι ℝ
  let K := FractionRing R
  let f := algebraMap R K
  have hf {r : R} (hr : r ≠ 0) : f r ≠ 0 := by
    intro h
    apply hr
    apply IsFractionRing.injective R K
    change f r = f 0
    simpa only [map_zero] using h
  let z : K := -(f b) / f a
  let y : K := -(f a) / f b
  have hyz : y * z = 1 := by
    change (-(f a) / f b) * (-(f b) / f a) = 1
    rw [div_mul_div_comm, neg_mul_neg, mul_comm (f b) (f a),
      div_self (mul_ne_zero (hf ha) (hf hb))]
  let g (t : K) : Polynomial R →+* K := Polynomial.eval₂RingHom f t
  have gC (t : K) (r : R) : g t (Polynomial.C r) = f r := by simp [g]
  have gX (t : K) : g t Polynomial.X = t := by simp [g]
  let L : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) (Polynomial R) :=
    Matrix.fromBlocks
      ((Polynomial.X : Polynomial R) • (1 : Matrix (Fin m) (Fin m) (Polynomial R)) +
        U.map Polynomial.C)
      (V.map Polynomial.C) (T.map Polynomial.C) (W.map Polynomial.C)
  change Polynomial.C a * Polynomial.X + Polynomial.C b ∣ L.det at hd
  have hroot : g z L.det = 0 := by
    have hlin : g z (Polynomial.C a * Polynomial.X + Polynomial.C b) = 0 := by
      simp only [map_add, map_mul, gC, gX, z, div_eq_mul_inv]
      rw [mul_left_comm (f a) (-(f b)) ((f a)⁻¹), mul_inv_cancel₀ (hf ha),
        mul_one, neg_add_cancel]
    have h := map_dvd (g z) hd
    rw [hlin] at h
    simpa using h
  let H : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) (Polynomial R) :=
    Matrix.fromBlocks
      ((1 : Matrix (Fin m) (Fin m) (Polynomial R)) +
        (Polynomial.X : Polynomial R) • U.map Polynomial.C)
      ((Polynomial.X : Polynomial R) • V.map Polynomial.C)
      (T.map Polynomial.C) (W.map Polynomial.C)
  have hscale : H.map (g y) =
      Matrix.diagonal (Sum.elim (fun _ : Fin m => y) (fun _ : Fin n => (1 : K))) *
        L.map (g z) := by
    apply Matrix.ext
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        by_cases hij : i = j <;>
          simp [H, L, Matrix.diagonal_mul, Matrix.map_apply, Matrix.fromBlocks,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hij, gC, gX, mul_add, hyz] <;>
          exact mul_comm _ _
      | inr j =>
        simp [H, L, Matrix.diagonal_mul, Matrix.map_apply, Matrix.fromBlocks,
          Matrix.smul_apply, smul_eq_mul, gC, gX]
        exact mul_comm _ _
    | inr i =>
      cases j <;>
        simp [H, L, Matrix.diagonal_mul, Matrix.map_apply, Matrix.fromBlocks, gC]
  have dm {S S' j : Type} [CommRing S] [CommRing S'] [Fintype j] [DecidableEq j]
      (v : S →+* S') (B : Matrix j j S) : v B.det = (B.map v).det := by
    exact v.map_det B
  have hHroot : H.det.eval₂ f y = 0 := by
    change g y H.det = 0
    rw [dm (g y) H, hscale, Matrix.det_mul, ← dm (g z) L, hroot, mul_zero]
  have hrev : Polynomial.C b * Polynomial.X + Polynomial.C a ∣ H.det := by
    apply (graph_linear_primitive hab.symm).dvd_of_fraction_map_dvd_fraction_map (K := K)
    exact graph_map_dvd b a H.det f (hf hb) hHroot
  let ev : Polynomial R →+* R := Polynomial.evalRingHom 0
  have evC (r : R) : ev (Polynomial.C r) = r := by simp [ev]
  have evX : ev Polynomial.X = 0 := by simp [ev]
  have hzero : H.map ev =
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin m) (Fin n) R) T W := by
    apply Matrix.ext
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        by_cases hij : i = j <;>
          simp [H, Matrix.map_apply, Matrix.fromBlocks, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, hij, evC, evX]
      | inr j =>
        simp [H, Matrix.map_apply, Matrix.fromBlocks, Matrix.smul_apply, smul_eq_mul, evC, evX]
    | inr i =>
      cases j <;> simp [H, Matrix.map_apply, Matrix.fromBlocks, evC]
  simpa only [map_add, map_mul, evC, evX, mul_zero, zero_add, dm ev H, hzero,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, mul_one] using map_dvd ev hrev
```
