```lean
open Matrix Polynomial

theorem graph_factor_dvd_kernel_block_det {ι : Type} {r k : ℕ}
    (a b : MvPolynomial ι ℝ) (hab : IsRelPrime a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (U : Matrix (Fin r) (Fin r) (MvPolynomial ι ℝ))
    (V : Matrix (Fin r) (Fin k) (MvPolynomial ι ℝ))
    (T : Matrix (Fin k) (Fin r) (MvPolynomial ι ℝ))
    (W : Matrix (Fin k) (Fin k) (MvPolynomial ι ℝ))
    (hd : Polynomial.C a * Polynomial.X + Polynomial.C b ∣
      (Matrix.fromBlocks
        (Matrix.diagonal (fun _ : Fin r => (Polynomial.X : Polynomial (MvPolynomial ι ℝ))) +
          U.map Polynomial.C)
        (V.map Polynomial.C) (T.map Polynomial.C) (W.map Polynomial.C)).det) :
    a ∣ W.det := by
  classical
  let R := MvPolynomial ι ℝ
  let K := FractionRing R
  let f : R →+* K := algebraMap R K
  have hf {c : R} (hc : c ≠ 0) : f c ≠ 0 := by
    intro h
    apply hc
    apply IsFractionRing.injective R K
    change f c = f 0
    simpa only [map_zero] using h
  have hfa := hf ha
  have hfb := hf hb
  let t := -(f b) / f a
  let s := -(f a) / f b
  have hst : s * t = 1 := by
    dsimp only [s, t]
    field_simp [hfa, hfb] <;> ring
  let E (z : K) := Polynomial.eval₂RingHom f z
  let L := Matrix.fromBlocks
    (Matrix.diagonal (fun _ : Fin r => (Polynomial.X : Polynomial R)) + U.map Polynomial.C)
    (V.map Polynomial.C) (T.map Polynomial.C) (W.map Polynomial.C)
  change Polynomial.C a * Polynomial.X + Polynomial.C b ∣ L.det at hd
  have hroot : E t (Polynomial.C a * Polynomial.X + Polynomial.C b) = 0 := by
    simp [E, t] <;> field_simp [hfa] <;> ring
  have hsing : (L.map (E t)).det = 0 := by
    calc
      (L.map (E t)).det = E t L.det := ((E t).map_det L).symm
      _ = 0 := by
        obtain ⟨q, hq⟩ := hd
        rw [hq, map_mul, hroot, zero_mul]

  -- Reverse the parameter, clearing its denominator only in the first block of rows.
  let J := Matrix.fromBlocks
    ((1 : Matrix (Fin r) (Fin r) (Polynomial R)) +
      (Polynomial.X : Polynomial R) • U.map Polynomial.C)
    ((Polynomial.X : Polynomial R) • V.map Polynomial.C)
    (T.map Polynomial.C) (W.map Polynomial.C)
  let d : Fin r ⊕ Fin k → K := Sum.elim (fun _ => s) (fun _ => 1)
  have heq : J.map (E s) = Matrix.diagonal d * L.map (E t) := by
    apply Matrix.ext
    intro i j
    first | rw [Matrix.diagonal_mul] | rw [Matrix.diagonal_mul_apply]
    rcases i with i | i <;> rcases j with j | j
    · by_cases h : i = j
      · subst j
        simp [J, L, E, d, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.add_apply, mul_add, hst]
      · simp [J, L, E, d, Matrix.diagonal, Matrix.one_apply, h, Ne.symm h,
          Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
    · simp [J, L, E, d, Matrix.smul_apply, smul_eq_mul]
    · simp [J, L, E, d]
    · simp [J, L, E, d]
  have hrevroot : J.det.eval₂ f (-(f a) / f b) = 0 := by
    change E s J.det = 0
    calc
      E s J.det = (J.map (E s)).det := (E s).map_det J
      _ = 0 := by rw [heq, Matrix.det_mul, hsing, mul_zero]
  have hrev : Polynomial.C b * Polynomial.X + Polynomial.C a ∣ J.det := by
    apply (graph_linear_primitive hab.symm).dvd_of_fraction_map_dvd_fraction_map (K := K)
    exact graph_map_dvd b a J.det f hfb hrevroot

  let ev := Polynomial.evalRingHom (0 : R)
  have hzero : J.map ev =
      Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) R) (0 : Matrix (Fin r) (Fin k) R) T W := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · by_cases h : i = j <;>
        simp [J, ev, Matrix.one_apply, h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    · simp [J, ev, Matrix.smul_apply, smul_eq_mul]
    · simp [J, ev]
    · simp [J, ev]
  have hconst : ev J.det = W.det := by
    calc
      ev J.det = (J.map ev).det := ev.map_det J
      _ = W.det := by
        rw [hzero]
        simp [Matrix.det_fromBlocks_zero₁₂]
  have h := map_dvd ev hrev
  rw [hconst] at h
  simpa [ev] using h
```
