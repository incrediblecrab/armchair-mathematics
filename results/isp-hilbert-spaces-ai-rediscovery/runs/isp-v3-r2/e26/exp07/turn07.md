```lean
open scoped BigOperators

private theorem coherent_affine_pow_deriv (a b : ℂ) (n : ℕ) :
    HasDerivAt (fun z : ℂ => (a + z * b) ^ (n + 1))
      (((n + 1 : ℕ) : ℂ) * a ^ n * b) 0 := by
  simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const b).const_add a).fun_pow (n + 1))

private theorem coherent_lower_first_power
    {ι : Type*} [Fintype ι] (n : ℕ) (w A B : ι → ℂ) (h a b : ℂ)
    (H : ∀ s : ℂ, (∑ i, w i * (A i + s * B i) ^ (n + 1)) =
      h * (a + s * b) ^ (n + 1)) :
    (∑ i, w i * (A i ^ n * B i)) = h * (a ^ n * b) := by
  classical
  have hL : HasDerivAt (fun s : ℂ => ∑ i, w i * (A i + s * B i) ^ (n + 1))
      (∑ i, w i * (((n + 1 : ℕ) : ℂ) * A i ^ n * B i)) 0 :=
    HasDerivAt.fun_sum fun i _ =>
      (coherent_affine_pow_deriv (A i) (B i) n).const_mul (w i)
  have hR := (coherent_affine_pow_deriv a b n).const_mul h
  rw [show (fun s : ℂ => ∑ i, w i * (A i + s * B i) ^ (n + 1)) =
      (fun s : ℂ => h * (a + s * b) ^ (n + 1)) from funext H] at hL
  have hd := hL.unique hR
  apply mul_left_cancel₀ (show ((n + 1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
  rw [Finset.mul_sum]
  calc
    _ = ∑ i, w i * (((n + 1 : ℕ) : ℂ) * A i ^ n * B i) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := hd
    _ = _ := by ring

theorem coherent_design_mixed_rounding_entry
    {ι : Type*} [Fintype ι] (n : ℕ) (w A B C D : ι → ℂ) (h a b c d : ℂ)
    (H : ∀ s t : ℂ, (∑ i, w i * ((A i + s * B i) * (C i + t * D i)) ^ (n + 1 + 1)) =
      h * ((a + t * c) + s * (b + t * d)) ^ (n + 1 + 1)) :
    ((n + 1 + 1 : ℕ) : ℂ) *
        (∑ i, (w i * (A i ^ (n + 1) * B i)) * (C i ^ (n + 1) * D i)) =
      h * (((n + 1 : ℕ) : ℂ) * a ^ n * c * b + a ^ (n + 1) * d) := by
  classical
  have hfirst (t : ℂ) :
      (∑ i, (w i * (A i ^ (n + 1) * B i)) * (C i + t * D i) ^ (n + 1 + 1)) =
        h * ((a + t * c) ^ (n + 1) * (b + t * d)) := by
    have H' := coherent_lower_first_power (n + 1)
      (fun i => w i * (C i + t * D i) ^ (n + 1 + 1)) A B h (a + t * c) (b + t * d)
      (fun s => by simpa only [mul_pow, mul_assoc, mul_comm, mul_left_comm] using H s t)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using H'
  have hg : HasDerivAt (fun t : ℂ => b + t * d) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const d).const_add b)
  have hL : HasDerivAt
      (fun t : ℂ => ∑ i, (w i * (A i ^ (n + 1) * B i)) * (C i + t * D i) ^ (n + 1 + 1))
      (∑ i, (w i * (A i ^ (n + 1) * B i)) * (((n + 1 + 1 : ℕ) : ℂ) * C i ^ (n + 1) * D i)) 0 :=
    HasDerivAt.fun_sum fun i _ =>
      (coherent_affine_pow_deriv (C i) (D i) (n + 1)).const_mul _
  rw [funext hfirst] at hL
  have hd := hL.unique (((coherent_affine_pow_deriv a c n).mul hg).const_mul h)
  calc
    _ = ∑ i, (w i * (A i ^ (n + 1) * B i)) *
        (((n + 1 + 1 : ℕ) : ℂ) * C i ^ (n + 1) * D i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      simpa only [zero_mul, mul_zero, add_zero, zero_add, add_comm, mul_assoc, mul_comm,
        mul_left_comm] using hd

theorem coherent_rounding_on_power_dyads
    {ι Y : Type*} [Fintype ι] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (n d : ℕ) (w : ι → ℂ) (z : ι → Y)
    (hdesign : ∀ x y : Y,
      (∑ i, w i * (inner ℂ x (z i) * inner ℂ (z i) y) ^ (n + 1 + 1)) =
      (((n + 1 + 1 : ℕ) : ℂ) / ((n + 1 + d : ℕ) : ℂ)) * inner ℂ x y ^ (n + 1 + 1))
    (x y p q : Y) :
    ((n + 1 + d : ℕ) : ℂ) *
        (∑ i, (w i * (inner ℂ x (z i) ^ (n + 1) * inner ℂ p (z i))) *
          (inner ℂ (z i) y ^ (n + 1) * inner ℂ (z i) q)) =
      ((n + 1 : ℕ) : ℂ) * inner ℂ x y ^ n * inner ℂ x q * inner ℂ p y +
        inner ℂ x y ^ (n + 1) * inner ℂ p q := by
  let R : ℂ := ((n + 1 + 1 : ℕ) : ℂ)
  let Z : ℂ := ((n + 1 + d : ℕ) : ℂ)
  have hR : R ≠ 0 := by
    dsimp only [R]
    exact_mod_cast (show n + 1 + 1 ≠ 0 by omega)
  have hZ : Z ≠ 0 := by
    dsimp only [Z]
    exact_mod_cast (show n + 1 + d ≠ 0 by omega)
  have hleft (s : ℂ) (u : Y) :
      inner ℂ (x + star s • p) u = inner ℂ x u + s * inner ℂ p u := by
    rw [inner_add_left, inner_smul_left]
    change inner ℂ x u + star (star s) * inner ℂ p u = _
    rw [star_star]
  have hright (t : ℂ) (u : Y) :
      inner ℂ u (y + t • q) = inner ℂ u y + t * inner ℂ u q := by
    rw [inner_add_right, inner_smul_right]
  have he := coherent_design_mixed_rounding_entry n w
    (fun i => inner ℂ x (z i)) (fun i => inner ℂ p (z i))
    (fun i => inner ℂ (z i) y) (fun i => inner ℂ (z i) q)
    (R / Z) (inner ℂ x y) (inner ℂ p y) (inner ℂ x q) (inner ℂ p q)
    (fun s t => by
      have hh := hdesign (x + star s • p) (y + t • q)
      simp_rw [hleft, hright] at hh
      exact hh)
  let L := ∑ i, (w i * (inner ℂ x (z i) ^ (n + 1) * inner ℂ p (z i))) *
    (inner ℂ (z i) y ^ (n + 1) * inner ℂ (z i) q)
  let V := ((n + 1 : ℕ) : ℂ) * inner ℂ x y ^ n * inner ℂ x q * inner ℂ p y +
    inner ℂ x y ^ (n + 1) * inner ℂ p q
  change R * L = (R / Z) * V at he
  change Z * L = V
  apply mul_left_cancel₀ hR
  calc
    R * (Z * L) = Z * (R * L) := by ring
    _ = Z * ((R / Z) * V) := by rw [he]
    _ = R * V := by field_simp [hZ] <;> ring

theorem coherent_contraction_moment_bound
    {ι X Y : Type*} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (B : X →L[ℂ] Y) (hB : ‖B‖ ≤ 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (u : ι → X) (hu : ∀ i, ‖u i‖ ≤ 1)
    (r d : ℕ) (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q) :
    ((r : ℝ) * q + ∑ i, w i * ‖B (u i)‖ ^ 2) / ((r : ℝ) + d) ≤
      q + 1 / ((r : ℝ) + d) := by
  have hnoise : (∑ i, w i * ‖B (u i)‖ ^ 2) ≤ 1 := calc
    _ ≤ ∑ i, w i * 1 := by
      apply Finset.sum_le_sum
      intro i _
      have h := ((B.le_opNorm (u i)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hB)).trans (hu i)
      exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (B (u i))]) (hw i)
    _ = _ := by simpa using hs
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hZ : 0 < (r : ℝ) + d := add_pos_of_pos_of_nonneg (by exact_mod_cast hr) hd
  calc
    _ ≤ (((r : ℝ) + d) * q + 1) / ((r : ℝ) + d) :=
      div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hd hq]) hZ.le
    _ = _ := by field_simp [hZ.ne'] <;> ring
```
