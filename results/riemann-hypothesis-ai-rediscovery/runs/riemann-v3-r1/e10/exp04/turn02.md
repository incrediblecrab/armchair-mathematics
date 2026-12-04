```lean
noncomputable def dnRise (x : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, (x + (j : ℝ))

theorem dnRise_succ (x : ℝ) (m : ℕ) :
    dnRise x (m + 1) = dnRise x m * (x + m) := by
  exact Finset.prod_range_succ _ _

theorem dnRise_shift (x : ℝ) (m : ℕ) :
    x * dnRise (x + 1) m = dnRise x (m + 1) := by
  induction m with
  | zero => simp [dnRise]
  | succ m ih =>
    rw [dnRise_succ (x + 1) m, ← mul_assoc, ih, dnRise_succ x (m + 1)]
    push_cast
    ring

theorem dnRise_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : 0 < dnRise x m := by
  unfold dnRise
  exact Finset.prod_pos (fun j _ => add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg j))

noncomputable def dnDiff : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | m + 1, f => dnDiff m f - dnDiff m (fun k => f (k + 1))

theorem dnDiff_scale (m : ℕ) (u : ℝ) (f : ℕ → ℝ) :
    dnDiff m (fun k => u * f k) = u * dnDiff m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [dnDiff, ih, mul_sub]

theorem dnDiff_rising_ratio (m : ℕ) (A B : ℝ) (hB : 0 < B) :
    dnDiff m (fun k => dnRise A k / dnRise B k) =
      dnRise (B - A) m / dnRise B m := by
  induction m generalizing A B with
  | zero => simp [dnDiff, dnRise]
  | succ m ih =>
    have hB' : 0 < B + 1 := by linarith
    have hBm : 0 < B + (m : ℝ) := add_pos_of_pos_of_nonneg hB (Nat.cast_nonneg m)
    have hstep (k : ℕ) :
        dnRise A (k + 1) / dnRise B (k + 1) =
          (A / B) * (dnRise (A + 1) k / dnRise (B + 1) k) := by
      rw [← dnRise_shift A k, ← dnRise_shift B k, mul_div_mul_comm]
    simp only [dnDiff, hstep, dnDiff_scale]
    rw [ih A B hB, ih (A + 1) (B + 1) hB',
      show B + 1 - (A + 1) = B - A by ring]
    have hfirst : dnRise (B - A) m / dnRise B m =
        (dnRise (B - A) m * (B + m)) / dnRise B (m + 1) := by
      rw [dnRise_succ B m]
      field_simp [hBm.ne', (dnRise_pos hB m).ne']
    have hsecond : A / B * (dnRise (B - A) m / dnRise (B + 1) m) =
        (A * dnRise (B - A) m) / dnRise B (m + 1) := by
      rw [← dnRise_shift B m, mul_div_mul_comm]
    rw [hfirst, hsecond, ← sub_div, dnRise_succ (B - A) m]
    ring

noncomputable def dnJacobiMoment (β z : ℝ) (m : ℕ) : ℝ :=
  dnDiff m (fun k => dnRise (β + m + 1) k / dnRise (z + 1) k) / z

theorem dnJacobiMoment_eq (β z : ℝ) (hz : 0 < z) (m : ℕ) :
    dnJacobiMoment β z m =
      dnRise (z - β - m) m / dnRise z (m + 1) := by
  rw [dnJacobiMoment, dnDiff_rising_ratio m _ _ (by linarith),
    show z + 1 - (β + ↑m + 1) = z - β - m by ring, ← dnRise_shift z m]
  ring

theorem dnJacobiMoment_orthogonal {β : ℝ} (hβ : -1 < β) {j m : ℕ} (hj : j < m) :
    dnJacobiMoment β (β + j + 1) m = 0 := by
  rw [dnJacobiMoment_eq β _ (by linarith [Nat.cast_nonneg (α := ℝ) j])]
  have hidx : m - (j + 1) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have he : β + (j : ℝ) + 1 - β - (m : ℝ) + ((m - (j + 1) : ℕ) : ℝ) = 0 := by
    rw [Nat.cast_sub (by omega : j + 1 ≤ m)]
    push_cast
    ring
  have hzero : dnRise (β + (j : ℝ) + 1 - β - (m : ℝ)) m = 0 :=
    Finset.prod_eq_zero hidx he
  rw [hzero, zero_div]
```
