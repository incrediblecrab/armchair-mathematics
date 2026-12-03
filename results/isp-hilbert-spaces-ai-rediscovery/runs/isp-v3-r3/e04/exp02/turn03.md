```lean
section WindowMoments

def windowFactor (a m r : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m,
    (((a + i : ℕ) : ℝ) - r) / (((a + i : ℕ) : ℝ) + r + 1)

def windowGram (a m r s : ℕ) : ℝ :=
  windowFactor a m r * windowFactor a m s / ((r : ℝ) + s + 1)

theorem windowFactor_next_ne_zero (a m : ℕ) : windowFactor a m (a + m) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have h : ((a + i : ℕ) : ℝ) < ((a + m : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_lt_add_left (Finset.mem_range.mp hi) a
  exact div_ne_zero (sub_ne_zero.mpr h.ne) (by positivity)

theorem windowGram_schur (a m r s : ℕ) :
    windowGram a (m + 1) r s = windowGram a m r s -
      windowGram a m r (a + m) * windowGram a m (a + m) s /
        windowGram a m (a + m) (a + m) := by
  have step (r s b X Y Z : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hb : 0 ≤ b) (hZ : Z ≠ 0) :
      (X * ((b-r)/(b+r+1))) * (Y * ((b-s)/(b+s+1))) / (r+s+1) =
        X*Y/(r+s+1) - (X*Z/(r+b+1)) * (Z*Y/(b+s+1)) / (Z*Z/(b+b+1)) := by
    have h₁ : b+r+1 ≠ 0 := by linarith
    have h₂ : b+s+1 ≠ 0 := by linarith
    have h₃ : r+s+1 ≠ 0 := by linarith
    have h₄ : r+b+1 ≠ 0 := by linarith
    have h₅ : b+b+1 ≠ 0 := by linarith
    field_simp [h₁, h₂, h₃, h₄, h₅, hZ] <;> ring
  have hfactor (k : ℕ) : windowFactor a (m + 1) k =
      windowFactor a m k * ((((a + m : ℕ) : ℝ) - k) / (((a + m : ℕ) : ℝ) + k + 1)) := by
    unfold windowFactor
    rw [Finset.prod_range_succ]
  simp only [windowGram, hfactor]
  exact step _ _ _ _ _ _ (by positivity) (by positivity) (by positivity)
    (windowFactor_next_ne_zero a m)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def windowResidual (e : ℕ → H) (a : ℕ) : ℕ → ℕ → H
  | 0, r => e r
  | m + 1, r => windowResidual e a m r -
      ((windowGram a m (a + m) r / windowGram a m (a + m) (a + m) : ℝ) : ℂ) •
        windowResidual e a m (a + m)

theorem windowResidual_entry (e : ℕ → H)
    (he : ∀ r s : ℕ, inner ℂ (e r) (e s) = ((((r : ℝ) + s + 1)⁻¹ : ℝ) : ℂ))
    (a m r s : ℕ) :
    inner ℂ (e r) (windowResidual e a m s) = (windowGram a m r s : ℂ) := by
  induction m generalizing r s with
  | zero =>
    simpa [windowResidual, windowGram, windowFactor, one_div] using he r s
  | succ m ih =>
    rw [windowGram_schur a m r s]
    simp only [windowResidual, inner_sub_right, inner_smul_right, ih,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div]
    ring

end WindowMoments
```
