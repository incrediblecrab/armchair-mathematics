```lean
noncomputable section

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

theorem windowFactor_zero_at (a m j : ℕ) (hl : a ≤ j) (hr : j < a + m) :
    windowFactor a m j = 0 := by
  by_contra hn
  unfold windowFactor at hn
  have h := Finset.prod_ne_zero_iff.mp hn (j - a) (Finset.mem_range.mpr (by omega))
  have hij : a + (j - a) = j := by omega
  simp [hij] at h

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
    field_simp [h₁, h₂, h₃, h₄, h₅, hZ]
    ring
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

theorem windowResidual_orthog (e : ℕ → H)
    (he : ∀ r s : ℕ, inner ℂ (e r) (e s) = ((((r : ℝ) + s + 1)⁻¹ : ℝ) : ℂ))
    (a m j s : ℕ) (hj : j ∈ Set.Ico a (a + m)) :
    inner ℂ (e j) (windowResidual e a m s) = 0 := by
  rw [windowResidual_entry e he, windowGram, windowFactor_zero_at a m j hj.1 hj.2]
  simp

theorem windowResidual_sub_mem (e : ℕ → H) (a m s : ℕ) :
    e s - windowResidual e a m s ∈ Submodule.span ℂ (e '' Set.Ico a (a + m)) := by
  let K (n : ℕ) := Submodule.span ℂ (e '' Set.Ico a (a + n))
  change e s - windowResidual e a m s ∈ K m
  induction m generalizing s with
  | zero => simp [windowResidual]
  | succ m ih =>
    have hle : K m ≤ K (m + 1) := by
      apply Submodule.span_mono
      rintro _ ⟨j, ⟨hl, hr⟩, rfl⟩
      exact ⟨j, ⟨hl, by omega⟩, rfl⟩
    have hb0 : e (a + m) ∈ K (m + 1) := by
      apply Submodule.subset_span
      exact ⟨a + m, ⟨by omega, by omega⟩, rfl⟩
    have hb : windowResidual e a m (a + m) ∈ K (m + 1) := by
      simpa only [sub_sub_cancel] using (K (m + 1)).sub_mem hb0 (hle (ih (a + m)))
    let c : ℂ := ((windowGram a m (a + m) s / windowGram a m (a + m) (a + m) : ℝ) : ℂ)
    change e s - (windowResidual e a m s - c • windowResidual e a m (a + m)) ∈ K (m + 1)
    rw [show e s - (windowResidual e a m s - c • windowResidual e a m (a + m)) =
      (e s - windowResidual e a m s) + c • windowResidual e a m (a + m) by abel]
    exact (K (m + 1)).add_mem (hle (ih s)) ((K (m + 1)).smul_mem c hb)

def windowRise (x : ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (x + i)

theorem windowRise_succ (x : ℝ) (k : ℕ) :
    windowRise x (k + 1) = windowRise x k * (x + k) := Finset.prod_range_succ _ _

theorem windowRise_add (x : ℝ) (k m : ℕ) :
    windowRise x (k + m) = windowRise x k * windowRise (x + k) m := by
  induction m with
  | zero => simp [windowRise]
  | succ m ih =>
    rw [Nat.add_succ, windowRise_succ, windowRise_succ (x + k) m, ih]
    push_cast
    ring

theorem windowFactor_fixed_length (a m r : ℕ) (ha : r < a) :
    windowFactor a m r =
      ∏ i ∈ Finset.range (2*r+1),
        (((a : ℝ) - r + i) / (((a : ℝ) - r + m) + i)) := by
  let x : ℝ := (a : ℝ) - r
  let k := 2*r+1
  have hx : 0 < x := sub_pos.mpr (by exact_mod_cast ha)
  have hp (y : ℝ) (hy : 0 < y) (j : ℕ) : 0 < windowRise y j := by
    apply Finset.prod_pos
    intro i _
    positivity
  calc
    windowFactor a m r =
        ∏ i ∈ Finset.range m, (x + i) / ((x + (k : ℝ)) + i) := by
          apply Finset.prod_congr rfl
          intro i _
          dsimp [x, k]
          push_cast
          congr 1 <;> ring
    _ = windowRise x m / windowRise (x + k) m := by rw [Finset.prod_div_distrib]; rfl
    _ = windowRise x k / windowRise (x + m) k := by
      apply (div_eq_div_iff (hp _ (by positivity) _).ne' (hp _ (by positivity) _).ne').mpr
      rw [← windowRise_add, ← windowRise_add, Nat.add_comm m k]
    _ = _ := by rw [Finset.prod_div_distrib]; rfl

end
```
