```lean
private theorem core_gain {A x y : ℝ} (hA : 0 ≤ A) (hx : 2 * A ≤ x)
    (hy : 0 ≤ y) (hstep : 2 * x ^ 2 - 2 * A * x ≤ y ^ 2) :
    x + (x - 2 * A) / 3 ≤ y := by
  have hp := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + A by linarith)
  by_contra! h
  have hsq := mul_pos (sub_pos.mpr h)
    (show 0 < (x + (x - 2 * A) / 3) + y by linarith)
  nlinarith

private theorem core_slope {R : ℕ → ℝ} {A a b : ℝ} (hA : 0 ≤ A)
    (hR : ∀ n, 0 ≤ R n)
    (hstep : ∀ n, 2 * (R n) ^ 2 - 2 * A * R n ≤ (R (n+1)) ^ 2)
    (henv : ∀ n : ℕ, R n ≤ a + b * (n : ℝ))
    (j : ℕ) (hj : 2 * A ≤ R j) : (R j - 2 * A) / 3 ≤ b := by
  let d := (R j - 2 * A) / 3
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hg (n : ℕ) : R j + (n : ℝ) * d ≤ R (j+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd
      have hs := core_gain hA (show 2 * A ≤ R (j+n) by linarith)
        (hR _) (hstep (j+n))
      rw [Nat.cast_succ, Nat.add_succ]
      dsimp [d] at ih hn ⊢
      linarith
  change d ≤ b
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt ((a + b * (j : ℝ) - R j) / (d - b))
  have hbig := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  have hu := henv (j+n)
  rw [Nat.cast_add] at hu
  linarith [hg n]

private theorem core_threshold {R : ℕ → ℝ} {A a b : ℝ} (hA : 0 ≤ A)
    (hb : 0 ≤ b) (hR : ∀ n, 0 ≤ R n)
    (hstep : ∀ n, 2 * (R n) ^ 2 - 2 * A * R n ≤ (R (n+1)) ^ 2)
    (henv : ∀ n : ℕ, R n ≤ a + b * (n : ℝ)) :
    ∀ j, R j ≤ 2 * A := by
  have hcap (n : ℕ) : R n ≤ (2 * A + 3 * b) + 0 * (n : ℝ) := by
    by_cases hn : 2 * A ≤ R n
    · linarith [core_slope hA hR hstep henv n hn]
    · linarith
  intro j
  by_contra! hj
  linarith [core_slope hA hR hstep hcap j hj.le]

private theorem turnover_mvt {F D : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hF : ContinuousOn F (Icc a b))
    (hD : ∀ s ∈ Ioo a b, HasDerivAt F (D s) s) :
    ∃ s ∈ Ioo a b, F b - F a = D s * (b - a) := by
  have hd : DifferentiableOn ℝ F (Ioo a b) :=
    fun s hs => (hD s hs).differentiableAt.differentiableWithinAt
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope F hab hF hd
  rw [(hD s hs).deriv] at he
  exact ⟨s, hs, ((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm⟩

private theorem turnover_energy_step {E Y : ℝ → ℝ} {a b r R S D L : ℝ}
    (hab : a < b) (hr : 0 < r) (hR : 0 < R) (hD : 0 ≤ D)
    (ht : b - a ≤ L * r ^ 2 / R)
    (hE : ContinuousOn E (Icc a b))
    (hE' : ∀ s ∈ Ioo a b, HasDerivAt E (-2 * Y s) s)
    (hY : ∀ s ∈ Ioo a b, Y s ≤ D * R ^ 2 / r)
    (hstart : E a = r * R ^ 2) (hend : E b = (r / 2) * S ^ 2) :
    2 * R ^ 2 - 2 * (2 * D * L) * R ≤ S ^ 2 := by
  obtain ⟨s, hs, he⟩ := turnover_mvt hab hE hE'
  rw [hstart, hend] at he
  have hm : Y s * (b - a) ≤ D * L * R * r := calc
    Y s * (b - a) ≤ (D * R ^ 2 / r) * (b - a) :=
      mul_le_mul_of_nonneg_right (hY s hs) (sub_nonneg.mpr hab.le)
    _ ≤ (D * R ^ 2 / r) * (L * r ^ 2 / R) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = D * L * R * r := by field_simp <;> ring
  by_contra! h
  have hpos := mul_pos hr (sub_pos.mpr h)
  nlinarith only [he, hm, hpos]

private theorem turnover_circulation_step {G K : ℝ → ℝ} {a b r R L H B : ℝ}
    (hab : a < b) (hr : 0 < r) (hR : 0 < R) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (ht : b - a ≤ L * r ^ 2 / R)
    (hG : ContinuousOn G (Icc a b))
    (hG' : ∀ s ∈ Ioo a b, HasDerivAt G (K s) s)
    (hKelvin : ∀ s ∈ Ioo a b, |K s| ≤ (H * r) * (B * R / r ^ 3)) :
    |G b - G a| ≤ H * B * L := by
  obtain ⟨s, hs, he⟩ := turnover_mvt hab hG hG'
  calc
    |G b - G a| = |K s| * (b - a) := by
      rw [he, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    _ ≤ ((H * r) * (B * R / r ^ 3)) * (b - a) :=
      mul_le_mul_of_nonneg_right (hKelvin s hs) (sub_nonneg.mpr hab.le)
    _ ≤ ((H * r) * (B * R / r ^ 3)) * (L * r ^ 2 / R) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = H * B * L := by field_simp <;> ring

private theorem inherited_core_bound
    {t r R : ℕ → ℝ} {E Y G K : ℝ → ℝ} {D L H B c : ℝ}
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hH : 0 ≤ H) (hB : 0 ≤ B) (hc : 0 < c)
    (ht : ∀ j, t j < t (j+1)) (hr : ∀ j, 0 < r j) (hR : ∀ j, 0 < R j)
    (hhalf : ∀ j, r (j+1) = r j / 2)
    (hduration : ∀ j, t (j+1) - t j ≤ L * (r j)^2 / R j)
    (hendpoint : ∀ j, E (t j) = r j * (R j)^2)
    (hE : ∀ j, ContinuousOn E (Icc (t j) (t (j+1))))
    (hE' : ∀ j, ∀ s ∈ Ioo (t j) (t (j+1)), HasDerivAt E (-2 * Y s) s)
    (hY : ∀ j, ∀ s ∈ Ioo (t j) (t (j+1)), Y s ≤ D * (R j)^2 / r j)
    (hG : ∀ j, ContinuousOn G (Icc (t j) (t (j+1))))
    (hG' : ∀ j, ∀ s ∈ Ioo (t j) (t (j+1)), HasDerivAt G (K s) s)
    (hKelvin : ∀ j, ∀ s ∈ Ioo (t j) (t (j+1)),
      |K s| ≤ (H * r j) * (B * R j / (r j)^3))
    (hinherit : ∀ j, c * R j ≤ |G (t j)|) :
    ∀ j, R j ≤ 4 * D * L := by
  have he j : 2 * (R j)^2 - 2 * (2 * D * L) * R j ≤ (R (j+1))^2 :=
    turnover_energy_step (ht j) (hr j) (hR j) hD (hduration j)
      (hE j) (hE' j) (hY j) (hendpoint j) (by rw [hendpoint, hhalf])
  have hg j : |G (t (j+1)) - G (t j)| ≤ H * B * L :=
    turnover_circulation_step (ht j) (hr j) (hR j) hH hB (hduration j)
      (hG j) (hG' j) (hKelvin j)
  have hlin (j : ℕ) : |G (t j)| ≤ |G (t 0)| + (j : ℝ) * (H * B * L) := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        |G (t (j+1))| = |(G (t (j+1)) - G (t j)) + G (t j)| := by rw [sub_add_cancel]
        _ ≤ |G (t (j+1)) - G (t j)| + |G (t j)| := abs_add_le .. 
        _ ≤ H * B * L + (|G (t 0)| + (j : ℝ) * (H * B * L)) := add_le_add (hg j) ih
        _ = _ := by rw [Nat.cast_succ]; ring
  have henv (j : ℕ) : R j ≤ |G (t 0)| / c + (H * B * L / c) * (j : ℝ) := calc
    R j ≤ (|G (t 0)| + (j : ℝ) * (H * B * L)) / c :=
      (le_div_iff₀ hc).mpr (by linarith [hinherit j, hlin j])
    _ = _ := by ring
  intro j
  calc
    R j ≤ 2 * (2 * D * L) :=
      core_threshold (by positivity) (by positivity) (fun n => (hR n).le) he henv j
    _ = 4 * D * L := by ring
```
