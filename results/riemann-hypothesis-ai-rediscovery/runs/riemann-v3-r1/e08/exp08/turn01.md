```lean
noncomputable def mertensGram (α : ℝ) (j k : ℕ) : ℝ :=
  1 / (2 * ((j : ℝ) + k - α))

noncomputable def mertensElimFactor (α : ℝ) (p j : ℕ) : ℝ :=
  ((j : ℝ) - p) / ((j : ℝ) + p - α)

theorem mertensGram_update {α : ℝ} (hα : α < 1) {p j k : ℕ}
    (hp : 1 ≤ p) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    mertensGram α j k - mertensGram α j p * mertensGram α p k / mertensGram α p p =
      mertensElimFactor α p j * mertensElimFactor α p k * mertensGram α j k := by
  have hn {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
      (a : ℝ) + b - α ≠ 0 := by
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  unfold mertensGram mertensElimFactor
  rw [show (k : ℝ) + p - α = (p : ℝ) + k - α by ring]
  field_simp [hn hj hk, hn hj hp, hn hp hk, hn hp hp] <;> ring

theorem mertensGram_first_two_pivots :
    mertensGram (3/4) 1 1 = 2/5 ∧
    mertensGram (3/4) 2 2 -
      mertensGram (3/4) 2 1 * mertensGram (3/4) 1 2 / mertensGram (3/4) 1 1 =
      32/1053 := by
  norm_num [mertensGram]
```
