```lean
noncomputable def lrLin {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ j, a j * cubeCoord x j

noncomputable def lrBilin {n : ℕ} (M : Fin n → Fin n → ℝ) (x y : Cube n) : ℝ :=
  lrLin (fun j => lrLin (M j) y) x

noncomputable def lrQuadratic {n : ℕ} (M : Fin n → Fin n → ℝ)
    (b : Fin n → ℝ) (c : ℝ) (x : Cube n) : ℝ :=
  lrBilin M x x / 2 + lrLin b x + c

theorem lr_coord_sub {n : ℕ} (i j : Fin n) (x : Cube n) :
    cubeCoord x j - cubeCoord (flipAt i x) j =
      if j = i then 2 * cubeCoord x i else 0 := by
  by_cases h : j = i
  · subst j
    cases hx : x i <;> norm_num [cubeCoord, flipAt, hx]
  · simp [cubeCoord, flipAt, h]

theorem lrLin_flip {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (x : Cube n) :
    lrLin a x - lrLin a (flipAt i x) = 2 * cubeCoord x i * a i := by
  simp only [lrLin, ← Finset.sum_sub_distrib, ← mul_sub, lr_coord_sub]
  simp [mul_ite] <;> ring

theorem lrBilin_comm {n : ℕ} (M : Fin n → Fin n → ℝ)
    (hs : ∀ i j, M i j = M j i) (x y : Cube n) :
    lrBilin M x y = lrBilin M y x := by
  simp only [lrBilin, lrLin, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j i]
  ring

theorem lrQuadratic_flux_data {n : ℕ} (M : Fin n → Fin n → ℝ)
    (hs : ∀ i j, M i j = M j i) (b : Fin n → ℝ) (c : ℝ) :
    (∀ i x, lrQuadratic M b c x - lrQuadratic M b c (flipAt i x) =
      2 * cubeCoord x i * (lrLin (M i) x + b i - M i i * cubeCoord x i)) ∧
    (∀ i x, lrLin (M i) (flipAt i x) + b i =
      lrLin (M i) x + b i - 2 * M i i * cubeCoord x i) := by
  constructor
  · intro i x
    have ha := lrLin_flip (fun j => lrLin (M j) x) i x
    change lrBilin M x x - lrBilin M (flipAt i x) x =
      2 * cubeCoord x i * lrLin (M i) x at ha
    rw [lrBilin_comm M hs (flipAt i x) x] at ha
    have hb := lrLin_flip (fun j => lrLin (M j) (flipAt i x)) i x
    change lrBilin M x (flipAt i x) - lrBilin M (flipAt i x) (flipAt i x) =
      2 * cubeCoord x i * lrLin (M i) (flipAt i x) at hb
    unfold lrQuadratic
    linear_combination ha / 2 + hb / 2 + lrLin_flip b i x -
      cubeCoord x i * lrLin_flip (M i) i x
  · intro i x
    linear_combination -(lrLin_flip (M i) i x)

theorem lr_no_shatter_of_affine_relation {ι α : Type*} [Fintype ι]
    (g : ι → α → ℝ) (z : ι → ℝ) (c : ℝ)
    (hz : ∃ i, z i ≠ 0) (hc : ∀ t, ∑ i, z i * g i t = c) :
    ¬ (∀ w : ι → Bool, ∃ t, ∀ i, (0 ≤ g i t ↔ w i = true)) := by
  classical
  intro hall
  obtain ⟨tp, hp⟩ := hall (fun i => decide (0 ≤ z i))
  obtain ⟨tm, hm⟩ := hall (fun i => decide (z i < 0))
  simp only [decide_eq_true_eq] at hp hm
  have strict (i : ι) (hi : z i ≠ 0) : z i * g i tm < z i * g i tp := by
    rcases lt_or_gt_of_ne hi with hn | hpz
    · have htp : g i tp < 0 := lt_of_not_ge fun h => hn.not_ge ((hp i).mp h)
      exact mul_lt_mul_of_neg_left (htp.trans_le ((hm i).mpr hn)) hn
    · have htm : g i tm < 0 := lt_of_not_ge fun h => hpz.le.not_gt ((hm i).mp h)
      exact mul_lt_mul_of_pos_left (htm.trans_le ((hp i).mpr hpz.le)) hpz
  have weak (i : ι) : z i * g i tm ≤ z i * g i tp := by
    by_cases h : z i = 0
    · simp [h]
    · exact (strict i h).le
  obtain ⟨i, hi⟩ := hz
  have hlt : (∑ j, z j * g j tm) < ∑ j, z j * g j tp :=
    Finset.sum_lt_sum (fun j _ => weak j) ⟨i, Finset.mem_univ i, strict i hi⟩
  rw [hc tm, hc tp] at hlt
  exact lt_irrefl _ hlt
```
