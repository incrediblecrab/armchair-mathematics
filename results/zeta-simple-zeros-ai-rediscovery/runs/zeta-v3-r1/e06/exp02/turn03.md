```lean
noncomputable def ordinatePhase (a x : ℝ) : ℂ :=
  Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I)

private theorem ordinatePhase_sub_arg (a x y : ℝ) :
    ordinatePhase a (x - y) =
      ordinatePhase a x * (starRingEnd ℂ) (ordinatePhase a y) := by
  unfold ordinatePhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private theorem ordinatePhase_sub_freq (a b x : ℝ) :
    ordinatePhase (a - b) x =
      ordinatePhase a x * (starRingEnd ℂ) (ordinatePhase b x) := by
  unfold ordinatePhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

noncomputable def ordinateFejer (L : ℕ) (τ x : ℝ) : ℝ :=
  ((L : ℝ) ^ 2)⁻¹ *
    Complex.normSq (∑ r : Fin L, ordinatePhase ((r.val : ℝ) * τ) x)

theorem ordinateFejer_nonneg (L : ℕ) (τ x : ℝ) : 0 ≤ ordinateFejer L τ x :=
  mul_nonneg (by positivity) (Complex.normSq_nonneg _)

theorem ordinateFejer_at_zero {L : ℕ} (hL : 0 < L) (τ : ℝ) :
    ordinateFejer L τ 0 = 1 := by
  have hn : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  simp [ordinateFejer, ordinatePhase, Complex.normSq_apply, pow_two, hn]

private theorem ordinate_four_sum_swap {ι α : Type*} [Fintype ι] [Fintype α]
    (p : ι → ι → α → α → ℂ) :
    (∑ i, ∑ j, ∑ r, ∑ s, p i j r s) = ∑ r, ∑ s, ∑ i, ∑ j, p i j r s := by
  calc
    _ = ∑ i, ∑ r, ∑ s, ∑ j, p i j r s := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm (f := fun j r => ∑ s, p i j r s)]
      exact Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
    _ = _ := by
      rw [Finset.sum_comm (f := fun i r => ∑ s, ∑ j, p i j r s)]
      exact Finset.sum_congr rfl (fun r _ => Finset.sum_comm)

theorem ordinate_gram_identity {ι α : Type*} [Fintype ι] [Fintype α] (A : α → ι → ℂ) :
    (∑ i, ∑ j, Complex.normSq (∑ r, A r i * (starRingEnd ℂ) (A r j))) =
      ∑ r, ∑ s, Complex.normSq (∑ i, A r i * (starRingEnd ℂ) (A s i)) := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.mul_conj, map_sum, map_mul]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [ordinate_four_sum_swap]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ordinateFejer_expansion {ι : Type*} [Fintype ι] (g : ι → ℝ) (L : ℕ) (τ : ℝ) :
    (∑ i, ∑ j, ordinateFejer L τ (g i - g j)) =
      ((L : ℝ) ^ 2)⁻¹ * ∑ r : Fin L, ∑ s : Fin L,
        Complex.normSq (∑ i, ordinatePhase (((r.val : ℝ) - (s.val : ℝ)) * τ) (g i)) := by
  unfold ordinateFejer
  simp_rw [← Finset.mul_sum]
  simp_rw [sub_mul, ordinatePhase_sub_freq, ordinatePhase_sub_arg]
  exact congrArg (fun u : ℝ => ((L : ℝ) ^ 2)⁻¹ * u)
    (ordinate_gram_identity (fun (r : Fin L) (i : ι) => ordinatePhase ((r.val : ℝ) * τ) (g i)))
```
