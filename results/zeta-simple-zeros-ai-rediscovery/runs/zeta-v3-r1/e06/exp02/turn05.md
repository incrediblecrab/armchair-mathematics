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

private theorem ordinatePhase_neg_freq (a x : ℝ) :
    ordinatePhase (-a) x = (starRingEnd ℂ) (ordinatePhase a x) := by
  simpa [ordinatePhase] using ordinatePhase_sub_freq 0 a x

noncomputable def ordinateFejer (L : ℕ) (τ x : ℝ) : ℝ :=
  ((L : ℝ) ^ 2)⁻¹ *
    Complex.normSq (∑ r : Fin L, ordinatePhase ((r.val : ℝ) * τ) x)

theorem ordinateFejer_nonneg (L : ℕ) (τ x : ℝ) : 0 ≤ ordinateFejer L τ x :=
  mul_nonneg (by positivity) (Complex.normSq_nonneg _)

theorem ordinateFejer_at_zero {L : ℕ} (hL : 0 < L) (τ : ℝ) :
    ordinateFejer L τ 0 = 1 := by
  have hn : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  simp [ordinateFejer, ordinatePhase, Complex.normSq_apply, pow_two]
  field_simp [hn]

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

private theorem ordinate_triangular_sum (A : ℕ → ℕ → ℝ)
    (hs : ∀ i j, A i j = A j i) (ht : ∀ i j, A (i+1) (j+1) = A i j) (L : ℕ) :
    (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, A i j) =
      (L : ℝ) * A 0 0 + 2 * ∑ d ∈ Finset.range L,
        ((L : ℝ) - ((d : ℝ) + 1)) * A (d+1) 0 := by
  have step (n : ℕ) :
      (∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1), A i j) =
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, A i j) + A 0 0 +
        2 * ∑ d ∈ Finset.range n, A (d+1) 0 := by
    have hr (d : ℕ) : A 0 (d+1) = A (d+1) 0 := hs _ _
    simp only [Finset.sum_range_succ', ht, hr, Finset.sum_add_distrib]
    ring
  induction L with
  | zero => simp
  | succ n ih =>
    have hw :
        (∑ d ∈ Finset.range (n+1), (((n+1 : ℕ) : ℝ) - ((d : ℝ)+1)) * A (d+1) 0) =
          (∑ d ∈ Finset.range n, ((n : ℝ) - ((d : ℝ)+1)) * A (d+1) 0) +
          ∑ d ∈ Finset.range n, A (d+1) 0 := by
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_succ, sub_self, zero_mul, add_zero]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [step, ih, hw, Nat.cast_succ]
    ring

theorem ordinateFejer_triangular_expansion {ι : Type*} [Fintype ι]
    (g : ι → ℝ) (L : ℕ) (τ : ℝ) :
    (∑ i, ∑ j, ordinateFejer L τ (g i - g j)) =
      ((L : ℝ)^2)⁻¹ * ((L : ℝ) * (Fintype.card ι : ℝ)^2 +
        2 * ∑ d ∈ Finset.range L, ((L : ℝ) - ((d : ℝ)+1)) *
          Complex.normSq (∑ i, ordinatePhase (((d : ℝ)+1)*τ) (g i))) := by
  let H (u : ℝ) := Complex.normSq (∑ i, ordinatePhase (u * τ) (g i))
  have hneg (u : ℝ) : H (-u) = H u := by
    simp only [H, neg_mul, ordinatePhase_neg_freq, ← map_sum, Complex.normSq_conj]
  let A (r s : ℕ) := H ((r : ℝ) - (s : ℝ))
  have hs (r s : ℕ) : A r s = A s r := by
    dsimp only [A]
    rw [← hneg ((s : ℝ) - (r : ℝ)), neg_sub]
  have ht (r s : ℕ) : A (r+1) (s+1) = A r s := by simp [A]
  have h00 : A 0 0 = (Fintype.card ι : ℝ)^2 := by
    simp [A, H, ordinatePhase, Complex.normSq_apply, pow_two]
  have hc (d : ℕ) : A (d+1) 0 = H ((d : ℝ)+1) := by simp [A]
  rw [ordinateFejer_expansion]
  apply congrArg (fun u : ℝ => ((L : ℝ)^2)⁻¹ * u)
  change (∑ r : Fin L, ∑ s : Fin L, A r.val s.val) = _
  simp_rw [Fin.sum_univ_eq_sum_range]
  let B (r : ℕ) := ∑ s ∈ Finset.range L, A r s
  change (∑ r : Fin L, B r.val) = _
  have hb : (∑ r : Fin L, B r.val) = ∑ r ∈ Finset.range L, B r := by
    apply Fin.sum_univ_eq_sum_range
  rw [hb]
  change (∑ r ∈ Finset.range L, ∑ s ∈ Finset.range L, A r s) = _
  simpa only [h00, hc, H] using ordinate_triangular_sum A hs ht L

theorem ordinateFejer_energy_floor {ι : Type*} [Fintype ι]
    (g : ι → ℝ) {L : ℕ} (hL : 0 < L) (τ : ℝ) :
    (Fintype.card ι : ℝ)^2 / (L : ℝ) ≤ ∑ i, ∑ j, ordinateFejer L τ (g i - g j) := by
  have hn : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  calc
    (Fintype.card ι : ℝ)^2 / (L : ℝ) =
        ((L : ℝ)^2)⁻¹ * ((L : ℝ) * (Fintype.card ι : ℝ)^2) := by
      field_simp [hn] <;> ring
    _ ≤ _ := by
      rw [ordinateFejer_triangular_expansion]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_add_of_nonneg_right
      apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro d hd
      apply mul_nonneg _ (Complex.normSq_nonneg _)
      apply sub_nonneg.mpr
      have hd' : d + 1 ≤ L := Finset.mem_range.mp hd
      exact_mod_cast hd'

theorem ordinateFejer_length_necessary {ι : Type*} [Fintype ι]
    (g : ι → ℝ) {L : ℕ} (hL : 0 < L) (τ : ℝ) (hN : 0 < Fintype.card ι)
    (he : (∑ i, ∑ j, ordinateFejer L τ (g i - g j)) ≤ 19 / 10 * (Fintype.card ι : ℝ)) :
    10 * (Fintype.card ι : ℝ) ≤ 19 * (L : ℝ) := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hNR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hm := (div_le_iff₀ hLR).mp ((ordinateFejer_energy_floor g hL τ).trans he)
  by_contra! hlt
  nlinarith [mul_pos (sub_pos.mpr hlt) hNR]
```
