```lean
noncomputable def fhMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

private theorem fhMean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    fhMean (fun _ : α => c) = c := by
  have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [fhMean, nsmul_eq_mul, hn]

private theorem fhMean_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : fhMean f ≤ fhMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

private theorem fhMean_scale {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    fhMean (fun a => c * f a) = c * fhMean f := by
  unfold fhMean
  rw [← Finset.mul_sum]
  ring

private theorem fhMean_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    fhMean (fun a => f a - g a) = fhMean f - fhMean g := by
  simp only [fhMean, Finset.sum_sub_distrib, sub_div]

private theorem fhMean_sum {α ι : Type*} [Fintype α] [Fintype ι] (f : ι → α → ℝ) :
    fhMean (fun a => ∑ i, f i a) = ∑ i, fhMean (f i) := by
  unfold fhMean
  rw [Finset.sum_comm, Finset.sum_div]

private theorem fhMean_exchange {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    fhMean (fun a => fhMean (f a)) = fhMean (fun b => fhMean (fun a => f a b)) := by
  unfold fhMean
  simp only [← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm (Fintype.card β : ℝ)]

private theorem fhMean_le_some {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ a, fhMean f ≤ f a := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨a, (fhMean_mono (g := fun _ => f a) (fun x => ha x (Finset.mem_univ _))).trans ?_⟩
  exact (fhMean_const (α := α) (f a)).le

noncomputable def fhJump {m : ℕ} (f : Cube m → ℝ) (j : Fin m) (x : Cube m) : ℝ :=
  if f x ≠ f (flipAt j x) then 1 else 0

noncomputable def fhSumEdges {m : ℕ} (u : Fin m → Cube m → ℝ) : ℝ :=
  ∑ j, fhMean (u j)

private theorem fhSumEdges_jump {m : ℕ} (f : Cube m → ℝ) :
    fhSumEdges (fhJump f) = averageSensitivity f := by
  classical
  unfold fhSumEdges averageSensitivity
  apply Finset.sum_congr rfl
  intro j _
  have hc : ((sensitiveVertices f j).card : ℝ) = ∑ x, fhJump f j x := by
    calc
      _ = ∑ _x ∈ sensitiveVertices f j, (1 : ℝ) := by simp
      _ = _ := by rw [sensitiveVertices, Finset.sum_filter]; rfl
  rw [hc]
  simp [fhMean, Cube, Fintype.card_fun]

private theorem fhSumEdges_mean {α : Type*} [Fintype α] {m : ℕ}
    (u : α → Fin m → Cube m → ℝ) :
    fhSumEdges (fun j x => fhMean (fun a => u a j x)) =
      fhMean (fun a => fhSumEdges (u a)) := by
  unfold fhSumEdges
  rw [fhMean_sum (fun j a => fhMean (u a j))]
  exact Finset.sum_congr rfl fun j _ => fhMean_exchange (fun x a => u a j x)

private theorem fhSumEdges_scale {m : ℕ} (c : ℝ) (u : Fin m → Cube m → ℝ) :
    fhSumEdges (fun j x => c * u j x) = c * fhSumEdges u := by
  simp only [fhSumEdges, fhMean_scale, Finset.mul_sum]

theorem fhExtractWitness {m : ℕ} {H A B : Type*}
    [Fintype H] [Nonempty H] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (ρ W : ℝ) (R : H → Fin m → ℝ) (F : H → A → B → Cube m → ℝ)
    (htail : ∀ j, W ≤ 2*(ρ - fhMean (fun h => R h j)))
    (hedge : ∀ h j x, 4*(ρ - R h j) ≤ 9*ρ*fhMean (fun a =>
      fhMean (fun b => fhJump (F h a b) j x))) :
    ∃ h a b, 2*(m : ℝ)*W ≤ 9*ρ*averageSensitivity (F h a b) := by
  classical
  have perEdge (j : Fin m) (x : Cube m) :
      2*W ≤ 9*ρ*fhMean (fun h => fhMean (fun a =>
        fhMean (fun b => fhJump (F h a b) j x))) := by
    have hh := fhMean_mono (f := fun h => 4*(ρ - R h j))
      (g := fun h => 9*ρ*fhMean (fun a => fhMean (fun b => fhJump (F h a b) j x)))
      (fun h => hedge h j x)
    simp only [fhMean_scale, fhMean_sub, fhMean_const] at hh
    linarith only [hh, htail j]
  let Z (h : H) (a : A) (b : B) := 9*ρ*averageSensitivity (F h a b)
  have havg : 2*(m : ℝ)*W ≤ fhMean (fun h => fhMean (fun a => fhMean (Z h a))) := by
    calc
      _ = fhSumEdges (m := m) (fun _ _ => 2*W) := by
        simp [fhSumEdges, fhMean_const, nsmul_eq_mul] <;> ring
      _ ≤ fhSumEdges (fun j x => 9*ρ*fhMean (fun h => fhMean (fun a =>
          fhMean (fun b => fhJump (F h a b) j x)))) :=
        Finset.sum_le_sum fun j _ => fhMean_mono (perEdge j)
      _ = _ := by
        change _ = fhMean (fun h => fhMean (fun a =>
          fhMean (fun b => 9*ρ*averageSensitivity (F h a b))))
        simp only [fhSumEdges_scale, fhSumEdges_mean, fhSumEdges_jump, fhMean_scale]
  obtain ⟨h, hh⟩ := fhMean_le_some (fun h => fhMean (fun a => fhMean (Z h a)))
  obtain ⟨a, ha⟩ := fhMean_le_some (fun a => fhMean (Z h a))
  obtain ⟨b, hb⟩ := fhMean_le_some (Z h a)
  exact ⟨h, a, b, havg.trans (hh.trans (ha.trans hb))⟩

theorem fhTailConstant {k d : ℕ} (hk : 1 ≤ k) (W ρ C I : ℝ)
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hw : 2*((2*k : ℕ) : ℝ)*W ≤ 9*ρ*I)
    (hI : I ≤ C*((min d (2*k) : ℕ) : ℝ)*Real.sqrt ((2*k : ℕ) : ℝ)) :
    Real.sqrt (k : ℝ)*W ≤ (9*Real.sqrt 2/4)*C*(d : ℝ)*ρ := by
  have hd : ((min d (2*k) : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast min_le_left d (2*k)
  have hup := hI.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hC)
    (Real.sqrt_nonneg _))
  have h := hw.trans (mul_le_mul_of_nonneg_left hup (by positivity))
  push_cast at h
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply (mul_le_mul_iff_of_pos_right (Real.sqrt_pos.mpr hkR)).mp
  calc
    (Real.sqrt (k : ℝ)*W)*Real.sqrt (k : ℝ) = (k : ℝ)*W := by
      rw [mul_right_comm, ← sq, Real.sq_sqrt hkR.le]
    _ ≤ _ := by linarith only [h]
```
