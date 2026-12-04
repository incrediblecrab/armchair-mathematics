```lean
noncomputable def parityChartProj {ι : Type*} [Fintype ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  ∑ s ∈ L, fourierCoeff g s * character s x

noncomputable def parityChartTransfer {ι : Type*} [Fintype ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  2 * parityChartProj L g x - g x

private theorem parityChart_proj_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) (t : Finset ι) :
    fourierCoeff (parityChartProj L g) t =
      if t ∈ L then fourierCoeff g t else 0 := by
  classical
  unfold parityChartProj
  rw [pack_coeff_sum]
  simp only [pack_coeff_scale, pack_coeff_ch, mul_ite, mul_one, mul_zero]
  simp

theorem parityChart_transfer_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) (t : Finset ι) :
    fourierCoeff (parityChartTransfer L g) t =
      if t ∈ L then fourierCoeff g t else -fourierCoeff g t := by
  classical
  have sub (a b : Cube ι → ℝ) :
      fourierCoeff (fun x => a x - b x) t = fourierCoeff a t - fourierCoeff b t := by
    simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, sub_mul,
      Finset.sum_sub_distrib, mul_sub]
  unfold parityChartTransfer
  rw [sub, pack_coeff_scale, parityChart_proj_coeff]
  by_cases ht : t ∈ L <;> simp [ht] <;> ring

private theorem parityChart_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (Finset ι)) (g h : Cube ι → ℝ) :
    average (fun x => parityChartProj L g x * h x) =
      ∑ t ∈ L, fourierCoeff g t * fourierCoeff h t := by
  classical
  calc
    _ = average (fun x => ∑ t ∈ L, fourierCoeff g t * (h x * character t x)) := by
      apply congrArg average
      funext x
      rw [parityChartProj, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    _ = _ := by
      rw [cut_avg_sum L (fun t x => fourierCoeff g t * (h x * character t x))]
      apply Finset.sum_congr rfl
      intro t _
      rw [cut_avg_scale, coeffAvg (inferInstance : Fintype (Cube ι)) h t]

theorem parityChart_transfer_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) :
    (∑ x, (parityChartTransfer L g x)^2) = ∑ x, (g x)^2 := by
  classical
  let p := parityChartProj L g
  have eqavg : average (fun x => p x * p x) = average (fun x => p x * g x) := by
    calc
      _ = ∑ t ∈ L, fourierCoeff g t * fourierCoeff p t := parityChart_inner L g p
      _ = ∑ t ∈ L, fourierCoeff g t * fourierCoeff g t := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [show fourierCoeff p t = fourierCoeff g t by
          simp [p, parityChart_proj_coeff, ht]]
      _ = _ := (parityChart_inner L g g).symm
  have hc : (Fintype.card (Cube ι) : ℝ)⁻¹ ≠ 0 := by positivity
  have eqsum : (∑ x, p x * p x) = ∑ x, p x * g x := mul_left_cancel₀ hc eqavg
  calc
    _ = ∑ x, ((4 * (p x * p x) - 4 * (p x * g x)) + (g x)^2) := by
      apply Finset.sum_congr rfl
      intro x _
      change (2 * p x - g x)^2 = _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, eqsum]
      ring

theorem parityChart_boolean_iff_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Finset (Finset ι)) (g : Cube ι → ℝ) (hg : IsBoolean g) :
    IsBoolean (parityChartTransfer L g) ↔
      ∀ x, ∃ z : ℤ, parityChartProj L g x = (z : ℝ) := by
  classical
  constructor
  · intro ht x
    have hh := ht x
    unfold parityChartTransfer at hh
    rcases hg x with hx | hx <;> rcases hh with hy | hy
    · exact ⟨-1, by push_cast; linarith⟩
    · exact ⟨0, by push_cast; linarith⟩
    · exact ⟨0, by push_cast; linarith⟩
    · exact ⟨1, by push_cast; linarith⟩
  · intro hi
    have oddSq (k e : ℤ) (he : e = -1 ∨ e = 1) : 1 ≤ (2*k-e)^2 := by
      have hn : 2*k-e ≠ 0 := by rcases he with h | h <;> omega
      have hp := sq_pos_of_ne_zero hn
      omega
    have lb (x : Cube ι) : 1 ≤ (parityChartTransfer L g x)^2 := by
      obtain ⟨k,hk⟩ := hi x
      unfold parityChartTransfer
      rw [hk]
      rcases hg x with hx | hx
      · rw [hx]
        exact_mod_cast oddSq k (-1) (Or.inl rfl)
      · rw [hx]
        exact_mod_cast oddSq k 1 (Or.inr rfl)
    have he := parityChart_transfer_energy L g
    have hg2 (x : Cube ι) : (g x)^2 = 1 := by
      rcases hg x with h | h <;> rw [h] <;> norm_num
    simp_rw [hg2] at he
    have hz : (∑ x, ((parityChartTransfer L g x)^2 - 1)) = 0 := by
      rw [Finset.sum_sub_distrib, he, sub_self]
    intro x
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset (Cube ι))) => sub_nonneg.mpr (lb j))).mp hz
      x (Finset.mem_univ x)
    have hp : (parityChartTransfer L g x + 1) * (parityChartTransfer L g x - 1) = 0 := by
      nlinarith only [h]
    rcases mul_eq_zero.mp hp with heq | heq
    · exact Or.inl (by linarith only [heq])
    · exact Or.inr (by linarith only [heq])
```
