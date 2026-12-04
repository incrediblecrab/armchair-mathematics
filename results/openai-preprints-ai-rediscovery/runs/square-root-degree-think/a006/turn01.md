```lean
namespace BiasJet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- The coefficient of the squarefree monomial indexed by s after translating
-- the multilinear Fourier polynomial by b.
noncomputable def jet (f : Cube ι → ℝ) (b : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ u ∈ (Finset.univ \ s).powerset,
    fourierCoeff f (s ∪ u) * ∏ i ∈ u, b i

noncomputable def weight (b : ι → ℝ) (s : Finset ι) : ℝ :=
  ∏ i ∈ s, (1 - (b i)^2)

private noncomputable def tile (b : ι → ℝ) (s : Finset ι) (x : Cube ι) : ℝ :=
  character s x * ∏ i ∈ Finset.univ \ s, (1 + b i * sign (x i))

private theorem jet_raw (f : Cube ι → ℝ) (b : ι → ℝ) (s : Finset ι) :
    jet f b s = (Fintype.card (Cube ι) : ℝ)⁻¹ * ∑ x, f x * tile b s x := by
  classical
  have row (x : Cube ι) :
      f x * tile b s x =
        ∑ u ∈ (Finset.univ \ s).powerset,
          (f x * character (s ∪ u) x) * ∏ i ∈ u, b i := by
    unfold tile
    rw [Finset.prod_one_add]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have hd : Disjoint s u := by
      apply Finset.disjoint_left.mpr
      intro i his hiu
      exact (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hu) hiu)).2 his
    simp only [character, Finset.prod_union hd, Finset.prod_mul_distrib]
    ring
  simp only [row]
  rw [Finset.sum_comm, Finset.mul_sum]
  unfold jet
  apply Finset.sum_congr rfl
  intro u _
  unfold fourierCoeff average
  rw [← Finset.sum_mul]
  ring

private theorem kernel (b : ι → ℝ) (x y : Cube ι) :
    (∑ s : Finset ι, weight b s * (tile b s x * tile b s y)) =
      if y = x then (Fintype.card (Cube ι) : ℝ) * CylinderCharge.density b x
      else 0 := by
  classical
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  calc
    _ = ∏ i, ((1 - (b i)^2) * sign (x i) * sign (y i) +
          (1 + b i * sign (x i)) * (1 + b i * sign (y i))) := by
      rw [Finset.prod_add, hp]
      apply Finset.sum_congr rfl
      intro s _
      simp only [weight, tile, character, Finset.prod_mul_distrib]
      ring
    _ = _ := by
      by_cases h : y = x
      · subst y
        rw [if_pos rfl]
        have bit (i : ι) :
            (1 - (b i)^2) * sign (x i) * sign (x i) +
              (1 + b i * sign (x i)) * (1 + b i * sign (x i)) =
              2 * (1 + b i * sign (x i)) := by
          cases e : x i <;> simp [sign, e] <;> ring
        simp only [bit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          CylinderCharge.density]
        have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
          simp [Cube, Fintype.card_pi]
        rw [hc]
      · rw [if_neg h]
        obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
          by_contra! he
          exact h (funext he)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases ex : x i <;> cases ey : y i <;>
          simp [ex, ey] at hi <;> simp [sign, ex, ey] <;> ring

theorem polarized_energy (f g : Cube ι → ℝ) (b : ι → ℝ) :
    (∑ s : Finset ι, weight b s * (jet f b s * jet g b s)) =
      average (fun x => f x * g x * CylinderCharge.density b x) := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  have expand (s : Finset ι) :
      weight b s * ((∑ x, f x * tile b s x) * ∑ y, g y * tile b s y) =
      ∑ x, ∑ y, (f x * g y) * (weight b s * (tile b s x * tile b s y)) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  have diag :
      (∑ s : Finset ι, weight b s *
        ((∑ x, f x * tile b s x) * ∑ y, g y * tile b s y)) =
      c * ∑ x, f x * g x * CylinderCharge.density b x := by
    calc
      _ = ∑ s : Finset ι, ∑ x, ∑ y,
            (f x * g y) * (weight b s * (tile b s x * tile b s y)) :=
        Finset.sum_congr rfl (fun s _ => expand s)
      _ = ∑ x, ∑ s : Finset ι, ∑ y,
            (f x * g y) * (weight b s * (tile b s x * tile b s y)) :=
        Finset.sum_comm
      _ = ∑ x, ∑ y, (f x * g y) *
            ∑ s : Finset ι, weight b s * (tile b s x * tile b s y) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = ∑ x, (f x * g x) * (c * CylinderCharge.density b x) := by
        simp [kernel, mul_ite, c]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
  calc
    _ = c⁻¹ ^ 2 * ∑ s : Finset ι, weight b s *
          ((∑ x, f x * tile b s x) * ∑ y, g y * tile b s y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp only [jet_raw, c]
      ring
    _ = _ := by
      rw [diag]
      change c⁻¹ ^ 2 * (c * _) = c⁻¹ * _
      rw [pow_two, mul_assoc, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc, one_mul]

-- This identity holds even outside the bias cube. Along b = t*r its
-- quadratic coefficient relates the desired singleton square to the
-- Fourier support cost and products of coefficients two levels apart.
theorem boolean_energy (f : Cube ι → ℝ) (hf : IsBoolean f) (b : ι → ℝ) :
    (∑ s : Finset ι, weight b s * (jet f b s)^2) = 1 := by
  have hs (x : Cube ι) : f x * f x = 1 := by
    rcases hf x with h | h <;> rw [h] <;> norm_num
  calc
    _ = average (CylinderCharge.density b) := by
      simpa only [pow_two, hs, one_mul] using polarized_energy f f b
    _ = 1 := by
      simpa [character] using CylinderCharge.density_character b (∅ : Finset ι)

end BiasJet
```
