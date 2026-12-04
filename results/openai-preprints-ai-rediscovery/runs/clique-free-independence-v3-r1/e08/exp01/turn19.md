```lean
namespace RectangleOverlay

open scoped BigOperators

noncomputable def closing {Y : Type*} [Fintype Y] (A : Y → Y → ℝ) (u : Y → ℝ) : ℝ :=
  ∑ y, ∑ z, A y z * (u y * u z)

private theorem closing_le_energy {Y : Type*} [Fintype Y]
    (A : Y → Y → ℝ) (ha : ∀ y z, 0 ≤ A y z) (hs : ∀ y z, A y z = A z y)
    (d : ℝ) (hd : ∀ y, ∑ z, A y z = d) (u : Y → ℝ) :
    closing A u ≤ d * ∑ y, (u y)^2 := by
  have h₁ : (∑ y, ∑ z, A y z * (u y)^2) = d * ∑ y, (u y)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_mul, hd]
  have h₂ : (∑ y, ∑ z, A y z * (u z)^2) = d * ∑ y, (u y)^2 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ z, ∑ y, A z y * (u z)^2 := by
        apply Finset.sum_congr rfl
        intro z _
        apply Finset.sum_congr rfl
        intro y _
        rw [hs y z]
      _ = _ := h₁
  have hpair (y z : Y) : 2 * (A y z * (u y * u z)) ≤
      A y z * (u y)^2 + A y z * (u z)^2 := by
    nlinarith only [mul_nonneg (ha y z) (sq_nonneg (u y - u z))]
  have h : 2 * closing A u ≤ (d * ∑ y, (u y)^2) + (d * ∑ y, (u y)^2) := by
    calc
      _ = ∑ y, ∑ z, 2 * (A y z * (u y * u z)) := by simp only [closing, Finset.mul_sum]
      _ ≤ ∑ y, ∑ z, (A y z * (u y)^2 + A y z * (u z)^2) :=
        Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun z _ => hpair y z))
      _ = _ := by simp only [Finset.sum_add_distrib, h₁, h₂]
  linarith only [h]

-- K is the incidence matrix of the host, not a factor adjacency matrix.
-- For a factor neighborhood S, closing counts ordered opposite-color edges
-- inside its lift, with multiplicity. Only discrepancy on S is needed.
theorem host_transport_closing {X Y : Type*} [Fintype Y] [Nonempty Y]
    (K : X → Y → ℝ) (b : ℝ) (hb : ∀ x, ∑ y, K x y = b)
    (A : Y → Y → ℝ) (ha : ∀ y z, 0 ≤ A y z) (hs : ∀ y z, A y z = A z y)
    (d : ℝ) (hd₀ : 0 ≤ d) (hd : ∀ y, ∑ z, A y z = d)
    (S : Finset X) (s : ℝ)
    (hmix : (∑ y, ((∑ x ∈ S, K x y) - (S.card : ℝ) * b / Fintype.card Y)^2)
      ≤ s^2 * S.card) :
    closing A (fun y => ∑ x ∈ S, K x y) ≤
      d * (s^2 * S.card + ((S.card : ℝ) * b)^2 / Fintype.card Y) := by
  classical
  let m : ℝ := Fintype.card Y
  let u (y : Y) : ℝ := ∑ x ∈ S, K x y
  let μ : ℝ := (S.card : ℝ) * b / m
  have hm : 0 < m := by
    dsimp only [m]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Y)
  have hmass : ∑ y, u y = m * μ := by
    dsimp only [u, μ]
    rw [Finset.sum_comm]
    simp only [hb, Finset.sum_const, nsmul_eq_mul]
    field_simp [hm.ne']
  have hv : (∑ y, (u y)^2) ≤ s^2 * S.card + m * μ^2 := by
    change (∑ y, (u y - μ)^2) ≤ s^2 * S.card at hmix
    have ep (y : Y) : (u y - μ)^2 = (u y)^2 - (2*μ) * u y + μ^2 := by ring
    simp_rw [ep] at hmix
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass] at hmix
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hmix
    change (∑ y, (u y)^2) - (2*μ)*(m*μ) + m*μ^2 ≤ s^2 * S.card at hmix
    nlinarith only [hmix]
  calc
    _ ≤ d * ∑ y, (u y)^2 := closing_le_energy A ha hs d hd u
    _ ≤ d * (s^2 * S.card + m * μ^2) := mul_le_mul_of_nonneg_left hv hd₀
    _ = d * (s^2 * S.card + ((S.card : ℝ) * b)^2 / m) := by
      dsimp only [μ]
      field_simp [hm.ne'] <;> ring

end RectangleOverlay
```
