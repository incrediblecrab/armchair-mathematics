```lean
namespace RectangleOverlay

open scoped BigOperators

private theorem separable_sum {X Z : Type*} [Fintype X] [Fintype Z]
    (f : X → ℝ) (g : Z → ℝ) :
    (∑ t : X × Z, f t.1 * g t.2) = (∑ x, f x) * ∑ z, g z := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

noncomputable def gram {X Y : Type*} [Fintype X] (A : X → Y → ℝ)
    (u v : Y) : ℝ := ∑ x, A x u * A x v

noncomputable def energy {X Y : Type*} [Fintype X] [Fintype Y]
    (A : X → Y → ℝ) : ℝ := ∑ s : Y × Y, (gram A s.1 s.2)^2

noncomputable def mixedMass {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (A : X → Y → ℝ) (B : Z → Y → ℝ) (C : X → Z → ℝ) : ℝ :=
  ∑ t : X × Z, C t.1 t.2 * ∑ y, A t.1 y * B t.2 y

theorem cross_energy {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (A : X → Y → ℝ) (B : Z → Y → ℝ) :
    (∑ t : X × Z, (∑ y, A t.1 y * B t.2 y)^2) =
      ∑ s : Y × Y, gram A s.1 s.2 * gram B s.1 s.2 := by
  calc
    _ = ∑ t : X × Z, ∑ s : Y × Y,
        (A t.1 s.1 * B t.2 s.1) * (A t.1 s.2 * B t.2 s.2) := by
      apply Finset.sum_congr rfl
      intro t _
      exact (sq _).trans (separable_sum (fun y => A t.1 y * B t.2 y)
        (fun y => A t.1 y * B t.2 y)).symm
    _ = ∑ s : Y × Y, ∑ t : X × Z,
        (A t.1 s.1 * B t.2 s.1) * (A t.1 s.2 * B t.2 s.2) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      unfold gram
      rw [← separable_sum (fun x => A x s.1 * A x s.2) (fun z => B z s.1 * B z s.2)]
      apply Finset.sum_congr rfl
      intro t _
      ring

-- For RRB use (A,B,C)=(R,B,R); for BBR use (B,R,B).
-- Thus both triangle bounds see the smaller fourth-walk energy.
theorem mixedMass_fourth_le {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (A : X → Y → ℝ) (B : Z → Y → ℝ) (C : X → Z → ℝ) :
    (mixedMass A B C)^4 ≤
      (∑ t : X × Z, (C t.1 t.2)^2)^2 * (energy A * energy B) := by
  let c : X × Z → ℝ := fun t => C t.1 t.2
  let w : X × Z → ℝ := fun t => ∑ y, A t.1 y * B t.2 y
  have h₁ : (mixedMass A B C)^2 ≤ (∑ t, (c t)^2) * ∑ t, (w t)^2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c w
  have h₂ : (∑ t, (w t)^2)^2 ≤ energy A * energy B := by
    dsimp only [w]
    rw [cross_energy]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun s : Y × Y => gram A s.1 s.2) (fun s : Y × Y => gram B s.1 s.2)
  calc
    _ = ((mixedMass A B C)^2)^2 := by ring
    _ ≤ ((∑ t, (c t)^2) * ∑ t, (w t)^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = (∑ t, (c t)^2)^2 * (∑ t, (w t)^2)^2 := mul_pow .. 
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)

end RectangleOverlay
```
