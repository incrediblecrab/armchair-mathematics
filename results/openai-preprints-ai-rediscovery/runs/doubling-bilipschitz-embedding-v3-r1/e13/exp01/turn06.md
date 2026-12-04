```lean
namespace BoxBinary

def SqTriangle (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y z : X, dist x z ^ 2 ≤ dist x y ^ 2 + dist y z ^ 2

-- Constant slice coordinates are allowed: their two levels may coincide.
theorem sqTriangle_of_binary_slice {X I : Type*} [PseudoMetricSpace X] [Fintype I]
    (u : X → I → ℝ)
    (hd : ∀ x y, dist x y ^ 2 = ∑ i, (u x i - u y i)^2)
    (levels : ∀ i, ∃ a b : ℝ, ∀ x, u x i = a ∨ u x i = b) :
    SqTriangle X := by
  intro x y z
  simp only [hd, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨a, b, hi⟩ := levels i
  rcases hi x with hx | hx <;> rcases hi y with hy | hy <;>
    rcases hi z with hz | hz <;> rw [hx, hy, hz] <;>
    nlinarith only [sq_nonneg (a-b), sq_nonneg (b-a)]

-- At scale R, use squared distance to each color class, capped at R²
-- and divided by R. An empty color class gives the constant R.
theorem single_scale {X C J : Type*} [PseudoMetricSpace X]
    (tri : SqTriangle X) (A : Set X) (R : ℝ) (hR : 0 < R)
    (p : C → X) (col : C → J)
    (cover : ∀ x ∈ A, ∃ c, dist x (p c) ≤ R/2)
    (sep : ∀ c e, c ≠ e → col c = col e → 8*R ≤ dist (p c) (p e)) :
    ∃ G : J → X → ℝ,
      (∀ j x, 0 ≤ G j x ∧ G j x ≤ R) ∧
      (∀ j x y, |G j x - G j y| ≤ dist x y ^ 2 / R) ∧
      ∀ x ∈ A, ∀ y, 2*R ≤ dist x y → dist x y ≤ 4*R →
        ∃ j, 3*R/4 ≤ |G j x - G j y| := by
  classical
  let V (j : J) (x : X) : Set ℝ :=
    {z | z = R ∨ ∃ c, col c = j ∧ z = dist x (p c)^2 / R}
  have ne (j : J) (x : X) : (V j x).Nonempty := ⟨R, Or.inl rfl⟩
  have pos (j : J) (x : X) (z : ℝ) (hz : z ∈ V j x) : 0 ≤ z := by
    rcases hz with h | ⟨c, _, h⟩
    · exact h ▸ hR.le
    · rw [h]
      positivity
  have bd (j : J) (x : X) : BddBelow (V j x) := ⟨0, fun z hz => pos j x z hz⟩
  let G (j : J) (x : X) := sInf (V j x)
  have cap (j : J) (x : X) : G j x ≤ R := csInf_le (bd j x) (Or.inl rfl)
  have upper (j : J) (x : X) (c : C) (hc : col c = j) :
      G j x ≤ dist x (p c)^2 / R :=
    csInf_le (bd j x) (Or.inr ⟨c, hc, rfl⟩)
  have lower (j : J) (x : X) (L : ℝ) (hl : L ≤ R)
      (hc : ∀ c, col c = j → L ≤ dist x (p c)^2 / R) : L ≤ G j x := by
    apply le_csInf (ne j x)
    rintro z (h | ⟨c, he, h⟩)
    · rwa [h]
    · rw [h]
      exact hc c he
  have one (j : J) (x y : X) : G j x - dist x y^2 / R ≤ G j y := by
    apply lower
    · linarith only [cap j x, div_nonneg (sq_nonneg (dist x y)) hR.le]
    · intro c hc
      have t := div_le_div_of_nonneg_right (tri x y (p c)) hR.le
      rw [add_div] at t
      linarith only [upper j x c hc, t]
  refine ⟨G, fun j x => ⟨le_csInf (ne j x) (pos j x), cap j x⟩, ?_, ?_⟩
  · intro j x y
    have H := one j y x
    rw [dist_comm y x] at H
    exact abs_le.mpr ⟨by linarith only [H], by linarith only [one j x y]⟩
  · intro x hx y hlo hhi
    obtain ⟨c, hc⟩ := cover x hx
    have small : G (col c) x ≤ R/4 := by
      apply (upper (col c) x c rfl).trans
      apply (div_le_iff₀ hR).mpr
      nlinarith only [pow_le_pow_left₀ dist_nonneg hc 2]
    have far (e : C) (he : col e = col c) : R ≤ dist y (p e) := by
      by_cases h : c = e
      · subst e
        have t := dist_triangle x (p c) y
        rw [dist_comm (p c) y] at t
        linarith only [t, hlo, hc, hR]
      · have t := dist_triangle (p c) x (p e)
        rw [dist_comm (p c) x] at t
        linarith only [sep c e h he.symm, t, dist_triangle x y (p e), hc, hhi, hR]
    have sat : R ≤ G (col c) y := by
      apply lower _ _ _ le_rfl
      intro e he
      apply (le_div_iff₀ hR).mpr
      nlinarith only [pow_le_pow_left₀ hR.le (far e he) 2]
    exact ⟨col c, by linarith only [small, sat, neg_abs_le (G (col c) x - G (col c) y)]⟩

end BoxBinary
```
