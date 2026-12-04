```lean
namespace CyclicGuard

theorem ball_energy_guard {G : Type*} [AddCommGroup G]
    (B T : Finset G) (L : G → ℝ) (h : G)
    (hB : B.Nonempty) (hBT : B ⊆ T)
    (hshift : ∀ x ∈ B, x + h ∈ T)
    (hL : ∀ x, 0 ≤ L x) (htri : ∀ x ∈ B, L h ≤ L x + L (x+h))
    (b u : ℝ) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hcard : (T.card : ℝ) ≤ b * B.card)
    (henergy : ∑ x ∈ T, (L x)^2 ≤ (T.card : ℝ) * (2*u)^2) :
    L h ≤ 4 * Real.sqrt b * u := by
  classical
  let V := B.image (fun x => x+h)
  have hVT : V ⊆ T := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hshift y hy
  have H (A : Finset G) (hA : A ⊆ T) :
      ∑ x ∈ A, (L x)^2 ≤ ∑ x ∈ T, (L x)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hA (fun x _ _ => sq_nonneg _)
  have HV : ∑ x ∈ B, (L (x+h))^2 = ∑ y ∈ V, (L y)^2 := by
    symm
    apply Finset.sum_image
    intro x _ y _ he
    exact add_right_cancel he
  have HS : (B.card : ℝ) * (L h)^2 ≤ 4 * ∑ x ∈ T, (L x)^2 := calc
    _ = ∑ _x ∈ B, (L h)^2 := by simp
    _ ≤ ∑ x ∈ B, (2 * (L x)^2 + 2 * (L (x+h))^2) := by
      apply Finset.sum_le_sum
      intro x hx
      have hh := pow_le_pow_left₀ (hL h) (htri x hx) 2
      nlinarith only [hh, sq_nonneg (L x - L (x+h))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, HV]
      linarith only [H B hBT, H V hVT]
  have HC := mul_le_mul_of_nonneg_right hcard (sq_nonneg (2*u))
  have pos : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  have Q : (L h)^2 ≤ 16*b*u^2 := by
    apply (le_of_mul_le_mul_left ?_ pos : _ ≤ _)
    nlinarith only [HS, henergy, HC]
  have R : (4 * Real.sqrt b * u)^2 = 16*b*u^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hb]
    ring
  rw [← R] at Q
  have Z : 0 ≤ 4 * Real.sqrt b * u := by positivity
  nlinarith only [Q, Z, sq_nonneg (L h - 4 * Real.sqrt b * u)]

theorem unwrapped_lipschitz {u t A C : ℝ}
    (ht : 0 < t) (htu : t ≤ u) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (straight : ∀ n : ℕ, (n : ℝ)*t ≤ u → (n : ℝ)*A ≤ 2*C*u) :
    A ≤ 4*C*t := by
  let n := ⌊u/t⌋₊
  have hu : 0 < u := ht.trans_le htu
  have hn : (n : ℝ) ≤ u/t := Nat.floor_le (by positivity)
  have hn' : u/t < (n : ℝ)+1 := Nat.lt_floor_add_one _
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff _).mpr ((le_div_iff₀ ht).mpr (by simpa using htu))
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have fit : (n : ℝ)*t ≤ u := (le_div_iff₀ ht).mp hn
  have gap := (div_lt_iff₀ ht).mp hn'
  have large : u ≤ 2*(n : ℝ)*t := by
    nlinarith only [gap, mul_nonneg (sub_nonneg.mpr hn1') ht.le]
  have bound := mul_le_mul_of_nonneg_left large (show 0 ≤ 2*C by positivity)
  have H := straight n fit
  apply (le_of_mul_le_mul_left ?_ (show 0 < (n : ℝ) by linarith) : _ ≤ _)
  linarith only [bound, H]

end CyclicGuard
```
