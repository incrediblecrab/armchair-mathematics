```lean
namespace CyclicAnnulus

theorem power_straight (z : ℂ) (n : ℕ)
    (h : ∀ j < n, ‖z ^ j - 1‖ ≤ 1 / 2) :
    (n : ℝ) * ‖z - 1‖ ≤ 2 * ‖z ^ n - 1‖ := by
  have E (k : ℕ) (hk : k ≤ n) :
      ‖z ^ k - 1 - (k : ℂ) * (z - 1)‖ ≤ (k : ℝ) * (‖z - 1‖ / 2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < n := by omega
      have id' : z ^ (k+1) - 1 - ((k+1 : ℕ) : ℂ) * (z-1) =
          (z ^ k - 1 - (k : ℂ) * (z-1)) + (z ^ k - 1) * (z-1) := by
        push_cast
        rw [pow_succ]
        ring
      rw [id']
      have M := mul_le_mul_of_nonneg_right (h k hk') (norm_nonneg (z-1))
      have A := norm_add_le (z ^ k - 1 - (k : ℂ) * (z-1)) ((z ^ k - 1) * (z-1))
      rw [norm_mul] at A
      push_cast
      linarith only [A, M, ih hk'.le]
  have A := norm_sub_le (z ^ n - 1) (z ^ n - 1 - (n : ℂ) * (z-1))
  rw [show z ^ n - 1 - (z ^ n - 1 - (n : ℂ) * (z-1)) =
      (n : ℂ) * (z-1) by ring, norm_mul] at A
  simp only [Complex.norm_natCast] at A
  linarith only [A, E n le_rfl]

theorem unwrap_energy {I : Type*} (s : Finset I) (a : I → ℝ) (z : I → ℂ)
    (T : ℝ) (hT : 0 ≤ T) (n : ℕ) (ha : ∀ i ∈ s, 2*T < a i)
    (hball : ∀ k ≤ n, ∑ i ∈ s, (a i * ‖z i ^ k - 1‖)^2 ≤ T^2) :
    (n : ℝ)^2 * ∑ i ∈ s, (a i * ‖z i - 1‖)^2 ≤ 4*T^2 := by
  have coord (i : I) (hi : i ∈ s) (k : ℕ) (hk : k ≤ n) :
      a i * ‖z i ^ k - 1‖ ≤ T := by
    have H := Finset.single_le_sum
      (f := fun j => (a j * ‖z j ^ k - 1‖)^2) (fun j _ => sq_nonneg _) hi
    have B := H.trans (hball k hk)
    nlinarith only [B, hT, sq_nonneg (a i * ‖z i ^ k - 1‖ - T)]
  have straight (i : I) (hi : i ∈ s) :
      (n : ℝ)^2 * (a i * ‖z i - 1‖)^2 ≤ 4 * (a i * ‖z i ^ n - 1‖)^2 := by
    have ai := ha i hi
    have ai' : 0 ≤ a i := by linarith
    have H := power_straight (z i) n (fun k hk => by
      by_contra! h
      have M := mul_lt_mul_of_pos_left h (show 0 < a i by linarith)
      linarith only [M, coord i hi k hk.le, ai])
    have M := mul_le_mul_of_nonneg_left H ai'
    have N := pow_le_pow_left₀
      (show 0 ≤ a i * ((n : ℝ) * ‖z i - 1‖) by positivity) M 2
    nlinarith only [N]
  calc
    _ = ∑ i ∈ s, (n : ℝ)^2 * (a i * ‖z i - 1‖)^2 := Finset.mul_sum ..
    _ ≤ ∑ i ∈ s, 4 * (a i * ‖z i ^ n - 1‖)^2 :=
      Finset.sum_le_sum straight
    _ = 4 * ∑ i ∈ s, (a i * ‖z i ^ n - 1‖)^2 := (Finset.mul_sum ..).symm
    _ ≤ _ := by linarith only [hball n le_rfl]

end CyclicAnnulus
```
