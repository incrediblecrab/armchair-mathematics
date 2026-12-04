```lean
theorem jordan_periodic_lift_krylov_support
    (d : ℕ) (hd : 0 < d) (W : ℕ → ℂ) (hW : ∀ i < d, W i ≠ 0)
    (f : ℕ → ℕ → ℂ)
    (hstep : ∀ t, t + 1 < d → ∀ i, i < 3 * d →
      f (t + 1) (i % d) =
        if i + 1 < 3 * d then W i * f t ((i + 1) % d) else 0) :
    ∀ i t : ℕ, t + i + 1 < d → f t i = 0 := by
  have hlast : d - 1 < d := by omega
  have hm : (3 * d - 1) % d = d - 1 := by
    rw [show 3 * d - 1 = 2 * d + (d - 1) by omega]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hlast]
  have hzero (t : ℕ) (ht : t + 1 < d) : f t 0 = 0 := by
    have h₁ := hstep t ht (d - 1) (by omega)
    rw [Nat.mod_eq_of_lt hlast, show d - 1 + 1 = d by omega,
      if_pos (show d < 3 * d by omega), Nat.mod_self] at h₁
    have h₂ := hstep t ht (3 * d - 1) (by omega)
    rw [hm, if_neg (show ¬ (3 * d - 1 + 1 < 3 * d) by omega)] at h₂
    exact (mul_eq_zero.mp (h₁.symm.trans h₂)).resolve_left (hW _ hlast)
  intro i
  induction i with
  | zero =>
    intro t ht
    exact hzero t (by omega)
  | succ i ih =>
    intro t ht
    have hi : i + 1 < d := by omega
    have h := hstep t (by omega) i (by omega)
    rw [Nat.mod_eq_of_lt (show i < d by omega),
      if_pos (show i + 1 < 3 * d by omega), Nat.mod_eq_of_lt hi] at h
    exact (mul_eq_zero.mp (h.symm.trans (ih (t + 1) (by omega)))).resolve_left
      (hW i (by omega))

theorem jordan_periodic_lift_no_coarse_krylov_seed
    (e d : ℕ) (he : 0 < e) (hed : e < d)
    (W : ℕ → ℂ) (hW : ∀ i < d, W i ≠ 0) (f : ℕ → ℕ → ℂ)
    (hperiod : ∀ i < d, f 0 i = f 0 (i % e))
    (hstep : ∀ t, t + 1 < d → ∀ i, i < 3 * d →
      f (t + 1) (i % d) =
        if i + 1 < 3 * d then W i * f t ((i + 1) % d) else 0) :
    ∀ i < d, f 0 i = 0 := by
  intro i hi
  rw [hperiod i hi]
  apply jordan_periodic_lift_krylov_support d (by omega) W hW f hstep (i % e) 0
  have := Nat.mod_lt i he
  omega
```
