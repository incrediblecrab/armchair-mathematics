```lean
open scoped BigOperators

theorem residueJump_LFunction {k : ℕ} [NeZero k] {s : ℂ} (hs : s ≠ 1) :
    ZMod.LFunction (fun j : ZMod k =>
      (k : ℂ)⁻¹ - (if j = 0 then (1 : ℂ) else 0)) s =
    ((k : ℂ)⁻¹ - (k : ℂ) ^ (-s)) * riemannZeta s := by
  classical
  let Z : ZMod k → ℂ := fun j => HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s
  have he : HurwitzZeta.expZeta 0 s = riemannZeta s := by
    first | solve | simp [HurwitzZeta.expZeta_zero] | exact?
  have hfull : (k : ℂ) ^ (-s) * ∑ j, Z j = riemannZeta s := by
    simpa [Z, ZMod.LFunction, he] using
      (ZMod.LFunction_stdAddChar_eq_expZeta (0 : ZMod k) (s := s) (Or.inr hs))
  have hzero : Z 0 = riemannZeta s := by
    simp [Z, HurwitzZeta.hurwitzZeta_zero]
  have hspike : (∑ j : ZMod k, (if j = 0 then (1 : ℂ) else 0) * Z j) = Z 0 := by
    simp [ite_mul]
  change (k : ℂ) ^ (-s) * (∑ j : ZMod k,
    ((k : ℂ)⁻¹ - (if j = 0 then (1 : ℂ) else 0)) * Z j) = _
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hspike, hzero]
  linear_combination (k : ℂ)⁻¹ * hfull

theorem residueJump_partial (k : ℕ) [NeZero k] (n : ℕ) :
    (∑ j ∈ Finset.range n, ((k : ℂ)⁻¹ -
      (if (j + 1) % k = 0 then (1 : ℂ) else 0))) =
      (↑(n % k) : ℂ) / (k : ℂ) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hc : (k : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hlt : n % k < k := Nat.mod_lt n hk
    have hh : (n + 1) % k = (n % k + 1) % k := by simp
    by_cases h : n % k + 1 = k
    · rw [h, Nat.mod_self] at hh
      have hcast : (↑(n % k) : ℂ) + 1 = (k : ℂ) := by exact_mod_cast h
      simp only [Nat.succ_eq_add_one, hh, if_pos rfl, Nat.cast_zero, zero_div]
      field_simp [hc] <;> linear_combination hcast
    · rw [Nat.mod_eq_of_lt (show n % k + 1 < k by omega)] at hh
      have hne : (n + 1) % k ≠ 0 := by omega
      simp only [Nat.succ_eq_add_one, if_neg hne, sub_zero, hh, Nat.cast_add, Nat.cast_one]
      field_simp [hc] <;> ring

#check HurwitzZeta.expZeta_zero
#check ZMod.natCast_eq_zero_iff
#check Finset.sum_Ico_eq_sum_range
#check Finset.Ico_add_one_right_eq_Icc
```
