```lean
theorem invariant_of_tangent_mixed_power_bound
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hdim : ¬ FiniteDimensional ℂ H)
    (T S : H →L[ℂ] H) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hbalance : ∀ v : H, (p : ℂ) • T v + (q : ℂ) • S v = v)
    (x : H) (hx : x ≠ 0) (f : H →L[ℂ] ℂ) (hf : f ≠ 0)
    (C : ℝ) (hbound : ∀ i j : ℕ, ‖f ((S ^ j) ((T ^ i) x))‖ ≤ C) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ v ∈ M, T v ∈ M := by
  classical
  by_cases hcyc : orbitClosure T x = ⊤
  case neg => exact (exists_invariant_iff_exists_noncyclic T).mpr ⟨x, hx, hcyc⟩
  let m (i j : ℕ) : ℂ := f ((S ^ j) ((T ^ i) x))
  have mean (i j : ℕ) :
      (p : ℂ) * m (i + 1) j + (q : ℂ) * m i (j + 1) = m i j := by
    dsimp only [m]
    rw [pow_succ' T i, pow_succ S j]
    simpa only [map_add, map_smul, smul_eq_mul] using
      congrArg (fun v : H => f ((S ^ j) v)) (hbalance ((T ^ i) x))
  -- At tangency the averaging weights sum to one. A nonzero first difference
  -- would consume the same positive amount of variance at every depth.
  have flat (g : ℕ → ℕ → ℝ)
      (hm : ∀ i j, p * g (i + 1) j + q * g i (j + 1) = g i j)
      (hb : ∀ i j, g i j ^ 2 ≤ C ^ 2) :
      ∀ i j, g (i + 1) j = g i j := by
    let d (i j : ℕ) := g (i + 1) j - g i (j + 1)
    have hd (i j : ℕ) :
        p * d (i + 1) j + q * d i (j + 1) = d i j := by
      dsimp only [d]
      linarith only [hm (i + 1) j, hm i (j + 1)]
    have varId (a b : ℝ) :
        p * a ^ 2 + q * b ^ 2 = (p * a + q * b) ^ 2 + (p * q) * (a - b) ^ 2 := by
      calc
        _ = (p + q) * (p * a ^ 2 + q * b ^ 2) := by rw [hpq, one_mul]
        _ = _ := by ring
    have hj (i j : ℕ) :
        d i j ^ 2 ≤ p * d (i + 1) j ^ 2 + q * d i (j + 1) ^ 2 := by
      rw [varId, hd i j]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hp.le hq.le) (sq_nonneg _))
    have energy : ∀ n i j : ℕ,
        g i j ^ 2 + (n : ℝ) * (p * q) * d i j ^ 2 ≤ C ^ 2 := by
      intro n
      induction n with
      | zero =>
        intro i j
        simpa using hb i j
      | succ n ih =>
        intro i j
        have mix := add_le_add (mul_le_mul_of_nonneg_left (ih (i + 1) j) hp.le)
          (mul_le_mul_of_nonneg_left (ih i (j + 1)) hq.le)
        have hC : p * C ^ 2 + q * C ^ 2 = C ^ 2 := by rw [← add_mul, hpq, one_mul]
        rw [hC] at mix
        have hdiff := mul_le_mul_of_nonneg_left (hj i j)
          (show 0 ≤ (n : ℝ) * (p * q) by positivity)
        have havg := varId (g (i + 1) j) (g i (j + 1))
        rw [hm i j] at havg
        change p * g (i + 1) j ^ 2 + q * g i (j + 1) ^ 2 =
          g i j ^ 2 + (p * q) * d i j ^ 2 at havg
        rw [Nat.cast_succ]
        linarith only [mix, hdiff, havg]
    intro i j
    have he : g (i + 1) j = g i (j + 1) := by
      apply sub_eq_zero.mp
      change d i j = 0
      by_contra hn
      have hpos : 0 < (p * q) * d i j ^ 2 :=
        mul_pos (mul_pos hp hq) (sq_pos_of_ne_zero hn)
      obtain ⟨n, hn'⟩ := exists_nat_gt (C ^ 2 / ((p * q) * d i j ^ 2))
      have hbig := (div_lt_iff₀ hpos).mp hn'
      linarith only [energy n i j, hbig, sq_nonneg (g i j)]
    simpa only [← he, ← add_mul, hpq, one_mul] using hm i j
  have square {r : ℝ} (hr : |r| ≤ C) : r ^ 2 ≤ C ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hRe := flat (fun i j => (m i j).re)
    (fun i j => by simpa [Complex.mul_re] using congrArg Complex.re (mean i j))
    (fun i j => square ((Complex.abs_re_le_norm _).trans (hbound i j)))
  have hIm := flat (fun i j => (m i j).im)
    (fun i j => by simpa [Complex.mul_im] using congrArg Complex.im (mean i j))
    (fun i j => square ((Complex.abs_im_le_norm _).trans (hbound i j)))
  let L : H →L[ℂ] ℂ := f.comp T - f
  have hpow (n : ℕ) : ((T : H → H)^[n]) x = (T ^ n) x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ' T n] <;> rfl
  have hker : orbitClosure T x ≤ LinearMap.ker L.toLinearMap := by
    apply orbitClosure_le_of_iterates_mem T x _ L.isClosed_ker
    intro n
    change f (T (((T : H → H)^[n]) x)) - f (((T : H → H)^[n]) x) = 0
    rw [hpow, sub_eq_zero]
    have h : m (n + 1) 0 = m n 0 := Complex.ext (hRe n 0) (hIm n 0)
    simpa only [m, pow_zero, pow_succ' T n] using h
  rw [hcyc] at hker
  refine ⟨LinearMap.ker f.toLinearMap, f.isClosed_ker, ?_, ?_, ?_⟩
  · intro h
    exact hdim (FiniteDimensional.of_injective f.toLinearMap (LinearMap.ker_eq_bot.mp h))
  · intro h
    apply hf
    apply ContinuousLinearMap.ext
    intro v
    have hv : v ∈ LinearMap.ker f.toLinearMap := by rw [h]; trivial
    exact hv
  · intro v hv
    have hz : f (T v) - f v = 0 := hker (show v ∈ (⊤ : Submodule ℂ H) from trivial)
    exact (sub_eq_zero.mp hz).trans hv
```
