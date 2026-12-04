```lean
open Filter
open scoped Topology BigOperators

/-- A filter concentrating on powers of two extracts their contribution from the
alternating Dirichlet series throughout `0 < s.re`. Only the variation across
even-odd pairs needs a uniform bound. This allows dyadic resonances to be
tested without assuming absolute convergence of the original Dirichlet series. -/
theorem dyadic_eta_peak_extraction (s : ℂ) (hs : 0 < s.re)
    (w : ℕ → ℕ → ℂ) (hw : ∀ K n, ‖w K n‖ ≤ 1)
    (hv : ∀ K j : ℕ, (∑ n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j),
      ‖w K (2 * n) - w K (2 * n + 1)‖) ≤ 2)
    (he : ∀ j n : ℕ, n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j) →
      Tendsto (fun K => w K (2 * n)) atTop (𝓝 (if n = 2 ^ j then 1 else 0)))
    (ho : ∀ j n : ℕ, n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j) →
      Tendsto (fun K => w K (2 * n + 1)) atTop (𝓝 0)) :
    Tendsto (fun K => ∑' j : ℕ, ∑ n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j),
      (w K (2 * n) * ((2 * n : ℕ) : ℂ) ^ (-s) -
       w K (2 * n + 1) * ((2 * n + 1 : ℕ) : ℂ) ^ (-s))) atTop
      (𝓝 (∑' j : ℕ, ((2 * 2 ^ j : ℕ) : ℂ) ^ (-s))) := by
  classical
  let I (j : ℕ) : Finset ℕ := Finset.Ico (2 ^ j) (2 * 2 ^ j)
  let a (n : ℕ) : ℂ := (n : ℂ) ^ (-s)
  let T (K n : ℕ) := w K (2 * n) * a (2 * n) - w K (2 * n + 1) * a (2 * n + 1)
  let F (K j : ℕ) := ∑ n ∈ I j, T K n
  let q : ℝ := (2 : ℝ) ^ (-s.re)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)
  have hsum : Summable (fun j : ℕ => (2 + ‖s‖) * q ^ j) :=
    (summable_geometric_of_lt_one hq₀ hq₁).mul_left _
  have hbound (K j : ℕ) : ‖F K j‖ ≤ (2 + ‖s‖) * q ^ j := by
    let D : ℕ := 2 ^ j
    have hD : 0 < D := by dsimp [D]; positivity
    have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
    have hcard : (I j).card = D := by
      change (Finset.Ico D (2 * D)).card = D
      rw [Nat.card_Ico]
      omega
    have ht (n : ℕ) (hn : n ∈ I j) :
        ‖T K n‖ ≤ ‖w K (2 * n) - w K (2 * n + 1)‖ * (D : ℝ) ^ (-s.re) +
          ‖s‖ * (D : ℝ) ^ (-s.re - 1) := by
      have hDn : D ≤ n := (Finset.mem_Ico.mp hn).1
      have h₂ : (D : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
        exact_mod_cast (show D ≤ 2 * n by omega)
      have ha : ‖a (2 * n)‖ ≤ (D : ℝ) ^ (-s.re) := calc
        _ = ((2 * n : ℕ) : ℝ) ^ (-s.re) := by
          simpa [a] using Complex.norm_cpow_eq_rpow_re_of_pos (hDr.trans_le h₂) (-s)
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos hDr h₂ (by linarith)
      have hd : ‖a (2 * n) - a (2 * n + 1)‖ ≤ ‖s‖ * (D : ℝ) ^ (-s.re - 1) := by
        simpa [a] using dyadic_cpow_step s (by linarith) hDr h₂
      have hid : T K n =
          (w K (2 * n) - w K (2 * n + 1)) * a (2 * n) +
          w K (2 * n + 1) * (a (2 * n) - a (2 * n + 1)) := by
        dsimp only [T]
        ring
      rw [hid]
      apply (norm_add_le _ _).trans
      simp only [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
        ((mul_le_mul (hw K _) hd (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hex : (D : ℝ) ^ (-s.re - 1) * (D : ℝ) = (D : ℝ) ^ (-s.re) := calc
      _ = (D : ℝ) ^ (-s.re - 1) * (D : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hDr, sub_add_cancel]
    have hpow : (D : ℝ) ^ (-s.re) = q ^ j := by
      simpa [D, q] using dyadic_rpow_two j (-s.re)
    calc
      ‖F K j‖ ≤ ∑ n ∈ I j, ‖T K n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ I j, (‖w K (2 * n) - w K (2 * n + 1)‖ * (D : ℝ) ^ (-s.re) +
          ‖s‖ * (D : ℝ) ^ (-s.re - 1)) := Finset.sum_le_sum ht
      _ = (∑ n ∈ I j, ‖w K (2 * n) - w K (2 * n + 1)‖) * (D : ℝ) ^ (-s.re) +
          ‖s‖ * ((D : ℝ) ^ (-s.re - 1) * (D : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, hcard, nsmul_eq_mul]
        ring
      _ ≤ 2 * (D : ℝ) ^ (-s.re) + ‖s‖ * ((D : ℝ) ^ (-s.re - 1) * (D : ℝ)) :=
        add_le_add_right (mul_le_mul_of_nonneg_right (hv K j) (Real.rpow_nonneg hDr.le _)) _
      _ = _ := by rw [hex, ← hpow]; ring
  have hlim (j : ℕ) : Tendsto (fun K => F K j) atTop (𝓝 (a (2 * 2 ^ j))) := by
    have ht (n : ℕ) (hn : n ∈ I j) :
        Tendsto (fun K => T K n) atTop (𝓝 (if n = 2 ^ j then a (2 * n) else 0)) := by
      have H := ((he j n hn).mul_const (a (2 * n))).sub ((ho j n hn).mul_const (a (2 * n + 1)))
      by_cases h : n = 2 ^ j <;> simpa [T, h] using H
    have hmem : 2 ^ j ∈ I j := by
      apply Finset.mem_Ico.mpr
      have hp : 0 < (2 : ℕ) ^ j := by positivity
      exact ⟨le_rfl, by omega⟩
    have H : Tendsto (fun K => ∑ n ∈ I j, T K n) atTop
        (𝓝 (∑ n ∈ I j, if n = 2 ^ j then a (2 * n) else 0)) := by
      first
      | exact tendsto_finset_sum _ ht
      | exact tendsto_finsetSum _ ht
    simpa [F, Finset.sum_ite_eq', hmem] using H
  change Tendsto (fun K => ∑' j, F K j) atTop (𝓝 (∑' j : ℕ, a (2 * 2 ^ j)))
  first
  | exact tendsto_tsum_of_dominated_convergence hsum hlim (Eventually.of_forall hbound)
  | exact tendsto_tsum_of_dominated_convergence _ hsum hlim (Eventually.of_forall hbound)
  | exact tendsto_tsum_of_dominated_convergence hsum hlim hbound
  | apply tendsto_tsum_of_dominated_convergence (bound := fun j : ℕ => (2 + ‖s‖) * q ^ j) <;>
      first | exact hsum | exact hlim | exact Eventually.of_forall hbound | exact hbound
```
