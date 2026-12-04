```lean
namespace EscapeDyadic

theorem envelope (d ρ : ℝ) (hd : 0 ≤ d) (hρ : ρ < 1)
    (h t a : ℕ → ℝ) (n : ℕ) (hh : ∀ i, 0 ≤ h i) (ht : ∀ i, 0 ≤ t i)
    (step : ∀ i, h (i+1) = 2*h i) (decay : ∀ i, t (i+1) = ρ*t i)
    (cross : ∀ i, d ≤ h i → t i ≤ d)
    (small : ∀ i < n, a i ≤ h i) (large : ∀ i < n, a i ≤ t i) :
    (∑ i ∈ Finset.range n, a i) ≤ (2 + 1/(1-ρ))*d := by
  let cap := 2*d + d/(1-ρ)
  let B (i : ℕ) := if h i ≤ d then h i else cap - t i/(1-ρ)
  have den : 0 < 1-ρ := sub_pos.mpr hρ
  have caplo : 2*d ≤ cap := by
    dsimp [cap]
    linarith only [div_nonneg hd den.le]
  have high (i : ℕ) (hi : d ≤ h i) : 2*d ≤ cap - t i/(1-ρ) := by
    dsimp [cap]
    linarith only [div_le_div_of_nonneg_right (cross i hi) den.le]
  have base : 0 ≤ B 0 := by
    dsimp [B]
    split_ifs with hi
    · exact hh 0
    · linarith only [hd, high 0 (le_of_not_ge hi)]
  have paid (m : ℕ) (hm : m ≤ n) : (∑ i ∈ Finset.range m, a i) ≤ B m := by
    induction m with
    | zero => simpa using base
    | succ m ih =>
      have lt : m < n := by omega
      have prev := ih lt.le
      rw [Finset.sum_range_succ]
      by_cases last : h (m+1) ≤ d
      · have first : h m ≤ d := by linarith only [step m, last, hh m]
        simp only [B, if_pos first] at prev
        simp only [B, if_pos last]
        linarith only [prev, small m lt, step m]
      · simp only [B, if_neg last]
        by_cases first : h m ≤ d
        · simp only [B, if_pos first] at prev
          linarith only [prev, small m lt, first, high (m+1) (le_of_not_ge last)]
        · simp only [B, if_neg first] at prev
          have pay : t m/(1-ρ) - t (m+1)/(1-ρ) = t m := by
            rw [decay]
            field_simp [den.ne']
            <;> ring
          linarith only [prev, pay, large m lt]
  have top : B n ≤ cap := by
    dsimp [B]
    split_ifs with hi
    · linarith only [hi, hd, caplo]
    · linarith only [div_nonneg (ht n) den.le]
  calc
    _ ≤ B n := paid n le_rfl
    _ ≤ cap := top
    _ = _ := by dsimp [cap]; ring

theorem scalar_glue {X : Type*} [PseudoMetricSpace X]
    (p : ℝ) (hp : 1 < p) (h : ℕ → ℝ) (hh : ∀ i, 0 < h i)
    (step : ∀ i, h (i+1) = 2*h i) (n : ℕ) (G : ℕ → X → ℝ)
    (osc : ∀ i < n, ∀ x y, |G i x - G i y| ≤ h i)
    (smooth : ∀ i < n, ∀ x y, |G i x - G i y| ≤ dist x y ^ p / h i ^ (p-1)) :
    ∀ x y, |(∑ i ∈ Finset.range n, G i x) - (∑ i ∈ Finset.range n, G i y)| ≤
      (2 + 1/(1-(2:ℝ)^(1-p))) * dist x y := by
  intro x y
  let d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  let ρ := (2:ℝ)^(1-p)
  have hρ : ρ < 1 := calc
    (2:ℝ)^(1-p) < (2:ℝ)^(0:ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    _ = 1 := Real.rpow_zero _
  let t (i : ℕ) := d^p / h i ^ (p-1)
  have ht (i : ℕ) : 0 ≤ t i :=
    div_nonneg (Real.rpow_nonneg hd _) (Real.rpow_nonneg (hh i).le _)
  have decay (i : ℕ) : t (i+1) = ρ*t i := by
    dsimp [t, ρ]
    rw [step, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (hh i).le,
      show 1-p = -(p-1) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    have A := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (p-1)).ne'
    have B := (Real.rpow_pos_of_pos (hh i) (p-1)).ne'
    field_simp [A, B]
    <;> ring
  have cross (i : ℕ) (hi : d ≤ h i) : t i ≤ d := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (hh i) _)).mpr
    rcases eq_or_lt_of_le hd with hz | hpos
    · rw [← hz, Real.zero_rpow (by linarith : p ≠ 0), zero_mul]
    · calc
        d^p = d^((1:ℝ)+(p-1)) := by rw [show (1:ℝ)+(p-1) = p by ring]
        _ = d*d^(p-1) := by rw [Real.rpow_add hpos, Real.rpow_one]
        _ ≤ d*h i^(p-1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd hi (by linarith)) hd
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  exact envelope d ρ hd hρ h t (fun i => |G i x - G i y|) n
    (fun i => (hh i).le) ht step decay cross
    (fun i hi => osc i hi x y) (fun i hi => smooth i hi x y)

end EscapeDyadic
```
