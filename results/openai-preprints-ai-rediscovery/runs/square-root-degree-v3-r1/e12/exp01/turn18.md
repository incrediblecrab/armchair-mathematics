```lean
namespace PackingTilt

private theorem masked_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (g : ι → ℝ) :
    (∏ i, if i ∈ s then g i else 1) = ∏ i ∈ s, g i := by
  calc
    _ = ∏ i ∈ s, (if i ∈ s then g i else 1) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ s)
      intro i _ hi
      exact if_neg hi
    _ = _ := Finset.prod_congr rfl (fun i hi => if_pos hi)

theorem product_capacity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : κ → Finset ι) (b : κ → Cube ι)
    (disj : ∀ k l, k ≠ l → ∃ i ∈ S k, i ∈ S l ∧ b k i ≠ b l i)
    (p : Bool → ℝ) (hp : ∀ v, 0 ≤ p v) (prob : (∑ v, p v) = 1) :
    (∑ k, ∏ i ∈ S k, p (b k i)) ≤ 1 := by
  classical
  let hit (k : κ) (x : Cube ι) := ∀ i ∈ S k, x i = b k i
  let mass (x : Cube ι) := ∏ i, p (x i)
  have total : (∑ x, mass x) = 1 := by
    calc
      _ = ∏ _i : ι, ∑ v, p v := by rw [Fintype.prod_sum]
      _ = _ := by simp [prob]
  have row (k : κ) : (∏ i ∈ S k, p (b k i)) =
      ∑ x : Cube ι, if hit k x then mass x else 0 := by
    let w (i : ι) (v : Bool) :=
      if i ∈ S k then (if v = b k i then p v else 0) else p v
    have coord (i : ι) : (∑ v, w i v) = if i ∈ S k then p (b k i) else 1 := by
      by_cases h : i ∈ S k <;> simp [w, h, prob]
    calc
      _ = ∏ i, ∑ v, w i v := by simp only [coord, masked_product]
      _ = ∑ x : Cube ι, ∏ i, w i (x i) := by rw [Fintype.prod_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : hit k x
        · rw [if_pos h]
          apply Finset.prod_congr rfl
          intro i _
          by_cases hi : i ∈ S k
          · simp [w, hi, h i hi]
          · simp [w, hi]
        · rw [if_neg h]
          change ¬ ∀ i ∈ S k, x i = b k i at h
          push_neg at h
          obtain ⟨i, hi, hne⟩ := h
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w, hi, hne])
  have point (x : Cube ι) : (∑ k, if hit k x then mass x else 0) ≤ mass x := by
    by_cases h : ∃ k, hit k x
    · obtain ⟨k, hk⟩ := h
      rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro l _ hl
        apply if_neg
        intro hh
        obtain ⟨i, hi, hj, hne⟩ := disj l k hl
        exact hne ((hh i hi).symm.trans (hk i hj))
      · simp
    · push_neg at h
      simpa [h, mass] using (Finset.prod_nonneg (s := Finset.univ)
        (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hp (x i)))
  calc
    _ = ∑ x : Cube ι, ∑ k, if hit k x then mass x else 0 := by
      simp only [row]
      exact Finset.sum_comm
    _ ≤ ∑ x, mass x := Finset.sum_le_sum fun x _ => point x
    _ = _ := total

theorem tilted_gain {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : κ → Finset ι) (b : κ → Cube ι)
    (disj : ∀ k l, k ≠ l → ∃ i ∈ S k, i ∈ S l ∧ b k i ≠ b l i)
    (d : ℕ) (width : ∀ k, (S k).card ≤ d) (t s : ℝ) :
    t * (∑ k, (2 : ℝ)⁻¹ ^ (S k).card * ((∑ i ∈ S k, sign (b k i)) + s)) ≤
      ((Real.exp t + Real.exp (-t)) / 2)^d * Real.exp (t*s-1) := by
  classical
  let c := (Real.exp t + Real.exp (-t)) / 2
  have hc : 1 ≤ c := by
    dsimp [c]
    linarith only [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
  have hc0 : 0 < c := by linarith
  let p (v : Bool) : ℝ := (if v then Real.exp (-t) else Real.exp t) / (2*c)
  have hp (v : Bool) : 0 ≤ p v := by cases v <;> dsimp [p] <;> positivity
  have prob : (∑ v, p v) = 1 := by
    rw [Fintype.sum_bool]
    dsimp only [p, Bool.false_eq_true, ↓reduceIte]
    rw [← add_div]
    apply (div_eq_iff (by positivity : (2*c : ℝ) ≠ 0)).2
    dsimp [c]
    ring
  have cap := product_capacity S b disj p hp prob
  let w (k : κ) := (2 : ℝ)⁻¹ ^ (S k).card
  let Δ (k : κ) := ∑ i ∈ S k, sign (b k i)
  have bit (v : Bool) : p v * c = (2 : ℝ)⁻¹ * Real.exp (t * sign v) := by
    cases v <;> simp [p, sign] <;> field_simp [hc0.ne'] <;> ring
  have convertRow (k : κ) :
      (∏ i ∈ S k, p (b k i)) * c^(S k).card = w k * Real.exp (t*Δ k) := by
    calc
      _ = ∏ i ∈ S k, (p (b k i) * c) := by simp [Finset.prod_mul_distrib]
      _ = _ := by
        simp only [bit, Finset.prod_mul_distrib, Finset.prod_const, w, Δ,
          Finset.mul_sum, Real.exp_sum]
  have mgf : (∑ k, w k * Real.exp (t*Δ k)) ≤ c^d := by
    calc
      _ = ∑ k, (∏ i ∈ S k, p (b k i)) * c^(S k).card :=
        Finset.sum_congr rfl fun k _ => (convertRow k).symm
      _ ≤ ∑ k, (∏ i ∈ S k, p (b k i)) * c^d := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (width k))
          (Finset.prod_nonneg fun i _ => hp (b k i))
      _ ≤ 1*c^d := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right cap (by positivity)
      _ = _ := one_mul _
  change t * (∑ k, w k * (Δ k + s)) ≤ c^d * Real.exp (t*s-1)
  calc
    _ = ∑ k, w k * (t*(Δ k+s)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k, (w k * Real.exp (t*Δ k)) * Real.exp (t*s-1) := by
      apply Finset.sum_le_sum
      intro k _
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [w]; positivity)
      linarith only [Real.add_one_le_exp (t * Δ k + (t*s-1)),
        (show t * (Δ k + s) = t * Δ k + t*s by ring)]
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right mgf (Real.exp_pos _).le

end PackingTilt
```
