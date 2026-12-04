```lean
namespace MellinTruncation

noncomputable section

/-- The two Dirichlet indices are positive: `p = (m-1,n-1)` represents `mn`. -/
def indexProduct (p : ℕ × ℕ) : ℝ :=
  ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)

def tailMass {Y : ℕ} (T : ℝ) (a : Fin Y → Fin Y → ℕ × ℕ → ℂ)
    (p : ℕ × ℕ) : ℝ :=
  if T ^ (1001 / 1000 : ℝ) ≤ indexProduct p then
    ∑ h, ∑ k, ‖a h k p‖
  else 0

private def b (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)^2

private theorem b_nonneg (j : ℕ) : 0 ≤ b j := by
  unfold b
  positivity

private theorem b_sum (N : ℕ) : (∑ j ∈ Finset.range N, b j) ≤ 2 := by
  have h (n : ℕ) :
      (∑ j ∈ Finset.range n, b j) ≤ 2 - 2 / ((n : ℝ) + 1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      let x : ℝ := (n : ℝ) + 1
      have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hp : 0 < x := by linarith
      have hp' : 0 < x + 1 := by linarith
      have hs : 1 / x^2 ≤ 2 / x - 2 / (x + 1) := by
        calc
          _ ≤ 2 / (x * (x + 1)) := by
            apply (div_le_div_iff₀ (sq_pos_of_pos hp) (mul_pos hp hp')).mpr
            nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hx)]
          _ = _ := by field_simp [hp.ne', hp'.ne'] <;> ring
      rw [Finset.sum_range_succ, Nat.cast_succ]
      change (∑ j ∈ Finset.range n, b j) + 1 / x^2 ≤ 2 - 2 / (x + 1)
      change (∑ j ∈ Finset.range n, b j) ≤ 2 - 2 / x at ih
      linarith only [ih, hs]
  exact (h N).trans (sub_le_self _ (by positivity))

private theorem product_mass (s : Finset (ℕ × ℕ)) :
    (∑ p ∈ s, b p.1 * b p.2) ≤ 4 := by
  classical
  let f := fun p : ℕ × ℕ => max p.1 p.2
  let N := s.sup f + 1
  let R := Finset.range N
  have hsub : s ⊆ R.product R := by
    intro p hp
    have hh : max p.1 p.2 ≤ s.sup f := Finset.le_sup (f := f) hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left _ _).trans hh)),
       Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_right _ _).trans hh))⟩
  have hn : 0 ≤ ∑ j ∈ R, b j := Finset.sum_nonneg fun j _ => b_nonneg j
  calc
    _ ≤ ∑ p ∈ R.product R, b p.1 * b p.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => mul_nonneg (b_nonneg _) (b_nonneg _))
    _ = (∑ j ∈ R, b j) * (∑ j ∈ R, b j) := by
      simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (2 : ℝ) * 2 := mul_self_le_mul_self hn (b_sum N)
    _ = _ := by norm_num

private theorem cutoff_scale {T : ℝ} (ht : 0 < T) :
    T * (T ^ (499 / 1000 : ℝ))^2 * T^(4000 : ℕ) =
      (T ^ (1001 / 1000 : ℝ))^(3998 : ℕ) := by
  have h (r : ℝ) (k : ℕ) : (T ^ r)^k = T ^ (r * (k : ℝ)) := by
    rw [Real.rpow_mul ht.le, Real.rpow_natCast]
  rw [h (499 / 1000) 2, h (1001 / 1000) 3998]
  calc
    _ = T ^ ((1 + (499 / 1000 : ℝ) * (2 : ℕ)) + (4000 : ℕ)) := by
      simp only [Real.rpow_add ht, Real.rpow_one, Real.rpow_natCast]
    _ = _ := by congr 1 <;> norm_num

/-- A right-line bound of order `4000` suffices to discard `mn ≥ T^1.001`
absolutely, even without any decay from the four Dirichlet coefficients.
The bound is `4*C/T` per ordinate, after summing both mollifiers of length
at most `T^0.499`. -/
theorem right_line_tail {T C : ℝ} (ht : 0 < T) (hC : 0 ≤ C) {Y : ℕ}
    (hY : (Y : ℝ) ≤ T ^ (499 / 1000 : ℝ))
    (a : Fin Y → Fin Y → ℕ × ℕ → ℂ)
    (ha : ∀ h k p, T ^ (1001 / 1000 : ℝ) ≤ indexProduct p →
      ‖a h k p‖ ≤ C * (T / indexProduct p)^(4000 : ℕ)) :
    Summable (tailMass T a) ∧ (∑' p, tailMass T a p) ≤ 4 * C / T := by
  classical
  have hnon (p : ℕ × ℕ) : 0 ≤ tailMass T a p := by
    unfold tailMass
    split_ifs
    · exact Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun k _ => norm_nonneg _
    · exact le_rfl
  have point (p : ℕ × ℕ) :
      tailMass T a p ≤ (C / T) * (b p.1 * b p.2) := by
    unfold tailMass
    split_ifs with hp
    · let q := indexProduct p
      have hq : 0 < q := by dsimp [q, indexProduct]; positivity
      have hbudget : T * (Y : ℝ)^2 * T^(4000 : ℕ) ≤ q^(3998 : ℕ) := by
        calc
          _ ≤ T * (T ^ (499 / 1000 : ℝ))^2 * T^(4000 : ℕ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg Y) hY 2) ht.le)
              (pow_nonneg ht.le _)
          _ = _ := cutoff_scale ht
          _ ≤ q^(3998 : ℕ) := pow_le_pow_left₀ (Real.rpow_nonneg ht.le _) hp _
      have hratio : (Y : ℝ)^2 * (T / q)^(4000 : ℕ) ≤ 1 / (T * q^2) := by
        rw [div_pow, ← mul_div_assoc]
        apply (div_le_div_iff₀ (pow_pos hq _) (mul_pos ht (sq_pos_of_pos hq))).mpr
        rw [one_mul]
        calc
          _ = (T * (Y : ℝ)^2 * T^(4000 : ℕ)) * q^2 := by ac_rfl
          _ ≤ q^(3998 : ℕ) * q^2 := mul_le_mul_of_nonneg_right hbudget (sq_nonneg _)
          _ = _ := (pow_add q 3998 2).symm
      calc
        _ ≤ ∑ _h : Fin Y, ∑ _k : Fin Y, C * (T / q)^(4000 : ℕ) :=
          Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun k _ => ha h k p hp
        _ = C * ((Y : ℝ)^2 * (T / q)^(4000 : ℕ)) := by
          generalize (T / q)^(4000 : ℕ) = u
          simp [nsmul_eq_mul] <;> ring
        _ ≤ C * (1 / (T * q^2)) := mul_le_mul_of_nonneg_left hratio hC
        _ = _ := by
          have hm : 0 < (p.1 : ℝ) + 1 := by positivity
          have hn : 0 < (p.2 : ℝ) + 1 := by positivity
          dsimp only [q, indexProduct, b]
          field_simp [ht.ne', hm.ne', hn.ne'] <;> ring
    · exact mul_nonneg (div_nonneg hC ht.le) (mul_nonneg (b_nonneg _) (b_nonneg _))
  have hfinite (s : Finset (ℕ × ℕ)) : (∑ p ∈ s, tailMass T a p) ≤ 4 * C / T := by
    calc
      _ ≤ ∑ p ∈ s, (C / T) * (b p.1 * b p.2) := Finset.sum_le_sum fun p _ => point p
      _ = (C / T) * (∑ p ∈ s, b p.1 * b p.2) := (Finset.mul_sum ..).symm
      _ ≤ (C / T) * 4 := mul_le_mul_of_nonneg_left (product_mass s) (div_nonneg hC ht.le)
      _ = _ := by ring
  have hs : Summable (tailMass T a) := by
    first
    | exact summable_of_sum_le hnon hfinite
    | exact summable_of_sum_le hnon (4 * C / T) hfinite
    | exact Real.summable_of_sum_le hnon hfinite
    | exact Real.summable_of_sum_le hnon (4 * C / T) hfinite
    | exact?
  exact ⟨hs, le_of_tendsto hs.hasSum (Filter.Eventually.of_forall hfinite)⟩

end
end MellinTruncation
```
