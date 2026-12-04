```lean
open scoped BigOperators

def bdWheelSeeds : Finset (ℕ × ℕ) :=
  ((Finset.range 36).product (Finset.range 36)).filter fun p =>
    (¬ 4 ∣ (p.1 + 1) * (p.2 + 1)) ∧ (¬ 9 ∣ (p.1 + 1) * (p.2 + 1))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bdWheelSeeds_card : bdWheelSeeds.card = 480 := by decide +kernel

theorem bd_wheel_pair_count (L : ℕ) :
    480 * L^2 ≤
      (((Finset.Icc 1 (36*L)).product (Finset.Icc 1 (36*L))).filter
        (fun p : ℕ × ℕ => (¬ 4 ∣ p.1*p.2) ∧ (¬ 9 ∣ p.1*p.2))).card := by
  classical
  let B := (Finset.range L).product (Finset.range L)
  let f : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ :=
    fun p => (36*p.1.1 + p.2.1 + 1, 36*p.1.2 + p.2.2 + 1)
  have bounds {i j : ℕ} (h : (i,j) ∈ bdWheelSeeds) : i < 36 ∧ j < 36 := by
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h).1
    exact ⟨Finset.mem_range.mp hi, Finset.mem_range.mp hj⟩
  have inj : Set.InjOn f (↑(B.product bdWheelSeeds) : Set _) := by
    rintro ⟨⟨c,d⟩,⟨i,j⟩⟩ hx ⟨⟨e,g⟩,⟨v,w⟩⟩ hy he
    obtain ⟨hi,hj⟩ := bounds (Finset.mem_product.mp hx).2
    obtain ⟨hv,hw⟩ := bounds (Finset.mem_product.mp hy).2
    have h₁ : 36*c+i+1 = 36*e+v+1 := congrArg Prod.fst he
    have h₂ : 36*d+j+1 = 36*g+w+1 := congrArg Prod.snd he
    exact Prod.ext (Prod.ext (by omega : c = e) (by omega : d = g))
      (Prod.ext (by omega : i = v) (by omega : j = w))
  have sub : (B.product bdWheelSeeds).image f ⊆
      ((Finset.Icc 1 (36*L)).product (Finset.Icc 1 (36*L))).filter
        (fun p : ℕ × ℕ => (¬ 4 ∣ p.1*p.2) ∧ (¬ 9 ∣ p.1*p.2)) := by
    intro p hp
    obtain ⟨⟨⟨c,d⟩,⟨i,j⟩⟩, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hcd, hij⟩ := Finset.mem_product.mp hx
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
    obtain ⟨hi,hj⟩ := bounds hij
    have hc' : c < L := Finset.mem_range.mp hc
    have hd' : d < L := Finset.mem_range.mp hd
    have hs : (¬ 4 ∣ (i+1)*(j+1)) ∧ (¬ 9 ∣ (i+1)*(j+1)) :=
      (Finset.mem_filter.mp hij).2
    have keep (q : ℕ) (h₁ : Nat.ModEq q (36*c+i+1) (i+1))
        (h₂ : Nat.ModEq q (36*d+j+1) (j+1)) (h : ¬ q ∣ (i+1)*(j+1)) :
        ¬ q ∣ (36*c+i+1)*(36*d+j+1) := by
      intro hq
      have he : ((36*c+i+1)*(36*d+j+1)) % q = ((i+1)*(j+1)) % q := h₁.mul h₂
      exact h (Nat.dvd_iff_mod_eq_zero.mpr (he.symm.trans (Nat.dvd_iff_mod_eq_zero.mp hq)))
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by change 1 ≤ 36*c+i+1; omega, by change 36*c+i+1 ≤ 36*L; omega⟩,
         Finset.mem_Icc.mpr ⟨by change 1 ≤ 36*d+j+1; omega, by change 36*d+j+1 ≤ 36*L; omega⟩⟩
    · constructor
      · apply keep 4 _ _ hs.1 <;> change _ % 4 = _ % 4 <;> omega
      · apply keep 9 _ _ hs.2 <;> change _ % 9 = _ % 9 <;> omega
  calc
    480 * L^2 = (B.product bdWheelSeeds).card := by
      change 480 * L^2 = (((Finset.range L ×ˢ Finset.range L) ×ˢ bdWheelSeeds)).card
      rw [Finset.card_product, Finset.card_product, Finset.card_range, bdWheelSeeds_card]
      ring
    _ = ((B.product bdWheelSeeds).image f).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ _ := Finset.card_le_card sub

theorem bd_odd_square_sieve_budget (N : ℕ) :
    (∑ j ∈ Finset.range N, 1 / (5 + 2*(j:ℝ))^2) ≤ 37/300 := by
  have tail (M : ℕ) :
      (∑ j ∈ Finset.range M, 1 / (7 + 2*(j:ℝ))^2) ≤
        1/12 - 1/(2*(6 + 2*(M:ℝ))) := by
    induction M with
    | zero => norm_num
    | succ m ih =>
      let y : ℝ := 6 + 2*(m:ℝ)
      have hy : 0 < y := by dsimp [y]; positivity
      have hy2 : 0 < y+2 := by positivity
      have hstep : 1/(y+1)^2 ≤ 1/(2*y) - 1/(2*(y+2)) := calc
        _ ≤ 1/(y*(y+2)) := one_div_le_one_div_of_le (mul_pos hy hy2) (by linarith)
        _ = _ := by field_simp [hy.ne', hy2.ne'] <;> ring
      rw [Finset.sum_range_succ, Nat.cast_succ,
        show 7 + 2*(m:ℝ) = y+1 by dsimp [y]; ring,
        show 6 + 2*((m:ℝ)+1) = y+2 by dsimp [y]; ring]
      change _ ≤ 1/12 - 1/(2*y) at ih
      linarith only [ih, hstep]
  cases N with
  | zero => norm_num
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero,
      show ∀ x : ℝ, 5 + 2*(x+1) = 7+2*x by intro x; ring]
    have h := (tail n).trans (sub_le_self _ (by positivity))
    linarith only [h]
```
