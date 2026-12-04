```lean
open scoped BigOperators

def bdMultiples (X q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n => q ∣ n)

theorem bd_multiples_count (X q : ℕ) (hq : 0 < q) :
    (bdMultiples X q).card ≤ X / q := by
  let S := (Finset.Icc 1 (X/q)).image (fun k : ℕ => q*k)
  have hsub : bdMultiples X q ⊆ S := by
    intro n hn
    obtain ⟨hnI, k, rfl⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hnI
    have hk : 1 ≤ k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this] at hl
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
      ⟨hk, (Nat.le_div_iff_mul_le hq).2 (by simpa only [Nat.mul_comm k q] using hu)⟩, rfl⟩
  calc
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (X/q)).card := Finset.card_image_le
    _ = _ := by simp [Nat.card_Icc]

def bdSieveCross (X p : ℕ) : Finset (ℕ × ℕ) :=
  ((bdMultiples X (p^2) ×ˢ Finset.Icc 1 X) ∪
   (Finset.Icc 1 X ×ˢ bdMultiples X (p^2))) ∪
   (bdMultiples X p ×ˢ bdMultiples X p)

theorem bd_cross_count (X p : ℕ) (hp : 0 < p) :
    ((bdSieveCross X p).card : ℝ) ≤ 3 * (X:ℝ)^2 / (p:ℝ)^2 := by
  let U := Finset.Icc 1 X
  let A := bdMultiples X (p^2)
  let B := bdMultiples X p
  have hc : (bdSieveCross X p).card ≤ A.card*U.card + U.card*A.card + B.card*B.card := by
    calc
      _ ≤ ((A ×ˢ U) ∪ (U ×ˢ A)).card + (B ×ˢ B).card := Finset.card_union_le _ _
      _ ≤ ((A ×ˢ U).card + (U ×ˢ A).card) + (B ×ˢ B).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = _ := by simp only [Finset.card_product]
  have hu : U.card = X := by simp [U, Nat.card_Icc]
  rw [hu] at hc
  have ht (q : ℕ) (hq : 0 < q) : ((bdMultiples X q).card : ℝ) ≤ (X:ℝ)/(q:ℝ) := by
    apply (le_div_iff₀ (show 0 < (q:ℝ) by exact_mod_cast hq)).2
    exact_mod_cast (Nat.mul_le_mul_right q (bd_multiples_count X q hq)).trans
      (Nat.div_mul_le_self X q)
  have ha : (A.card : ℝ) ≤ (X:ℝ)/(p:ℝ)^2 := by
    simpa only [A, Nat.cast_pow] using ht (p^2) (pow_pos hp 2)
  have hb : (B.card : ℝ) ≤ (X:ℝ)/(p:ℝ) := ht p hp
  have hpr : 0 < (p:ℝ) := by exact_mod_cast hp
  calc
    _ ≤ (A.card:ℝ)*X + (X:ℝ)*A.card + (B.card:ℝ)*B.card := by exact_mod_cast hc
    _ ≤ ((X:ℝ)/(p:ℝ)^2)*X + (X:ℝ)*((X:ℝ)/(p:ℝ)^2) + ((X:ℝ)/(p:ℝ))*((X:ℝ)/(p:ℝ)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg X))
        (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg X)))
        (mul_le_mul hb hb (Nat.cast_nonneg _) (by positivity))
    _ = _ := by field_simp [hpr.ne'] <;> ring

theorem bd_prime_square_cross {X p a b : ℕ} (hp : Nat.Prime p)
    (ha : a ∈ Finset.Icc 1 X) (hb : b ∈ Finset.Icc 1 X)
    (h : p^2 ∣ a*b) : (a,b) ∈ bdSieveCross X p := by
  by_cases hpa : p ∣ a
  · by_cases hpb : p ∣ b
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨ha,hpa⟩, Finset.mem_filter.mpr ⟨hb,hpb⟩⟩)
    · have hcop : Nat.Coprime (p^2) b := (hp.coprime_iff_not_dvd.mpr hpb).pow_left 2
      have hd : p^2 ∣ a := by
        first | exact hcop.dvd_of_dvd_mul_right h
              | exact hcop.dvd_of_dvd_mul_left (by simpa [Nat.mul_comm] using h)
              | exact?
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨ha,hd⟩,hb⟩))
  · have hcop : Nat.Coprime (p^2) a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left 2
    have hd : p^2 ∣ b := by
      first | exact hcop.dvd_of_dvd_mul_left h
            | exact hcop.dvd_of_dvd_mul_right (by simpa [Nat.mul_comm] using h)
            | exact?
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr
      ⟨ha,Finset.mem_filter.mpr ⟨hb,hd⟩⟩))

theorem bd_large_square_cross_budget (X : ℕ)
    (htail : (∑ j ∈ Finset.range X, 1/(5+2*(j:ℝ))^2) ≤ 37/300) :
    (((Finset.range X).biUnion (fun j => bdSieveCross X (5+2*j))).card : ℝ) ≤
      (37/100 : ℝ) * (X:ℝ)^2 := by
  have hc : ((Finset.range X).biUnion (fun j => bdSieveCross X (5+2*j))).card ≤
      ∑ j ∈ Finset.range X, (bdSieveCross X (5+2*j)).card := Finset.card_biUnion_le
  calc
    _ ≤ ∑ j ∈ Finset.range X, ((bdSieveCross X (5+2*j)).card:ℝ) := by exact_mod_cast hc
    _ ≤ ∑ j ∈ Finset.range X, (3*(X:ℝ)^2) * (1/(5+2*(j:ℝ))^2) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_one_div] using
        bd_cross_count X (5+2*j) (by omega)
    _ = (3*(X:ℝ)^2) * ∑ j ∈ Finset.range X, 1/(5+2*(j:ℝ))^2 := by rw [Finset.mul_sum]
    _ ≤ (3*(X:ℝ)^2)*(37/300) := mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by ring
```
