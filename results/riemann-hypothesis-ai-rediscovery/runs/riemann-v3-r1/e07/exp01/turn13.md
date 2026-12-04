```lean
open scoped BigOperators

theorem bd_primitive_wheel_cover {X a b : ℕ}
    (ha : a ∈ Finset.Icc 1 X) (hb : b ∈ Finset.Icc 1 X)
    (h4 : ¬ 4 ∣ a*b) (h9 : ¬ 9 ∣ a*b) (hns : ¬ Squarefree (a*b)) :
    ∃ j < X, Nat.Prime (5+2*j) ∧ (5+2*j)^2 ∣ a*b := by
  change ¬ ∀ r : ℕ, r*r ∣ a*b → IsUnit r at hns
  push Not at hns
  obtain ⟨r, hr, hru⟩ := hns
  have hr1 : r ≠ 1 := by rintro rfl; exact hru isUnit_one
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
  have hs : p^2 ∣ a*b := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul hpr hpr).trans hr
  have hn2 : ¬ 2 ∣ p := by
    intro h
    apply h4
    exact (show 4 ∣ p^2 by simpa only [pow_two] using Nat.mul_dvd_mul h h).trans hs
  have hn3 : p ≠ 3 := by rintro rfl; exact h9 hs
  have hodd : p % 2 ≠ 0 := fun h => hn2 (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hmin := hp.two_le
  have hpx : p ≤ X := by
    have hd : p ∣ a*b := (show p ∣ p^2 by rw [pow_two]; exact dvd_mul_right _ _).trans hs
    rcases hp.dvd_mul.mp hd with h | h
    · exact (Nat.le_of_dvd (Finset.mem_Icc.mp ha).1 h).trans (Finset.mem_Icc.mp ha).2
    · exact (Nat.le_of_dvd (Finset.mem_Icc.mp hb).1 h).trans (Finset.mem_Icc.mp hb).2
  have he : 5 + 2*((p-5)/2) = p := by omega
  exact ⟨(p-5)/2, by omega, he.symm ▸ hp, he.symm ▸ hs⟩

theorem bd_primitive_density (X : ℕ) (C : ℕ → Finset (ℕ × ℕ))
    (hcover : ∀ {p a b : ℕ}, Nat.Prime p → a ∈ Finset.Icc 1 X →
      b ∈ Finset.Icc 1 X → p^2 ∣ a*b → (a,b) ∈ C p)
    (hwheel : (10/27 : ℝ) * (X:ℝ)^2 ≤
      ((((Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)).filter
        (fun p : ℕ × ℕ => (¬ 4 ∣ p.1*p.2) ∧ (¬ 9 ∣ p.1*p.2))).card : ℝ))
    (hbudget : (((Finset.range X).biUnion (fun j => C (5+2*j))).card : ℝ) ≤
      (37/100 : ℝ)*(X:ℝ)^2) :
    (X:ℝ)^2 / 2700 ≤ ((((Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)).filter
      (fun p : ℕ × ℕ => Squarefree (p.1*p.2))).card : ℝ) := by
  classical
  let T := Finset.Icc 1 X ×ˢ Finset.Icc 1 X
  let W := T.filter (fun p : ℕ × ℕ => (¬ 4 ∣ p.1*p.2) ∧ (¬ 9 ∣ p.1*p.2))
  let G := T.filter (fun p : ℕ × ℕ => Squarefree (p.1*p.2))
  let B := (Finset.range X).biUnion (fun j => C (5+2*j))
  have sub : W ⊆ G ∪ B := by
    rintro ⟨a,b⟩ hw
    obtain ⟨hab, h4, h9⟩ := Finset.mem_filter.mp hw
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    by_cases hs : Squarefree (a*b)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hab,hs⟩)
    · obtain ⟨j,hj,hp,hd⟩ := bd_primitive_wheel_cover ha hb h4 h9 hs
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_range.mpr hj, hcover hp ha hb hd⟩)
  have hc : W.card ≤ G.card + B.card :=
    (Finset.card_le_card sub).trans (Finset.card_union_le G B)
  have hc' : (W.card:ℝ) ≤ (G.card:ℝ) + (B.card:ℝ) := by exact_mod_cast hc
  change _ ≤ (W.card:ℝ) at hwheel
  change (B.card:ℝ) ≤ _ at hbudget
  change _ ≤ (G.card:ℝ)
  linarith only [hc', hwheel, hbudget]

theorem bd_primitive_shell_count (L : ℕ) (X : ℕ) (hX : X = 21600*L)
    (hwide : (X:ℝ)^2 / 2700 ≤ ((((Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)).filter
      (fun p : ℕ × ℕ => Squarefree (p.1*p.2))).card : ℝ)) :
    86400*(L:ℝ)^2 ≤ ((((Finset.Ioc (2*L) X) ×ˢ (Finset.Ioc (2*L) X)).filter
      (fun p : ℕ × ℕ => Squarefree (p.1*p.2))).card : ℝ) := by
  classical
  let U := Finset.Icc 1 X
  let S := Finset.Icc 1 (2*L)
  let V := Finset.Ioc (2*L) X
  let A := (U ×ˢ U).filter (fun p : ℕ × ℕ => Squarefree (p.1*p.2))
  let G := (V ×ˢ V).filter (fun p : ℕ × ℕ => Squarefree (p.1*p.2))
  have sub : A ⊆ ((S ×ˢ U) ∪ (U ×ˢ S)) ∪ G := by
    rintro ⟨a,b⟩ h
    obtain ⟨hab,hs⟩ := Finset.mem_filter.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨ha1,haX⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1,hbX⟩ := Finset.mem_Icc.mp hb
    by_cases h₁ : a ≤ 2*L
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha1,h₁⟩,hb⟩))
    by_cases h₂ : b ≤ 2*L
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨ha,Finset.mem_Icc.mpr ⟨hb1,h₂⟩⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Ioc.mpr ⟨lt_of_not_ge h₁,haX⟩, Finset.mem_Ioc.mpr ⟨lt_of_not_ge h₂,hbX⟩⟩,hs⟩)
  have hc : A.card ≤ (2*L)*X + X*(2*L) + G.card := calc
    _ ≤ ((S ×ˢ U) ∪ (U ×ˢ S)).card + G.card :=
      (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    _ ≤ ((S ×ˢ U).card + (U ×ˢ S).card) + G.card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = _ := by simp [S,U,Finset.card_product,Nat.card_Icc]
  have hc' : (A.card:ℝ) ≤ (2*(L:ℝ))*X + (X:ℝ)*(2*(L:ℝ)) + (G.card:ℝ) := by
    exact_mod_cast hc
  have hx : (X:ℝ) = 21600*(L:ℝ) := by exact_mod_cast hX
  change _ ≤ (A.card:ℝ) at hwide
  rw [hx] at hc' hwide
  change _ ≤ (G.card:ℝ)
  linarith only [hc',hwide]
```
