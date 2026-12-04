```lean
namespace ThreeLayerGrowth

open scoped Pointwise
open Problem.CollisionCover

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- An equality case in one outgoing layer forces growth in the other:
otherwise a two-step return translates a nonempty proper set into itself
by a nonzero group element. -/
private theorem spill {I : Type} (A T : I → I → Finset G)
    (cd : ∀ s t : Finset G, s.Nonempty → t.Nonempty → (∃ z, z ∉ s + t) →
      s.card + t.card ≤ (s + t).card + 1)
    (direct : ∀ i j, A i j ⊆ T i j)
    (step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j)
    (full : ∀ {i j}, i ≠ j → (A i j).Nonempty)
    (ori : ∀ {i j a b}, a ∈ A i j → b ∈ A j i → a + b ≠ 0)
    (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) :
    (A i j).card + (A i k).card < (T i j).card + (T i k).card := by
  by_contra! hn
  have dj := Finset.card_le_card (direct i j)
  have dk := Finset.card_le_card (direct i k)
  have ej : A i j = T i j := Finset.eq_of_subset_of_card_le (direct i j) (by omega)
  have ek : A i k = T i k := Finset.eq_of_subset_of_card_le (direct i k) (by omega)
  obtain ⟨c, hc⟩ := full hjk
  obtain ⟨d, hd⟩ := full hjk.symm
  obtain ⟨e, he⟩ := full hij.symm
  have ne : c + d ≠ 0 := ori hc hd
  have outside : -e ∉ A i j := fun hh => ori hh he (neg_add_cancel e)
  let D : Finset G := {0, c + d}
  have sub : A i j + D ⊆ A i j := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    have h : b = 0 ∨ b = c + d := by simpa [D] using hb
    rcases h with rfl | rfl
    · simpa using ha
    · have h₁ : a + c ∈ A i k := ek.symm ▸ step ha hc
      rw [ej, ← add_assoc]
      exact step h₁ hd
  have cnt : D.card = 2 := by simp [D, ne, Ne.symm ne]
  have lower := cd (A i j) D (full hij) (by exact ⟨0, by simp [D]⟩)
    ⟨-e, fun h => outside (sub h)⟩
  have upper := Finset.card_le_card sub
  omega

/-- For three independent translation layers, the Cauchy–Davenport bound
suffices for *all* layer widths. The signed layer matrix has nonpositive
quadratic form on every nonnegative vector, not just on the all-ones vector. -/
theorem three_layer_quadratic (A T : Fin 3 → Fin 3 → Finset G)
    (cd : ∀ s t : Finset G, s.Nonempty → t.Nonempty → (∃ z, z ∉ s + t) →
      s.card + t.card ≤ (s + t).card + 1)
    (diag : ∀ i, A i i = ∅)
    (direct : ∀ i j, A i j ⊆ T i j)
    (step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j)
    (full : ∀ {i j}, i ≠ j → (A i j).Nonempty)
    (ori : ∀ {i j a b}, a ∈ A i j → b ∈ A j i → a + b ≠ 0)
    (x : Fin 3 → ℤ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i, x i * ∑ j, gap A T i j * x j) ≤ 0 := by
  have back : ∀ {i k j : Fin 3} {a b : G},
      a ∈ A k i → b ∈ A j k → a + b ∈ T j i := by
    intro i k j a b ha hb
    simpa only [add_comm a b] using step hb ha
  have pair (i j : Fin 3) (hne : i ≠ j) :
      (A i j).card + (A j i).card ≤ (T i i).card + 1 := by
    have sub : A i j + A j i ⊆ T i i := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
      exact step ha hb
    have miss : (0 : G) ∉ A i j + A j i := by
      intro hz
      obtain ⟨a, ha, b, hb, he⟩ := Finset.mem_add.mp hz
      exact ori ha hb he
    exact (cd _ _ (full hne) (full hne.symm) ⟨0, miss⟩).trans
      (Nat.add_le_add_right (Finset.card_le_card sub) 1)
  let w (i j : Fin 3) : ℤ := max 0 (gap A T i j + gap A T j i)
  have budget (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      w i j + w i k ≤ 2 * ((T i i).card : ℤ) := by
    have p := pair i j hij
    have q := pair i k hik
    have a := Finset.card_pos.mpr (full hij)
    have b := Finset.card_pos.mpr (full hij.symm)
    have o := spill A T cd direct @step @full @ori i j k hij hjk
    have n := spill (fun u v => A v u) (fun u v => T v u) cd
      (fun u v => direct v u) @back (fun h => full h.symm)
      (fun ha hb => ori ha hb) i j k hij hjk
    have d₁ := Finset.card_le_card (direct i j)
    have d₂ := Finset.card_le_card (direct j i)
    have d₃ := Finset.card_le_card (direct i k)
    have d₄ := Finset.card_le_card (direct k i)
    dsimp only at n
    simp only [w, gap, max_def]
    split_ifs <;> omega
  have weighted (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      (w i j + w i k) * (x i)^2 ≤ (-2 * gap A T i i) * (x i)^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hb := budget i j k hij hik hjk
    have e : gap A T i i = -((T i i).card : ℤ) := by simp [gap, diag]
    rw [e]
    linarith
  have cross (i j : Fin 3) :
      2 * ((gap A T i j + gap A T j i) * x i * x j) ≤
        w i j * ((x i)^2 + (x j)^2) := by
    have h₁ : gap A T i j + gap A T j i ≤ w i j := le_max_right _ _
    have h₂ : 0 ≤ w i j := le_max_left _ _
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg (hx i) (hx j)),
      mul_nonneg h₂ (sq_nonneg (x i - x j))]
  have symm (i j : Fin 3) : w i j = w j i := by simp only [w, add_comm]
  have s₀ := weighted 0 1 2 (by decide) (by decide) (by decide)
  have s₁ := weighted 1 0 2 (by decide) (by decide) (by decide)
  have s₂ := weighted 2 0 1 (by decide) (by decide) (by decide)
  rw [symm 1 0] at s₁
  rw [symm 2 0, symm 2 1] at s₂
  simp only [Fin.sum_univ_three]
  nlinarith only [s₀, s₁, s₂, cross 0 1, cross 0 2, cross 1 2]

end ThreeLayerGrowth
```
