```lean
namespace LayerCompetition

theorem cross_count {J K : Type} [DecidableEq J] [DecidableEq K]
    (A : Finset J) (B : Finset K) (D : J → Finset K) (E : K → Finset J)
    (d f : ℕ) (hd : ∀ a ∈ A, d ≤ (D a).card)
    (hf : ∀ b ∈ B, f ≤ (E b).card)
    (hasym : ∀ a ∈ A, ∀ b ∈ B, b ∈ D a → a ∉ E b) :
    A.card * d + B.card * f ≤ A.card * B.card +
      A.card * (A.biUnion D \ B).card + B.card * (B.biUnion E \ A).card := by
  classical
  have row {X Y : Type} [DecidableEq Y] (S : Finset X) (T : Finset Y)
      (N : X → Finset Y) (x : X) (hx : x ∈ S) :
      (N x).card ≤ (∑ y ∈ T, if y ∈ N x then 1 else 0) +
        (S.biUnion N \ T).card := by
    have incl : N x ⊆ T.filter (fun y => y ∈ N x) ∪ (S.biUnion N \ T) := by
      intro y hy
      by_cases h : y ∈ T
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hy⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨x, hx, hy⟩, h⟩)
    calc
      _ ≤ _ := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
      _ = _ := by rw [← Finset.sum_filter]; simp
  have ds := Finset.sum_le_sum (s := A)
    (fun a ha => (hd a ha).trans (row A B D a ha))
  have fs := Finset.sum_le_sum (s := B)
    (fun b hb => (hf b hb).trans (row B A E b hb))
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at ds fs
  have sw : (∑ b ∈ B, ∑ a ∈ A, if a ∈ E b then 1 else 0) =
      (∑ a ∈ A, ∑ b ∈ B, if a ∈ E b then 1 else 0) := Finset.sum_comm
  rw [sw] at fs
  have cap : (∑ a ∈ A, ∑ b ∈ B, if b ∈ D a then 1 else 0) +
      (∑ a ∈ A, ∑ b ∈ B, if a ∈ E b then 1 else 0) ≤ A.card * B.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ a ∈ A, ∑ b ∈ B, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro a ha
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro b hb
        by_cases hab : b ∈ D a
        · simp [hab, hasym a ha b hb hab]
        · by_cases hba : a ∈ E b <;> simp [hab, hba]
      _ = _ := by simp
  omega

theorem min_three_layer_bound (a b c e d f h tj tk : ℕ)
    (hab : b ≤ a) (hb : 0 < b) (hc : 0 < c)
    (hj : a + c ≤ h + 1) (hk : e = 0 ∨ b + e ≤ h + 1)
    (hdegj : a + b ≤ c + d) (hdegk : a + b ≤ e + f)
    (hcross : a*d + b*f ≤ a*b + a*tk + b*tj) :
    a + b ≤ h + tj + tk := by
  by_contra! hn
  have hda : a ≤ d := by omega
  have hfb : b ≤ f := by omega
  have hs : tj + tk < b := by omega
  have h₁ := Nat.mul_le_mul_left a hda
  have h₂ := Nat.mul_le_mul_left b hfb
  have h₃ := Nat.mul_le_mul_right tj hab
  have h₄ := Nat.mul_lt_mul_of_pos_left hs (by omega : 0 < a)
  zify at hcross h₁ h₂ h₃ h₄
  nlinarith [sq_nonneg ((a : ℤ) - b)]

abbrev G := ZMod 5

def walk (A D : Finset G) : Finset G :=
  A.biUnion (fun x => D.image (fun d => x + d))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem aligned_tight_forces_arc :
    ∀ (s a b : G), s ≠ 0 → ∀ D : Finset G, D.card = 2 →
      ((walk {a, a+s} D) \ {b, b+s}).card ≤ 1 → b-a ∈ D := by
  decide

end LayerCompetition
```
