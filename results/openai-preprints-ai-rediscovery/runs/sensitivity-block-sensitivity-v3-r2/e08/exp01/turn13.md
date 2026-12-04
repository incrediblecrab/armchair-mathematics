```lean
namespace MenuCubic

variable {I : Type} [DecidableEq I] [Fintype I]

theorem transpose_filter (A : Finset I) (R : I → I → Prop) [DecidableRel R] :
    (∑ j : I, (A.filter fun k => R j k).card) =
      ∑ k ∈ A, (Finset.univ.filter fun j => R j k).card := by
  calc
    _ = ∑ j : I, ∑ k ∈ A, if R j k then 1 else 0 := by simp
    _ = ∑ k ∈ A, ∑ j : I, if R j k then 1 else 0 := Finset.sum_comm
    _ = _ := by simp

-- N i is the accepting-pair neighborhood of i. Y i j consists of the
-- directions giving accepting extensions of {i,j}; it is symmetric.
-- In particular, Y i i is allowed and the diagonal need not be discarded.
theorem cubic_order (N : I → Finset I) (Y : I → I → Finset I)
    (hN : ∀ i, (N i).card = 3)
    (hs : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (hy : ∀ i j, Y i j = Y j i)
    (hr : ∀ i j, j ∉ N i → (Y i j).card ≤ 3)
    (hb : ∀ i k, k ∈ N i →
      (Finset.univ.filter fun j => k ∉ Y i j).card ≤ 2) :
    Fintype.card I ≤ 10 := by
  let common := fun i j : I => (N i).filter fun k => k ∈ N j
  let lost := fun i j : I => (N i).filter fun k => k ∉ Y i j
  have hc (i : I) : (∑ j : I, (common i j).card) = 9 := by
    change (∑ j : I, ((N i).filter fun k => k ∈ N j).card) = 9
    rw [transpose_filter (N i) (fun j k => k ∈ N j)]
    have he (k : I) : (Finset.univ.filter fun j => k ∈ N j) = N k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hs k j
    simp [he, hN]
  have hl (i : I) : (∑ j : I, (lost i j).card) ≤ 6 := by
    change (∑ j : I, ((N i).filter fun k => k ∉ Y i j).card) ≤ 6
    rw [transpose_filter (N i) (fun j k => k ∉ Y i j)]
    calc
      _ ≤ ∑ _k ∈ N i, 2 := Finset.sum_le_sum (hb i)
      _ = 6 := by simp [hN]
  have charge (i j : I) : 3 ≤ (if j ∈ N i then 3 else 0) +
      (common i j).card + (lost i j).card + (lost j i).card := by
    by_cases hj : j ∈ N i
    · simp [hj]
    have hcov : N i ∪ N j ⊆ (Y i j ∪ lost i j) ∪ lost j i := by
      intro k hk
      by_cases h : k ∈ Y i j
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      rcases Finset.mem_union.mp hk with hki | hkj
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hki, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hkj, by rwa [← hy i j]⟩)
    have he : common i j = N i ∩ N j := by ext k; simp [common]
    have h₀ := Finset.card_union_add_card_inter (N i) (N j)
    rw [← he, hN, hN] at h₀
    have h₁ := Finset.card_le_card hcov
    have h₂ := Finset.card_union_le (Y i j ∪ lost i j) (lost j i)
    have h₃ := Finset.card_union_le (Y i j) (lost i j)
    have h₄ := hr i j hj
    simp only [if_neg hj, Nat.zero_add]
    omega
  have hrow (i : I) : Fintype.card I * 3 ≤
      18 + (∑ j : I, (lost i j).card) + ∑ j : I, (lost j i).card := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => charge i j)
    have he : (∑ j : I, if j ∈ N i then 3 else 0) = 9 := by simp [hN]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, he, hc] at h
    exact h
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  have hlall := Finset.sum_le_sum (s := Finset.univ) (g := fun _ : I => 6)
    (fun i _ => hl i)
  have hswap : (∑ i : I, ∑ j : I, (lost j i).card) =
      ∑ j : I, ∑ i : I, (lost j i).card := Finset.sum_comm
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h hlall
  rw [hswap] at h
  by_contra! hn
  have hmul := Nat.mul_le_mul_left (Fintype.card I)
    (show 33 ≤ Fintype.card I * 3 by omega)
  omega

def yes (f : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun k => f (insert k S) = true

-- Together with Turn 12 saturated_rows this excludes four vertex-disjoint
-- odd cycles for r=2: on their union, every vertex has ≥9 outside its
-- own class, hence degree exactly three. But their union has ≥12 vertices.
theorem cubic_menu_order (f : Finset I → Bool)
    (hdeg : ∀ i, (yes f {i}).card = 3)
    (hr : ∀ i j, f {i,j} = false → (yes f {i,j}).card ≤ 3)
    (hb : ∀ i k, f {i,k} = true →
      (Finset.univ.filter fun j => f (insert j {i,k}) = false).card ≤ 2) :
    Fintype.card I ≤ 10 := by
  have pair_eq (i j : I) : ({i,j} : Finset I) = {j,i} := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have triple_eq (i j k : I) : insert k ({i,j} : Finset I) = insert j {i,k} := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  apply cubic_order (fun i => yes f {i}) (fun i j => yes f {i,j}) hdeg
  · intro i j
    simp only [yes, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [pair_eq i j]
  · intro i j
    rw [pair_eq i j]
  · intro i j hj
    apply hr
    cases hv : f {i,j} with
    | false => rfl
    | true => exact False.elim (hj (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (pair_eq i j) ▸ hv⟩))
  · intro i k hk
    have he : f {i,k} = true := (pair_eq k i) ▸ (Finset.mem_filter.mp hk).2
    have hsub : (Finset.univ.filter fun j => k ∉ yes f {i,j}) ⊆
        Finset.univ.filter fun j => f (insert j {i,k}) = false := by
      intro j hj
      have hh := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases hv : f (insert j {i,k}) with
      | false => rfl
      | true => exact False.elim (hh (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (triple_eq i j k).symm ▸ hv⟩))
    exact (Finset.card_le_card hsub).trans (hb i k he)

end MenuCubic
```
