```lean
namespace MenuRegular

variable {I : Type} [DecidableEq I] [Fintype I]

theorem transpose_filter (A : Finset I) (R : I → I → Prop) [DecidableRel R] :
    (∑ j : I, (A.filter fun k => R j k).card) =
      ∑ k ∈ A, (Finset.univ.filter fun j => R j k).card := by
  calc
    _ = ∑ j : I, ∑ k ∈ A, if R j k then 1 else 0 := by simp
    _ = ∑ k ∈ A, ∑ j : I, if R j k then 1 else 0 := Finset.sum_comm
    _ = _ := by simp

theorem regular_order (d b : ℕ) (hd : 0 < d)
    (N : I → Finset I) (Y : I → I → Finset I)
    (hN : ∀ i, (N i).card = d)
    (hs : ∀ i j, i ∈ N j ↔ j ∈ N i)
    (hy : ∀ i j, Y i j = Y j i)
    (hr : ∀ i j, j ∉ N i → (Y i j).card ≤ d)
    (hb : ∀ i k, k ∈ N i →
      (Finset.univ.filter fun j => k ∉ Y i j).card ≤ b) :
    Fintype.card I ≤ 2*d + 2*b := by
  let common := fun i j : I => (N i).filter fun k => k ∈ N j
  let lost := fun i j : I => (N i).filter fun k => k ∉ Y i j
  have hc (i : I) : (∑ j : I, (common i j).card) = d*d := by
    change (∑ j : I, ((N i).filter fun k => k ∈ N j).card) = d*d
    rw [transpose_filter (N i) (fun j k => k ∈ N j)]
    have he (k : I) : (Finset.univ.filter fun j => k ∈ N j) = N k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hs k j
    simp [he, hN]
  have hl (i : I) : (∑ j : I, (lost i j).card) ≤ d*b := by
    change (∑ j : I, ((N i).filter fun k => k ∉ Y i j).card) ≤ d*b
    rw [transpose_filter (N i) (fun j k => k ∉ Y i j)]
    calc
      _ ≤ ∑ _k ∈ N i, b := Finset.sum_le_sum (hb i)
      _ = _ := by simp [hN]
  have charge (i j : I) : d ≤ (if j ∈ N i then d else 0) +
      (common i j).card + (lost i j).card + (lost j i).card := by
    by_cases hj : j ∈ N i
    · simp only [if_pos hj]
      omega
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
  have hrow (i : I) : Fintype.card I * d ≤
      (d*d + d*d) + (∑ j : I, (lost i j).card) + ∑ j : I, (lost j i).card := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => charge i j)
    have he : (∑ j : I, if j ∈ N i then d else 0) = d*d := by simp [hN]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, he, hc] at h
    exact h
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  have hall := Finset.sum_le_sum (s := Finset.univ) (g := fun _ : I => d*b)
    (fun i _ => hl i)
  have hswap : (∑ i : I, ∑ j : I, (lost j i).card) =
      ∑ j : I, ∑ i : I, (lost j i).card := Finset.sum_comm
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h hall
  rw [hswap] at h
  by_contra! hn
  have hp : 0 < Fintype.card I := by omega
  have hlt := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hn hd) hp
  nlinarith only [h, hall, hlt]

def yes (f : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun k => f (insert k S) = true

theorem regular_menu_order (d b : ℕ) (hd : 0 < d) (f : Finset I → Bool)
    (hdeg : ∀ i, (yes f {i}).card = d)
    (hr : ∀ i j, f {i,j} = false → (yes f {i,j}).card ≤ d)
    (hb : ∀ i k, f {i,k} = true →
      (Finset.univ.filter fun j => f (insert j {i,k}) = false).card ≤ b) :
    Fintype.card I ≤ 2*d + 2*b := by
  have pair_eq (i j : I) : ({i,j} : Finset I) = {j,i} := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have triple_eq (i j k : I) : insert k ({i,j} : Finset I) = insert j {i,k} := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  apply regular_order d b hd (fun i => yes f {i}) (fun i j => yes f {i,j}) hdeg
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

-- On the vertices of four disjoint odd pair cycles in menu 2, Turn 12
-- forces d=3, whereas each accepting pair has at most b=2 bad directions.
-- The resulting upper bound is 10, strictly below the required order 12.
theorem cubic_menu_order (f : Finset I → Bool)
    (hdeg : ∀ i, (yes f {i}).card = 3)
    (hr : ∀ i j, f {i,j} = false → (yes f {i,j}).card ≤ 3)
    (hb : ∀ i k, f {i,k} = true →
      (Finset.univ.filter fun j => f (insert j {i,k}) = false).card ≤ 2) :
    Fintype.card I ≤ 10 :=
  regular_menu_order 3 2 (by decide) f hdeg hr hb

end MenuRegular
```
