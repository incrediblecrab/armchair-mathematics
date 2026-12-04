```lean
namespace Retained

abbrev Bits (r : ℕ) := Finset (Fin r)

def cell {r : ℕ} (S K t : Bits r) : Finset (Bits r) :=
  S.powerset.filter (fun x => x ∩ K = t)

def marginal {r : ℕ} {R : Type} [AddCommMonoid R]
    (S K t : Bits r) (f : Bits r → R) : R :=
  ∑ x ∈ cell S K t, f x

def keys {r : ℕ} (A B I J T u : Bits r) : Finset (Bits r × Bits r) :=
  (I.powerset ×ˢ J.powerset).filter fun k =>
    k.1 ∩ B = k.2 ∩ A ∧ (k.1 ∪ k.2) ∩ T = u

@[simp] theorem mem_cell {r : ℕ} {x S K t : Bits r} :
    x ∈ cell S K t ↔ x ⊆ S ∧ x ∩ K = t := by simp [cell]

@[simp] theorem mem_keys {r : ℕ} {a b A B I J T u : Bits r} :
    (a,b) ∈ keys A B I J T u ↔
      (a ⊆ I ∧ b ⊆ J) ∧ a ∩ B = b ∩ A ∧ (a ∪ b) ∩ T = u := by
  simp [keys]

structure Routes {r : ℕ} (A B I J T : Bits r) : Prop where
  left : I ⊆ A
  right : J ⊆ B
  overlapLeft : A ∩ B ⊆ I
  overlapRight : A ∩ B ⊆ J
  passLeft : T ∩ A ⊆ I
  passRight : T ∩ B ⊆ J

theorem split_key {r : ℕ} {A B I J T u x : Bits r}
    (h : Routes A B I J T) (hx : x ∈ cell (A ∪ B) T u) :
    (x ∩ I, x ∩ J) ∈ keys A B I J T u := by
  obtain ⟨hl, hr, hol, hor, htl, htr⟩ := h
  obtain ⟨hx, rfl⟩ := mem_cell.mp hx
  simp only [Finset.subset_iff, Finset.mem_inter, Finset.mem_union] at *
  apply mem_keys.mpr
  refine ⟨⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, ?_, ?_⟩ <;>
    ext i <;> simp only [Finset.mem_inter, Finset.mem_union] <;> grind

theorem join_parts {r : ℕ} {A B I J T u a b x y : Bits r}
    (h : Routes A B I J T) (hk : (a,b) ∈ keys A B I J T u)
    (hx : x ∈ cell A I a) (hy : y ∈ cell B J b) :
    (x ∪ y) ∈ cell (A ∪ B) T u ∧
    (x ∪ y) ∩ A = x ∧ (x ∪ y) ∩ B = y ∧
    (x ∪ y) ∩ I = a ∧ (x ∪ y) ∩ J = b := by
  obtain ⟨hl, hr, hol, hor, htl, htr⟩ := h
  obtain ⟨⟨ha,hb⟩, hab, rfl⟩ := mem_keys.mp hk
  obtain ⟨hx, rfl⟩ := mem_cell.mp hx
  obtain ⟨hy, rfl⟩ := mem_cell.mp hy
  rw [Finset.ext_iff] at hab
  simp only [Finset.subset_iff, Finset.mem_inter, Finset.mem_union] at *
  refine ⟨mem_cell.mpr ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [Finset.mem_union]
    grind
  all_goals ext i <;> simp only [Finset.mem_inter, Finset.mem_union] <;> grind

#check Finset.sum_bij'
#check Finset.sum_sigma'
#check Finset.sum_product
#check Finset.sum_fiberwise_of_maps_to
#check Finset.sum_mul
#check Finset.mul_sum
#check Finset.card_powerset
#check Finset.sum_eq_card_nsmul
end Retained
```
