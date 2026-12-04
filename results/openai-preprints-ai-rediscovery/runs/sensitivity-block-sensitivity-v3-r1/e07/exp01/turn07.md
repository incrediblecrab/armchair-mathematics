```lean
namespace RMGap

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def Flat (S : Finset G) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u - v + w ∈ S

def shift (a : G) (S : Finset G) : Finset G :=
  S.map ⟨fun x => x + a, fun _ _ h => add_right_cancel h⟩

@[simp] theorem card_shift (a : G) (S : Finset G) : (shift a S).card = S.card :=
  Finset.card_map _

theorem mem_shift {a x : G} {S : Finset G} :
    x ∈ shift a S ↔ x - a ∈ S := by
  constructor
  · intro hx
    obtain ⟨y, hy, e⟩ := Finset.mem_map.mp hx
    change y + a = x at e
    simpa [← e] using hy
  · intro hx
    exact Finset.mem_map.mpr ⟨x - a, hx, sub_add_cancel _ _⟩

def deriv (S : Finset G) (a : G) : Finset G :=
  (S \ shift a S) ∪ (shift a S \ S)

theorem mem_deriv {x a : G} {S : Finset G} :
    x ∈ deriv S a ↔ ¬ (x ∈ S ↔ x - a ∈ S) := by
  simp only [deriv, Finset.mem_union, Finset.mem_sdiff, mem_shift]
  tauto

theorem split_card (S F : Finset G) :
    (S \ F).card + (S ∩ F).card = S.card := by
  have hd : Disjoint (S \ F) (S ∩ F) := Finset.disjoint_left.mpr
    fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp k).2
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext x
  by_cases hx : x ∈ F <;> simp [hx]

theorem deriv_card (S : Finset G) (a : G) :
    (deriv S a).card = 2 * (S ∩ deriv S a).card := by
  let T := shift a S
  have hd : Disjoint (S \ T) (T \ S) := Finset.disjoint_left.mpr
    fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1
  have hc : (deriv S a).card = (S \ T).card + (T \ S).card :=
    Finset.card_union_of_disjoint hd
  have eqi : S ∩ deriv S a = S \ T := by
    ext x
    change x ∈ S ∩ ((S \ T) ∪ (T \ S)) ↔ x ∈ S \ T
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have h₁ := split_card S T
  have h₂ := split_card T S
  rw [Finset.inter_comm T S] at h₂
  have hT : T.card = S.card := card_shift a S
  rw [eqi]
  omega

theorem deriv_le (S : Finset G) (a : G) : (deriv S a).card ≤ 2 * S.card := by
  have := split_card S (deriv S a)
  rw [deriv_card]
  omega

-- Distinct affine flats of the same size differ on at least half a flat.
theorem flat_gap (F H : Finset G) (fF : Flat F) (fH : Flat H)
    (size : H.card = F.card) (close : 2 * (H \ F).card < F.card) :
    H = F := by
  by_contra ne
  have outside : ¬ H ⊆ F := fun sub =>
    ne (Finset.eq_of_subset_of_card_le sub size.ge)
  obtain ⟨y, hy, hyF⟩ := Finset.not_subset.mp outside
  have hsplit := split_card H F
  have hpos : 0 < (H ∩ F).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  obtain ⟨hxH, hxF⟩ := Finset.mem_inter.mp hx
  have sub : shift (y - x) (H ∩ F) ⊆ H \ F := by
    intro k hk
    obtain ⟨u, hu, e⟩ := Finset.mem_map.mp hk
    change u + (y - x) = k at e
    obtain ⟨huH, huF⟩ := Finset.mem_inter.mp hu
    apply Finset.mem_sdiff.mpr
    constructor
    · convert fH u huH x hxH y hy using 1 <;> rw [← e] <;> abel
    · intro hkF
      have bad := fF k hkF u huF x hxF
      apply hyF
      convert bad using 1 <;> rw [← e] <;> abel
  have h := Finset.card_le_card sub
  rw [card_shift] at h
  omega

-- If translation preserves F, the part of its derivative outside F
-- is exactly the derivative of the part of S outside F.
theorem outside_deriv (S F : Finset G) (a : G)
    (stable : ∀ x, x ∈ F ↔ x - a ∈ F) :
    deriv S a \ F = deriv (S \ F) a := by
  ext x
  simp only [Finset.mem_sdiff, mem_deriv]
  have h := stable x
  tauto

end RMGap
```
