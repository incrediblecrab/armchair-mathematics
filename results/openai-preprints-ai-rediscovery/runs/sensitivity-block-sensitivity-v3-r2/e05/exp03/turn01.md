```lean
noncomputable def bdDeriv {I : Type} (f : (I → Bool) → Bool) (i : I)
    (x : I → Bool) : Bool :=
  decide (f (flip x {i}) ≠ f x)

def bdDegLE {I : Type} : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | d + 1, f => ∀ i, bdDegLE d (bdDeriv f i)

noncomputable def bdSupp {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    Finset (I → Bool) :=
  Finset.univ.filter fun x => f x = true

theorem bd_flip_insert {I : Type} (x : I → Bool) (B : Finset I) (i : I)
    (hi : i ∉ B) : flip x (insert i B) = flip (flip x B) {i} := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, h]

theorem bd_flip_twice {I : Type} (x : I → Bool) (i : I) :
    flip (flip x {i}) {i} = x := by
  classical
  funext j
  by_cases h : j = i <;> simp [flip, h]

theorem bd_flip_inert {I : Type} (f : (I → Bool) → Bool) (B : Finset I)
    (h : ∀ i ∈ B, ∀ x, f (flip x {i}) = f x) (x : I → Bool) :
    f (flip x B) = f x := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have he : flip x ∅ = x := by funext j; simp [flip]
    rw [he]
  | @insert i B hi ih =>
    rw [bd_flip_insert _ _ _ hi, h i (Finset.mem_insert_self _ _)]
    exact ih (fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem bd_const_of_no_cross {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (h : ∀ i x, f (flip x {i}) = f x) : ∀ x y, f x = f y := by
  classical
  intro x y
  let B := Finset.univ.filter fun j => x j ≠ y j
  have he : flip x B = y := by
    funext j
    cases hx : x j <;> cases hy : y j <;> simp [flip, B, hx, hy]
  exact he ▸ (bd_flip_inert f B (fun i _ => h i) x).symm

theorem bd_deriv_supp_le {I : Type} [Fintype I] (f : (I → Bool) → Bool) (i : I) :
    (bdSupp (bdDeriv f i)).card ≤ 2 * (bdSupp f).card := by
  classical
  let S := bdSupp f
  let T := S.image (fun x => flip x {i})
  have hsub : bdSupp (bdDeriv f i) ⊆ S ∪ T := by
    intro x hx
    have hc : f (flip x {i}) ≠ f x := by
      simpa [bdSupp, bdDeriv] using hx
    cases he : f x with
    | true => exact Finset.mem_union_left _ (by simpa [S, bdSupp] using he)
    | false =>
      have ht : f (flip x {i}) = true := by
        cases hh : f (flip x {i}) <;> simp_all
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨flip x {i}, by simpa [S, bdSupp] using ht, bd_flip_twice x i⟩)
  calc
    _ ≤ (S ∪ T).card := Finset.card_le_card hsub
    _ ≤ S.card + T.card := Finset.card_union_le
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = _ := by simp [S, two_mul]

theorem bd_min_weight {I : Type} [Fintype I] (d : ℕ) (f : (I → Bool) → Bool)
    (hd : bdDegLE d f) (hn : ∃ x, f x = true) :
    Fintype.card (I → Bool) ≤ 2 ^ d * (bdSupp f).card := by
  classical
  have hfull (hc : ∀ x y, f x = f y) : bdSupp f = Finset.univ := by
    obtain ⟨y, hy⟩ := hn
    ext x
    simp [bdSupp, hc x y, hy]
  induction d generalizing f with
  | zero => simp [hfull hd]
  | succ d ih =>
    by_cases h : ∃ i x, f (flip x {i}) ≠ f x
    · obtain ⟨i, x, hx⟩ := h
      have hw := ih (bdDeriv f i) (hd i) ⟨x, by simpa [bdDeriv] using hx⟩
      calc
        _ ≤ 2 ^ d * (bdSupp (bdDeriv f i)).card := hw
        _ ≤ 2 ^ d * (2 * (bdSupp f).card) :=
          Nat.mul_le_mul_left _ (bd_deriv_supp_le f i)
        _ = _ := by rw [pow_succ]; ring
    · push_neg at h
      rw [hfull (bd_const_of_no_cross f h), Finset.card_univ]
      exact Nat.le_mul_of_pos_left _ (by positivity)
```
