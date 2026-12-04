```lean
namespace FCMin

noncomputable section

variable {I : Type}

def delta (B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) : Bool :=
  f (flip x B) != f x

def Active (f : (I → Bool) → Bool) (i : I) : Prop :=
  ∃ x, f (flip x {i}) ≠ f x

theorem twice (B : Finset I) (x : I → Bool) : flip (flip x B) B = x := by
  classical
  funext i
  by_cases hi : i ∈ B <;> simp [flip, hi]

theorem commute (A B : Finset I) (x : I → Bool) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [flip, ha, hb]

@[simp] theorem delta_true (B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) :
    delta B f x = true ↔ f (flip x B) ≠ f x := by simp [delta]

@[simp] theorem delta_own (B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) :
    delta B f (flip x B) = delta B f x := by
  unfold delta
  rw [twice]
  cases f x <;> cases f (flip x B) <;> rfl

theorem delta_comm (A B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) :
    delta A (delta B f) x = delta B (delta A f) x := by
  unfold delta
  rw [commute A B x]
  cases f x <;> cases f (flip x A) <;> cases f (flip x B) <;>
    cases f (flip (flip x B) A) <;> rfl

def shiftEquiv (B : Finset I) : (I → Bool) ≃ (I → Bool) where
  toFun x := flip x B
  invFun x := flip x B
  left_inv := twice B
  right_inv := twice B

variable [Fintype I]

def star (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

def nbr (f : (I → Bool) → Bool) (i : I) : Finset I :=
  Finset.univ.filter fun j => Active (delta {i} f) j

@[simp] theorem mem_star (f : (I → Bool) → Bool) (x : I → Bool) (i : I) :
    i ∈ star f x ↔ delta {i} f x = true := by classical simp [star]

def mass (f : (I → Bool) → Bool) : ℕ := ∑ x, (f x).toNat

theorem sum_shift (B : Finset I) (u : (I → Bool) → ℕ) :
    (∑ x, u (flip x B)) = ∑ x, u x :=
  (shiftEquiv B).sum_comp u

private def both (g : (I → Bool) → Bool) (j : I) (x : I → Bool) : ℕ :=
  (delta {j} g x).toNat * (g x).toNat

private theorem split_mass (g : (I → Bool) → Bool) (j : I) :
    mass (delta {j} g) = 2 * ∑ x, both g j x := by
  classical
  have he (x : I → Bool) :
      (delta {j} g x).toNat = both g j x + both g j (flip x {j}) := by
    simp only [both, delta_own, delta]
    cases g x <;> cases g (flip x {j}) <;> rfl
  change (∑ x, (delta {j} g x).toNat) = _
  simp only [he, Finset.sum_add_distrib, sum_shift]
  omega

private theorem sum_bits {J : Type} (S : Finset J) (b : J → Bool) :
    (∑ j ∈ S, (b j).toNat) = (S.filter fun j => b j = true).card := by
  classical
  have he (j : J) : (b j).toNat = if b j = true then 1 else 0 := by
    cases b j <;> rfl
  simp [he, Finset.sum_boole]

private theorem mixed_at_crossing (f : (I → Bool) → Bool) (i : I)
    (hcap : ∀ x, sensitivityAt f x ≤ 4) (x : I → Bool) :
    (∑ j ∈ nbr f i, both (delta {i} f) j x) ≤ 6 * (delta {i} f x).toNat := by
  classical
  cases hx : delta {i} f x with
  | false => simp [both, hx]
  | true =>
    let y := flip x {i}
    let C := (nbr f i).filter fun j => delta {j} (delta {i} f) x = true
    have hix : i ∈ star f x := (mem_star _ _ _).mpr hx
    have hiy : i ∈ star f y := by simpa [y] using hix
    have hsub : C ⊆ (star f x).erase i ∪ (star f y).erase i := by
      intro j hj
      have hm := (Finset.mem_filter.mp hj).2
      have hji : j ≠ i := by
        intro he
        subst j
        simpa using hm
      rw [delta_comm] at hm
      have hn : delta {j} f y ≠ delta {j} f x := (delta_true _ _ _).mp hm
      by_cases hh : delta {j} f x = true
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hji, (mem_star _ _ _).mpr hh⟩)
      · have hy : delta {j} f y = true := by
          cases ha : delta {j} f x <;> cases hb : delta {j} f y <;> simp_all
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hji, (mem_star _ _ _).mpr hy⟩)
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_union_le ((star f x).erase i) ((star f y).erase i)
    have h₃ := Finset.card_erase_of_mem hix
    have h₄ := Finset.card_erase_of_mem hiy
    have h₅ : (star f x).card ≤ 4 := hcap x
    have h₆ : (star f y).card ≤ 4 := hcap y
    have hc : C.card ≤ 6 := by omega
    simpa only [both, hx, Bool.toNat_true, Nat.mul_one, sum_bits] using
      (show C.card ≤ 6 from hc)

theorem weighted_degree_bound (f : (I → Bool) → Bool) (i : I)
    (hcap : ∀ x, sensitivityAt f x ≤ 4)
    (hw : ∀ j ∈ nbr f i, Fintype.card (I → Bool) ≤ 4 * mass (delta {j} (delta {i} f))) :
    (nbr f i).card * Fintype.card (I → Bool) ≤ 48 * mass (delta {i} f) := by
  classical
  let g := delta {i} f
  have hj (j : I) (h : j ∈ nbr f i) :
      Fintype.card (I → Bool) ≤ 8 * ∑ x, both g j x := by
    have ht := hw j h
    rw [split_mass] at ht
    change Fintype.card (I → Bool) ≤ 4 * (2 * ∑ x, both g j x) at ht
    omega
  have hs : (∑ j ∈ nbr f i, ∑ x, both g j x) ≤ 6 * mass g := by
    rw [Finset.sum_comm, mass, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mixed_at_crossing f i hcap x
  calc
    _ = ∑ _j ∈ nbr f i, Fintype.card (I → Bool) := by simp
    _ ≤ ∑ j ∈ nbr f i, 8 * ∑ x, both g j x := Finset.sum_le_sum hj
    _ = 8 * ∑ j ∈ nbr f i, ∑ x, both g j x := (Finset.mul_sum ..).symm
    _ ≤ 8 * (6 * mass g) := Nat.mul_le_mul_left _ hs
    _ = _ := by change 8 * (6 * mass g) = 48 * mass g; omega

end
end FCMin
```
