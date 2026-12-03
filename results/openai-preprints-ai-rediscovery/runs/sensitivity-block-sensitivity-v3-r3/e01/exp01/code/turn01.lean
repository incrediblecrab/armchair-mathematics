import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


def ampRow {I J : Type} (z : I × J → Bool) (i : I) : J → Bool :=
  fun j => z (i, j)

noncomputable def ampRead {I J : Type} (g : (J → Bool) → Bool)
    (a : I → Bool) (d : Bool) (z : I × J → Bool) : I → Bool :=
  fun i => if g (ampRow z i) = d then a i else !(a i)

theorem ampRow_rect {I J : Type} (z : I × J → Bool)
    (A : Finset I) (B : Finset J) (i : I) :
    ampRow (flip z (A ×ˢ B)) i =
      if i ∈ A then flip (ampRow z i) B else ampRow z i := by
  classical
  funext j
  by_cases hi : i ∈ A <;> simp [ampRow, flip, hi]

theorem ampRead_rect {I J : Type} (g : (J → Bool) → Bool)
    (a : I → Bool) (d : Bool) (z : I × J → Bool)
    (A : Finset I) (B : Finset J) :
    ampRead g a d (flip z (A ×ˢ B)) =
      flip (ampRead g a d z)
        (A.filter fun i => g (flip (ampRow z i) B) ≠ g (ampRow z i)) := by
  classical
  funext i
  change (if g (ampRow (flip z (A ×ˢ B)) i) = d then a i else !(a i)) =
    (if i ∈ A.filter (fun k => g (flip (ampRow z k) B) ≠ g (ampRow z k))
     then !(ampRead g a d z i) else ampRead g a d z i)
  rw [ampRow_rect, Finset.mem_filter]
  by_cases hi : i ∈ A
  · simp only [hi, if_true, true_and, ampRead]
    cases g (flip (ampRow z i) B) <;> cases g (ampRow z i) <;> cases d <;> simp
  · simp [hi, ampRead]

structure AmpPack {I : Type} (f : (I → Bool) → Bool) (K : Type) where
  x : I → Bool
  block : K → Finset I
  nonempty : ∀ k, (block k).Nonempty
  apart : ∀ k l, k ≠ l → Disjoint (block k) (block l)
  active : ∀ k, f (flip x (block k)) ≠ f x

noncomputable def ampJoin {I J K L : Type}
    {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
    (u : AmpPack f K) (v : AmpPack g L) :
    AmpPack (fun z => f (ampRead g u.x (g v.x) z)) (K × L) where
  x := fun p => v.x p.2
  block := fun p => u.block p.1 ×ˢ v.block p.2
  nonempty := by
    rintro ⟨k, l⟩
    obtain ⟨i, hi⟩ := u.nonempty k
    obtain ⟨j, hj⟩ := v.nonempty l
    exact ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩⟩
  apart := by
    rintro ⟨k, l⟩ ⟨k', l'⟩ h
    apply Finset.disjoint_left.mpr
    rintro ⟨i, j⟩ hp hq
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    obtain ⟨hi', hj'⟩ := Finset.mem_product.mp hq
    by_cases hk : k = k'
    · have hl : l ≠ l' := fun he => h (Prod.ext hk he)
      exact Finset.disjoint_left.mp (v.apart l l' hl) hj hj'
    · exact Finset.disjoint_left.mp (u.apart k k' hk) hi hi'
  active := by
    rintro ⟨k, l⟩
    change f (ampRead g u.x (g v.x)
        (flip (fun p : I × J => v.x p.2) (u.block k ×ˢ v.block l))) ≠
      f (ampRead g u.x (g v.x) (fun p : I × J => v.x p.2))
    rw [ampRead_rect]
    simpa [ampRead, ampRow, v.active l] using u.active k

theorem ampRead_one {I J : Type} (g : (J → Bool) → Bool)
    (a : I → Bool) (d : Bool) (z : I × J → Bool) (i : I) (j : J) :
    ampRead g a d (flip z {(i, j)}) =
      if g (flip (ampRow z i) {j}) = g (ampRow z i)
      then ampRead g a d z else flip (ampRead g a d z) {i} := by
  classical
  have hp : ({i} : Finset I) ×ˢ ({j} : Finset J) = {(i, j)} := by
    ext p
    simp [Prod.ext_iff]
  have hf : ({i} : Finset I).filter
        (fun k => g (flip (ampRow z k) {j}) ≠ g (ampRow z k)) =
      (if g (flip (ampRow z i) {j}) = g (ampRow z i) then ∅ else {i}) := by
    ext k
    by_cases e : g (flip (ampRow z i) {j}) = g (ampRow z i) <;>
      by_cases hk : k = i <;> simp [hk, e]
  rw [← hp, ampRead_rect, hf]
  by_cases e : g (flip (ampRow z i) {j}) = g (ampRow z i)
  · simp only [e, if_true]
    funext k
    simp [flip]
  · simp [e]

theorem ampSensitivity {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (a : I → Bool) (d : Bool) :
    sensitivity (fun z => f (ampRead g a d z)) ≤ sensitivity f * sensitivity g := by
  classical
  apply Finset.sup_le
  intro z _
  let O := Finset.univ.filter fun i =>
    f (flip (ampRead g a d z) {i}) ≠ f (ampRead g a d z)
  let D := fun i : I => Finset.univ.filter fun j =>
    g (flip (ampRow z i) {j}) ≠ g (ampRow z i)
  let T := (Finset.univ : Finset (I × J)).filter fun p =>
    f (ampRead g a d (flip z {p})) ≠ f (ampRead g a d z)
  have sub : T ⊆ O.biUnion (fun i => (D i).image (Prod.mk i)) := by
    rintro ⟨i, j⟩ hp
    have hn := (Finset.mem_filter.mp hp).2
    change f (ampRead g a d (flip z {(i, j)})) ≠ f (ampRead g a d z) at hn
    rw [ampRead_one] at hn
    by_cases hj : g (flip (ampRow z i) {j}) = g (ampRow z i)
    · exact (hn (by rw [if_pos hj])).elim
    · rw [if_neg hj] at hn
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩,
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩⟩
  have hO : O.card ≤ sensitivity f :=
    Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ (ampRead g a d z))
  have hD (i : I) : (D i).card ≤ sensitivity g :=
    Finset.le_sup (f := sensitivityAt g) (Finset.mem_univ (ampRow z i))
  change T.card ≤ _
  calc
    T.card ≤ (O.biUnion (fun i => (D i).image (Prod.mk i))).card :=
      Finset.card_le_card sub
    _ ≤ ∑ i ∈ O, ((D i).image (Prod.mk i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ O, sensitivity g :=
      Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (hD i)
    _ = O.card * sensitivity g := by simp
    _ ≤ sensitivity f * sensitivity g := Nat.mul_le_mul_right _ hO



end Problem
