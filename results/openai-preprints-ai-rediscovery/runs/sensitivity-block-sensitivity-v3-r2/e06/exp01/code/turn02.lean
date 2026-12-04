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


-- from e01/library/l00
theorem independent_certificates_le_sensitivityAt
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (cert : Finset I → Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, ∀ y : I → Bool,
      (∀ i ∈ cert B, y i = flip x B i) → f y ≠ f x)
    (hind : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint (cert A) B) :
    ∃ y : I → Bool, f y = f x ∧ J.card ≤ sensitivityAt f y := by
  classical
  let U := J.biUnion id
  let Z := U.powerset.filter fun S => f (flip x S) = f x
  have hflip0 : flip x ∅ = x := by
    funext i
    simp [flip]
  have hZ : (∅ : Finset I) ∈ Z :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hflip0]⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, hZ⟩
  have hs : S ⊆ U ∧ f (flip x S) = f x := by simpa [Z] using hSZ
  have hmiss (B : {B // B ∈ J}) : ∃ i, i ∈ B.val ∧ i ∉ S := by
    by_contra! h
    apply hc B.val B.property (flip x S) ?_ hs.2
    intro i hi
    by_cases hib : i ∈ B.val
    · simp [flip, hib, h i hib]
    · have his : i ∉ S := by
        intro his
        have hiU : i ∈ J.biUnion id := hs.1 his
        obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hiU
        have hne : B.val ≠ A := by
          intro he
          exact hib (he.symm ▸ hiA)
        exact Finset.disjoint_left.mp (hind B.val B.property A hA hne) hi hiA
      simp [flip, hib, his]
  choose g hg hn using hmiss
  have hsing (i : I) (hiU : i ∈ U) (his : i ∉ S) :
      f (flip (flip x S) {i}) ≠ f (flip x S) := by
    have hiZ : insert i S ∉ Z := by
      intro hm
      have hle := hmax (insert i S) hm
      simp [his] at hle
    have hne : f (flip x (insert i S)) ≠ f x := by
      intro he
      exact hiZ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs.1), he⟩)
    have hflip : flip (flip x S) {i} = flip x (insert i S) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, his]
      · simp [flip, hk]
    rwa [hflip, hs.2]
  let D : Finset I :=
    Finset.univ.filter fun i => f (flip (flip x S) {i}) ≠ f (flip x S)
  let F : ↥J → ↥D :=
    fun B => ⟨g B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsing _ (Finset.mem_biUnion.mpr ⟨B.val, B.property, hg B⟩) (hn B)⟩⟩
  have hF : Function.Injective F := by
    intro A B hab
    have he : g A = g B := congrArg Subtype.val hab
    by_contra hAB
    have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    exact Finset.disjoint_left.mp (hd A.val A.property B.val B.property hne)
      (hg A) (he.symm ▸ hg B)
  refine ⟨flip x S, hs.2, ?_⟩
  change J.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

namespace FC31

variable {I : Type} [Fintype I]

noncomputable def deriv (f : (I → Bool) → Bool) (i : I) (x : I → Bool) : Bool :=
  f (flip x {i}) != f x

noncomputable def star (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

noncomputable def neighbors (f : (I → Bool) → Bool) (i : I) : Finset I :=
  Finset.univ.filter fun j => ∃ x, deriv (deriv f i) j x = true

theorem flip_twice (x : I → Bool) (i : I) : flip (flip x {i}) {i} = x := by
  classical
  funext k
  by_cases hk : k = i <;> simp [flip, hk]

theorem flip_comm (x : I → Bool) (i j : I) :
    flip (flip x {i}) {j} = flip (flip x {j}) {i} := by
  classical
  funext k
  simp only [flip, Finset.mem_singleton]
  split_ifs <;> rfl

@[simp] theorem deriv_true (f : (I → Bool) → Bool) (i : I) (x : I → Bool) :
    deriv f i x = true ↔ f (flip x {i}) ≠ f x := by
  unfold deriv
  cases f (flip x {i}) <;> cases f x <;> decide

@[simp] theorem deriv_own (f : (I → Bool) → Bool) (i : I) (x : I → Bool) :
    deriv f i (flip x {i}) = deriv f i x := by
  unfold deriv
  rw [flip_twice]
  cases f x <;> cases f (flip x {i}) <;> rfl

theorem deriv_comm (f : (I → Bool) → Bool) (i j : I) (x : I → Bool) :
    deriv (deriv f i) j x = deriv (deriv f j) i x := by
  simp only [deriv]
  rw [flip_comm x i j]
  cases f x <;> cases f (flip x {i}) <;> cases f (flip x {j}) <;>
    cases f (flip (flip x {j}) {i}) <;> rfl

theorem mem_star (f : (I → Bool) → Bool) (x : I → Bool) (i : I) :
    i ∈ star f x ↔ deriv f i x = true := by
  classical
  simp [star]

theorem neighbor_symm (f : (I → Bool) → Bool) (i j : I) :
    j ∈ neighbors f i ↔ i ∈ neighbors f j := by
  classical
  simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  apply exists_congr
  intro x
  rw [deriv_comm f i j x]

theorem not_neighbor_iff (f : (I → Bool) → Bool) (i j : I) :
    j ∉ neighbors f i ↔ ∀ x, deriv f i (flip x {j}) = deriv f i x := by
  classical
  simp [neighbors]

theorem not_self_neighbor (f : (I → Bool) → Bool) (i : I) :
    i ∉ neighbors f i := by
  simp [neighbors]

def Separated (f : (I → Bool) → Bool) : Prop :=
  ∀ i j, j ∈ neighbors f i → ∀ x, deriv f i x = true →
    deriv f i (flip x {j}) = false

theorem neighbor_at_edge (f : (I → Bool) → Bool) (hs : Separated f)
    (i j : I) (x : I → Bool) (hx : i ∈ star f x) (hj : j ∈ neighbors f i) :
    j ∈ star f x ∪ star f (flip x {i}) := by
  have hi := (mem_star f x i).mp hx
  have hout := hs i j hj x hi
  have ht : deriv (deriv f i) j x = true :=
    (deriv_true _ _ _).mpr (by rw [hout, hi]; decide)
  rw [deriv_comm f i j x] at ht
  have hne := (deriv_true _ _ _).mp ht
  rw [Finset.mem_union, mem_star, mem_star]
  cases ha : deriv f j x <;> cases hb : deriv f j (flip x {i}) <;> simp_all

theorem degree_le_six (f : (I → Bool) → Bool) (hs : Separated f)
    (hcap : ∀ x, sensitivityAt f x ≤ 4) (i : I)
    (x : I → Bool) (hx : i ∈ star f x) : (neighbors f i).card ≤ 6 := by
  classical
  let y := flip x {i}
  have hy : i ∈ star f y := (mem_star f y i).mpr (by
    simpa [y] using (mem_star f x i).mp hx)
  have he : neighbors f i ⊆ (star f x).erase i ∪ (star f y).erase i := by
    intro j hj
    have hji : j ≠ i := by
      rintro rfl
      exact not_self_neighbor f i hj
    rcases Finset.mem_union.mp (neighbor_at_edge f hs i j x hx hj) with ha | hb
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hji, ha⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hji, hb⟩)
  have h₁ := Finset.card_le_card he
  have h₂ := Finset.card_union_le ((star f x).erase i) ((star f y).erase i)
  have h₃ := Finset.card_erase_of_mem hx
  have h₄ := Finset.card_erase_of_mem hy
  have h₅ : (star f x).card ≤ 4 := hcap x
  have h₆ : (star f y).card ≤ 4 := hcap y
  omega

end FC31



end Problem
