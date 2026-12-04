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



end Problem
