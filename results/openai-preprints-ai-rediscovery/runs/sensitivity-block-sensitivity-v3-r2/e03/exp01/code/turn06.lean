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

def tsRow {I : Type} {J : I → Type} (x : Sigma J → Bool) (i : I) : J i → Bool :=
  fun j => x ⟨i, j⟩

def tsComp {I : Type} {J : I → Type} (g : (I → Bool) → Bool)
    (f : ∀ i, (J i → Bool) → Bool) (x : Sigma J → Bool) : Bool :=
  g (fun i => f i (tsRow x i))

-- A hitting set for outer output changes bounds actual parent block sensitivity
-- by the sum of child packing capacities, even at an unnormalized base.
theorem ts_comp_cover {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (g : (I → Bool) → Bool) (f : ∀ i, (J i → Bool) → Bool)
    (x : Sigma J → Bool) (C : Finset I)
    (hC : ∀ z : I → Bool, g z ≠ tsComp g f x →
      ∃ i ∈ C, z i ≠ f i (tsRow x i)) :
    blockSensitivityAt (tsComp g f) x ≤
      ∑ i ∈ C, blockSensitivityAt (f i) (tsRow x i) := by
  classical
  let part (i : I) (B : Finset (Sigma J)) : Finset (J i) :=
    Finset.univ.filter fun j => (⟨i, j⟩ : Sigma J) ∈ B
  have hrow (B : Finset (Sigma J)) (i : I) :
      tsRow (flip x B) i = flip (tsRow x i) (part i B) := by
    funext j
    simp [tsRow, flip, part]
  apply Finset.sup_le
  intro S _
  split_ifs with hS
  · let K (i : I) := S.filter fun B =>
      f i (flip (tsRow x i) (part i B)) ≠ f i (tsRow x i)
    have hsub : S ⊆ C.biUnion K := by
      intro B hB
      obtain ⟨i, hi, hn⟩ := hC (fun i => f i (tsRow (flip x B) i)) (hS.2 B hB).2
      exact Finset.mem_biUnion.mpr ⟨i, hi,
        Finset.mem_filter.mpr ⟨hB, by simpa only [hrow] using hn⟩⟩
    have hbound (i : I) : (K i).card ≤ blockSensitivityAt (f i) (tsRow x i) := by
      have hsens {B : Finset (Sigma J)} (hb : B ∈ K i) :
          f i (flip (tsRow x i) (part i B)) ≠ f i (tsRow x i) :=
        (Finset.mem_filter.mp hb).2
      have hne {B : Finset (Sigma J)} (hb : B ∈ K i) : (part i B).Nonempty := by
        by_contra h
        have he := Finset.not_nonempty_iff_eq_empty.mp h
        apply hsens hb
        apply congrArg (f i)
        funext j
        simp [he, flip]
      have hd {A B : Finset (Sigma J)} (ha : A ∈ K i) (hb : B ∈ K i) (hn : A ≠ B) :
          Disjoint (part i A) (part i B) := by
        apply Finset.disjoint_left.mpr
        intro j hja hjb
        exact Finset.disjoint_left.mp
          (hS.1 A (Finset.mem_filter.mp ha).1 B (Finset.mem_filter.mp hb).1 hn)
          (Finset.mem_filter.mp hja).2 (Finset.mem_filter.mp hjb).2
      have hinj : Set.InjOn (part i) ↑(K i) := by
        intro A ha B hb he
        by_contra hn
        obtain ⟨j, hj⟩ := hne ha
        exact Finset.disjoint_left.mp (hd ha hb hn) hj (he ▸ hj)
      let T := (K i).image (part i)
      have hTd : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B := by
        intro A ha B hb hn
        obtain ⟨a, hka, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b, hkb, rfl⟩ := Finset.mem_image.mp hb
        exact hd hka hkb (fun e => hn (congrArg (part i) e))
      have hTs : ∀ B ∈ T, B.Nonempty ∧ f i (flip (tsRow x i) B) ≠ f i (tsRow x i) := by
        intro B hb
        obtain ⟨b, hkb, rfl⟩ := Finset.mem_image.mp hb
        exact ⟨hne hkb, hsens hkb⟩
      calc
        (K i).card = T.card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ blockSensitivityAt (f i) (tsRow x i) := by
          unfold blockSensitivityAt
          apply Finset.le_sup_of_le (Finset.mem_univ T)
          simp only [if_pos (And.intro hTd hTs), le_refl]
    calc
      S.card ≤ (C.biUnion K).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ C, (K i).card := by apply Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun i _ => hbound i
  · exact Nat.zero_le _



end Problem
