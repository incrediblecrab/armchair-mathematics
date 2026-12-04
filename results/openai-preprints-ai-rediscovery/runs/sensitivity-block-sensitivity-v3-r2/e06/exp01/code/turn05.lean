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

namespace FCCount

theorem nine_remote {I : Type} [Fintype I] (N : I → Finset I)
    (hn : 31 ≤ Fintype.card I) (hd : ∀ i, (N i).card ≤ 6)
    (hs : ∀ i j, j ∈ N i → i ∈ N j)
    (i : I) (T : Finset I) (hc : T.card = 3) (ht : T ⊆ N i) :
    ∃ R : Finset I, 9 ≤ R.card ∧ Disjoint R (insert i T) ∧
      ∀ r ∈ R, ∀ q ∈ insert i T, r ∉ N q := by
  classical
  let V := T.biUnion fun t => (N t).erase i
  let U := insert i (N i) ∪ V
  have he (t : I) (h : t ∈ T) : ((N t).erase i).card ≤ 5 := by
    have hm := Finset.card_erase_of_mem (hs i t (ht h))
    have hb := hd t
    omega
  have hV : V.card ≤ 15 := by
    calc
      V.card ≤ ∑ t ∈ T, ((N t).erase i).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ T, (5 : ℕ) := Finset.sum_le_sum he
      _ = 15 := by simp [hc]
  have hU : U.card ≤ 22 := by
    have ha := Finset.card_union_le (insert i (N i)) V
    have hb := Finset.card_insert_le i (N i)
    have hh := hd i
    change (insert i (N i) ∪ V).card ≤ 22
    omega
  have hsub : insert i T ⊆ U :=
    (Finset.insert_subset_insert _ ht).trans Finset.subset_union_left
  refine ⟨Uᶜ, by rw [Finset.card_compl]; omega,
    Finset.disjoint_left.mpr (fun r hr hq => Finset.mem_compl.mp hr (hsub hq)), ?_⟩
  intro r hr q hq hmem
  apply Finset.mem_compl.mp hr
  rcases Finset.mem_insert.mp hq with hqi | hqt
  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (hqi ▸ hmem))
  · by_cases hri : r = i
    · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl hri))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨q, hqt, Finset.mem_erase.mpr ⟨hri, hmem⟩⟩)

theorem remote_budget {I : Type} [DecidableEq I] (A B T F : Finset I) (i : I)
    (hA : A.card ≤ 4) (hB : B.card ≤ 4)
    (hiA : i ∈ A) (hiB : i ∈ B) (hiT : i ∉ T) (hc : T.card = 3)
    (hT : T ⊆ A ∪ B) (hd : Disjoint F (insert i T))
    (hFA : F ⊆ A) (hFB : F ⊆ B) : F.card ≤ 1 := by
  classical
  have hiF : i ∉ F := fun hm =>
    Finset.disjoint_left.mp hd hm (Finset.mem_insert_self _ _)
  have hu : F ∪ insert i T ⊆ A ∪ B :=
    Finset.union_subset (hFA.trans Finset.subset_union_left)
      (Finset.insert_subset (Finset.mem_union_left _ hiA) hT)
  have hh : insert i F ⊆ A ∩ B :=
    Finset.insert_subset (Finset.mem_inter.mpr ⟨hiA, hiB⟩)
      (fun r hr => Finset.mem_inter.mpr ⟨hFA hr, hFB hr⟩)
  have h₁ := Finset.card_le_card hu
  have h₂ := Finset.card_le_card hh
  rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem hiT, hc] at h₁
  rw [Finset.card_insert_of_notMem hiF] at h₂
  have h₃ := Finset.card_union_add_card_inter A B
  omega

end FCCount



end Problem
