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

namespace MenuTwo

variable {I : Type} [DecidableEq I] [Fintype I]

def ups (f : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ S ∧ f (insert i S) ≠ f S

def dns (f : Finset I → Bool) (S : Finset I) : Finset I :=
  S.filter fun i => f (S.erase i) ≠ f S

def Cap (f : Finset I → Bool) : Prop :=
  ∀ S, (ups f S).card + 2 * (dns f S).card ≤ if f S then 6 else 3

def PosCert (f : Finset I → Bool) (T : Finset I) : Prop :=
  ∀ S : Finset I, T ⊆ S → f S = true

theorem join {f : Finset I → Bool} (H : Cap f) (S : Finset I) (i j : I)
    (hne : i ≠ j) (hi : f (insert i S) = true) (hj : f (insert j S) = true) :
    f (insert i (insert j S)) = true := by
  by_cases his : i ∈ S
  · simpa [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem his : i ∈ insert j S)] using hj
  by_cases hjs : j ∈ S
  · simpa [Finset.insert_eq_of_mem hjs] using hi
  let X := insert i (insert j S)
  change f X = true
  cases hx : f X with
  | true => rfl
  | false =>
    have hei : X.erase i = insert j S := Finset.erase_insert (by simp [hne, his])
    have hej : X.erase j = insert i S := by
      dsimp [X]
      rw [Finset.insert_comm i j]
      exact Finset.erase_insert (by simp [Ne.symm hne, hjs])
    have hdi : i ∈ dns f X := Finset.mem_filter.mpr
      ⟨by simp [X], by simp [hei, hj, hx]⟩
    have hdj : j ∈ dns f X := Finset.mem_filter.mpr
      ⟨by simp [X], by simp [hej, hi, hx]⟩
    have hsub : ({i,j} : Finset I) ⊆ dns f X :=
      Finset.insert_subset hdi (Finset.singleton_subset_iff.mpr hdj)
    have htwo : 2 ≤ (dns f X).card := by
      simpa [hne] using Finset.card_le_card hsub
    have hcap : (ups f X).card + 2 * (dns f X).card ≤ 3 := by simpa [hx] using H X
    omega

theorem good_face {f : Finset I → Bool} (H : Cap f) (B D : Finset I)
    (hB : f B = true) (hg : ∀ k ∈ D, f (insert k B) = true) :
    f (B ∪ D) = true := by
  induction D using Finset.induction_on generalizing B with
  | empty => simpa using hB
  | @insert k D hk ih =>
    have hBk := hg k (Finset.mem_insert_self _ _)
    have he : B ∪ insert k D = insert k B ∪ D := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [he]
    apply ih (insert k B) hBk
    intro j hj
    exact join H B j k (fun eq => hk (eq ▸ hj)) (hg j (Finset.mem_insert_of_mem hj)) hBk

theorem triple_certificate {f : Finset I → Bool} (H : Cap f) {T : Finset I}
    (ht : T.card = 3) (ha : f T = true) (hm : ∀ k ∈ T, f (T.erase k) = false) :
    PosCert f T := by
  have hd : T ⊆ dns f T :=
    fun k hk => Finset.mem_filter.mpr ⟨hk, by simp [hm k hk, ha]⟩
  have hd3 := Finset.card_le_card hd
  have hcap : (ups f T).card + 2 * (dns f T).card ≤ 6 := by simpa [ha] using H T
  intro S hs
  have hg (k : I) : f (insert k T) = true := by
    by_cases hk : k ∈ T
    · simpa [Finset.insert_eq_of_mem hk] using ha
    cases hv : f (insert k T) with
    | true => rfl
    | false =>
      have hu : k ∈ ups f T := by simp [ups, hk, hv, ha]
      have hp := Finset.card_pos.mpr ⟨k, hu⟩
      omega
  simpa [Finset.union_eq_right.mpr hs] using good_face H T S ha (fun k _ => hg k)

-- Each bad extension i produces a transversal of the positive certificates.
-- It contains ALL the other bad directions, and costs at most |ups f B|.
theorem blocker_cover {f : Finset I → Bool} (H : Cap f) (B : Finset I)
    (hB : f B = true) {i : I} (hi : i ∈ ups f B) :
    ∃ C : Finset I, (ups f B).erase i ⊆ C ∧ C.card ≤ (ups f B).card ∧
      ∀ T : Finset I, PosCert f T → ¬ Disjoint T C := by
  let D := (ups f B).erase i
  obtain ⟨hiB, hcross⟩ := (Finset.mem_filter.mp hi).2
  have hfall : f (insert i B) = false := by cases hv : f (insert i B) <;> simp_all
  let Z := Finset.univ.filter fun S : Finset I =>
    insert i B ⊆ S ∧ Disjoint S D ∧ f S = false
  have hbase : insert i B ∈ Z := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, ?_, hfall⟩
    apply Finset.disjoint_left.mpr
    intro j hj hjD
    obtain ⟨hji, hjup⟩ := Finset.mem_erase.mp hjD
    exact (Finset.mem_insert.mp hj).elim hji (Finset.mem_filter.mp hjup).2.1
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨_, hbase⟩
  obtain ⟨hBS, hSD, hS⟩ := (Finset.mem_filter.mp hSZ).2
  have hiS := hBS (Finset.mem_insert_self i B)
  have hBer : B ⊆ S.erase i := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_, hBS (Finset.mem_insert_of_mem hj)⟩
    exact fun he => hiB (he ▸ hj)
  have hg (j : I) (hj : j ∈ S.erase i) : f (insert j B) = true := by
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
    by_cases hjB : j ∈ B
    · simpa [Finset.insert_eq_of_mem hjB] using hB
    cases hv : f (insert j B) with
    | true => rfl
    | false =>
      exact False.elim (Finset.disjoint_left.mp hSD hjS (Finset.mem_erase.mpr
        ⟨hji, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjB, by simp [hv, hB]⟩⟩))
  have hgood : f (S.erase i) = true := by
    simpa [Finset.union_eq_right.mpr hBer] using good_face H B (S.erase i) hB hg
  have hdn : i ∈ dns f S := Finset.mem_filter.mpr ⟨hiS, by simp [hgood, hS]⟩
  have hpos := Finset.card_pos.mpr ⟨i, hdn⟩
  have hcap : (ups f S).card + 2 * (dns f S).card ≤ 3 := by simpa [hS] using H S
  refine ⟨D ∪ ups f S, Finset.subset_union_left, ?_, ?_⟩
  · have hc := Finset.card_union_le D (ups f S)
    have hd : D.card = (ups f B).card - 1 := Finset.card_erase_of_mem hi
    have hp := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  · intro T ht hdis
    have hTS : T ⊆ S := by
      intro j hj
      by_contra hn
      have hav := Finset.disjoint_left.mp hdis hj
      have hjD : j ∉ D := fun h => hav (Finset.mem_union_left _ h)
      have hout : insert j S ∉ Z := by
        intro hh
        have hle := hmax (insert j S) hh
        simp [hn] at hle
      have hf : f (insert j S) = true := by
        cases hv : f (insert j S) with
        | true => rfl
        | false =>
          apply False.elim
          apply hout
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun k hk => Finset.mem_insert_of_mem (hBS hk), ?_, hv⟩
          apply Finset.disjoint_left.mpr
          intro k hk hkD
          exact (Finset.mem_insert.mp hk).elim (fun he => hjD (he ▸ hkD))
            (fun he => Finset.disjoint_left.mp hSD he hkD)
      exact hav (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hn, by simp [hf, hS]⟩))
    simp [hS] at *

end MenuTwo



end Problem
