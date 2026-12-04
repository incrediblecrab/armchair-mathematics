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

namespace MenuThree

variable {I : Type} [DecidableEq I] [Fintype I]

def ups (f : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ S ∧ f (insert i S) ≠ f S

def dns (f : Finset I → Bool) (S : Finset I) : Finset I :=
  S.filter fun i => f (S.erase i) ≠ f S

def Cap (f : Finset I → Bool) : Prop :=
  ∀ S, (ups f S).card + 3 * (dns f S).card ≤ if f S then 9 else 3

-- At r=3 a falling edge exhausts its rejecting endpoint's entire budget.
theorem seal {f : Finset I → Bool} (H : Cap f) (S : Finset I) (i j : I)
    (ht : f S = true) (hf : f (insert i S) = false) :
    f (insert j (insert i S)) = false := by
  by_cases hj : j ∈ insert i S
  · simpa [Finset.insert_eq_of_mem hj] using hf
  have hi : i ∉ S := by
    intro hi
    simp [Finset.insert_eq_of_mem hi, ht] at hf
  have hd : i ∈ dns f (insert i S) := by
    simp [dns, Finset.erase_insert hi, ht, hf]
  have hp := Finset.card_pos.mpr ⟨i, hd⟩
  have hcap : (ups f (insert i S)).card + 3 * (dns f (insert i S)).card ≤ 3 := by
    simpa [hf] using H (insert i S)
  cases hv : f (insert j (insert i S)) with
  | false => rfl
  | true =>
    have hu : j ∈ ups f (insert i S) := by simp [ups, hj, hv, hf]
    have hpos := Finset.card_pos.mpr ⟨j, hu⟩
    omega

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
    have hei : X.erase i = insert j S := by
      exact Finset.erase_insert (by simp [hne, his])
    have hej : X.erase j = insert i S := by
      dsimp [X]
      rw [Finset.insert_comm i j]
      exact Finset.erase_insert (by simp [Ne.symm hne, hjs])
    have hdi : i ∈ dns f X := Finset.mem_filter.mpr
      ⟨by simp [X], by simp [hei, hj, hx]⟩
    have hdj : j ∈ dns f X := Finset.mem_filter.mpr
      ⟨by simp [X], by simp [hej, hi, hx]⟩
    have hsub : ({i,j} : Finset I) ⊆ dns f X := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hdi
      · exact hdj
    have htwo : 2 ≤ (dns f X).card := by
      simpa [hne] using Finset.card_le_card hsub
    have hcap : (ups f X).card + 3 * (dns f X).card ≤ 3 := by simpa [hx] using H X
    omega

-- All good one-step extensions span an entirely accepting upper face.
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
    (ht : T.card = 3) (ha : f T = true) (hm : ∀ k ∈ T, f (T.erase k) = false)
    (S : Finset I) (hs : T ⊆ S) : f S = true := by
  have hd : T ⊆ dns f T := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨hk, by simp [hm k hk, ha]⟩
  have hd3 := Finset.card_le_card hd
  have hcap : (ups f T).card + 3 * (dns f T).card ≤ 9 := by simpa [ha] using H T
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

-- If B obstructs even one projection, EVERY coordinate of EVERY minimal
-- triple is a rejecting extension of B. Only a three-step cube is needed.
theorem bad_contains_triple_bit {f : Finset I → Bool} (H : Cap f)
    (B : Finset I) (i k a b : I) (hB : f B = true) (hi : f (insert i B) = false)
    (hc : ∀ S : Finset I, k ∈ S → a ∈ S → b ∈ S → f S = true) :
    f (insert k B) = false := by
  cases hk : f (insert k B) with
  | false => rfl
  | true =>
    let X := insert k B
    have hx : f X = true := hk
    have hix : f (insert i X) = false := by
      simpa only [X, Finset.insert_comm] using seal H B i k hB hi
    have hab : f (insert a (insert b X)) = true :=
      hc _ (by simp [X]) (by simp) (by simp)
    have hb : f (insert b X) = true := by
      cases hv : f (insert b X) with
      | true => rfl
      | false =>
        have hn := seal H X b a hx hv
        simp [hab] at hn
    have hib : f (insert i (insert b X)) = false := by
      simpa only [Finset.insert_comm] using seal H X i b hx hix
    have hn := seal H (insert b X) i a hb hib
    have hy : f (insert a (insert i (insert b X))) = true :=
      hc _ (by simp [X]) (by simp) (by simp)
    simp [hy] at hn

end MenuThree



end Problem
