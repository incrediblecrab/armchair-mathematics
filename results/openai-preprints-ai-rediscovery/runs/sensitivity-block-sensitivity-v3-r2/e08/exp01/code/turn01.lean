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

namespace MenuProjection

variable {I K : Type} [DecidableEq I] [Fintype K]

noncomputable def up (U : Finset I) (f : Finset I → Bool) (S : Finset I) : ℕ :=
  (U.filter fun j => j ∉ S ∧ f (insert j S) ≠ f S).card

noncomputable def down (U : Finset I) (f : Finset I → Bool) (S : Finset I) : ℕ :=
  (U.filter fun j => j ∈ S ∧ f (S.erase j) ≠ f S).card

def Menu (p q : ℕ) (U : Finset I) (f : Finset I → Bool) : Prop :=
  ∀ S ⊆ U, q * up U f S + p * down U f S ≤ if f S then 3*p else 3*q

-- Indexing the packing allows projected blocks to coincide without losing mass.
structure Witness (p q : ℕ) (U : Finset I) (f : Finset I → Bool)
    (B : K → Finset I) (w : K → ℝ) : Prop where
  origin : f ∅ = false
  menu : Menu p q U f
  rows : ∀ a, B a ⊆ U ∧ (B a).Nonempty ∧ f (B a) = true ∧ 0 < w a
  loads : ∀ j ∈ U, (∑ a : K, if j ∈ B a then w a else 0) ≤ 1

theorem menu_fix_one {p q : ℕ} {U : Finset I} {f : Finset I → Bool}
    (hm : Menu p q U f) {i : I} (hi : i ∈ U) :
    Menu p q (U.erase i) (fun S => f (insert i S)) := by
  intro S hS
  have hu : up (U.erase i) (fun T => f (insert i T)) S ≤ up U f (insert i S) := by
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hjU, hjS, hcross⟩ := Finset.mem_filter.mp hj
    obtain ⟨hji, hjU'⟩ := Finset.mem_erase.mp hjU
    exact Finset.mem_filter.mpr ⟨hjU', by simp [hji, hjS],
      by simpa only [Finset.insert_comm] using hcross⟩
  have hd : down (U.erase i) (fun T => f (insert i T)) S ≤ down U f (insert i S) := by
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hjU, hjS, hcross⟩ := Finset.mem_filter.mp hj
    obtain ⟨hji, hjU'⟩ := Finset.mem_erase.mp hjU
    have he : (insert i S).erase j = insert i (S.erase j) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_insert]
      grind
    exact Finset.mem_filter.mpr ⟨hjU', Finset.mem_insert_of_mem hjS, by rwa [he]⟩
  exact (Nat.add_le_add (Nat.mul_le_mul_left q hu) (Nat.mul_le_mul_left p hd)).trans
    (hm (insert i S) (Finset.insert_subset hi (hS.trans (Finset.erase_subset _ _))))

theorem project_one {p q : ℕ} {U : Finset I} {f : Finset I → Bool}
    {B : K → Finset I} {w : K → ℝ} (H : Witness p q U f B w)
    {i : I} (hi : i ∈ U) (hz : f {i} = false)
    (hext : ∀ a, i ∉ B a → f (insert i (B a)) = true) :
    Witness p q (U.erase i) (fun S => f (insert i S)) (fun a => (B a).erase i) w := by
  refine ⟨by simpa using hz, menu_fix_one H.menu hi, ?_, ?_⟩
  · intro a
    have ha : f (insert i ((B a).erase i)) = true := by
      by_cases hib : i ∈ B a
      · rw [Finset.insert_erase hib]
        exact (H.rows a).2.2.1
      · simpa [Finset.erase_eq_of_notMem hib] using hext a hib
    refine ⟨?_, ?_, ha, (H.rows a).2.2.2⟩
    · intro j hj
      obtain ⟨hji, hjB⟩ := Finset.mem_erase.mp hj
      exact Finset.mem_erase.mpr ⟨hji, (H.rows a).1 hjB⟩
    · apply Finset.nonempty_iff_ne_empty.mpr
      intro hempty
      simpa [hempty, hz] using ha
  · intro j hj
    obtain ⟨hji, hjU⟩ := Finset.mem_erase.mp hj
    simpa [Finset.mem_erase, hji] using H.loads j hjU

theorem obstruction_of_min_dimension {p q : ℕ} {U : Finset I} {f : Finset I → Bool}
    {B : K → Finset I} {w : K → ℝ} (H : Witness p q U f B w)
    (hmin : ∀ (V : Finset I) (g : Finset I → Bool) (C : K → Finset I),
      Witness p q V g C w → U.card ≤ V.card)
    {i : I} (hi : i ∈ U) (hz : f {i} = false) :
    ∃ a, i ∉ B a ∧ f (insert i (B a)) = false := by
  by_contra hn
  have hext (a : K) (ha : i ∉ B a) : f (insert i (B a)) = true := by
    cases hv : f (insert i (B a)) with
    | false => exact (hn ⟨a, ha, hv⟩).elim
    | true => rfl
  have hle := hmin _ _ _ (project_one H hi hz hext)
  have hc := Finset.card_erase_of_mem hi
  have hp := Finset.card_pos.mpr ⟨i, hi⟩
  omega

end MenuProjection



end Problem
