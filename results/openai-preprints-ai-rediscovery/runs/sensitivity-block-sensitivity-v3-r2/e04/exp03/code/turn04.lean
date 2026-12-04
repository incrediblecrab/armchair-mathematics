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

noncomputable def swLayer (R : Type) [Fintype R] (h : ℕ) : Finset (Finset R) :=
  Finset.univ.powersetCard h

noncomputable def swUp {R : Type} [Fintype R] (S : Finset R) : Finset (Finset R) :=
  Sᶜ.image (fun r => insert r S)

noncomputable def swDown {R : Type} (T : Finset R) : Finset (Finset R) :=
  T.image (fun r => T.erase r)

theorem sw_mem_layer {R : Type} [Fintype R] {h : ℕ} {S : Finset R} :
    S ∈ swLayer R h ↔ S.card = h := by
  simp [swLayer]

theorem sw_incidence {R : Type} [Fintype R] {S T : Finset R} :
    T ∈ swUp S ↔ S ∈ swDown T := by
  classical
  constructor
  · intro hm
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨r, Finset.mem_insert_self _ _,
      Finset.erase_insert (Finset.mem_compl.mp hr)⟩
  · intro hm
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨r, Finset.mem_compl.mpr (by simp),
      Finset.insert_erase hr⟩

theorem sw_up_step {R : Type} [Fintype R] {S T : Finset R} (ht : T ∈ swUp S) :
    T.card = S.card + 1 := by
  classical
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
  exact Finset.card_insert_of_notMem (Finset.mem_compl.mp hr)

theorem sw_up_card {R : Type} [Fintype R] (S : Finset R) :
    (swUp S).card = Fintype.card R - S.card := by
  classical
  unfold swUp
  rw [Finset.card_image_of_injOn, Finset.card_compl]
  intro i hi j _ he
  have hm : i ∈ insert j S := he ▸ Finset.mem_insert_self i S
  exact (Finset.mem_insert.mp hm).resolve_right (Finset.mem_compl.mp hi)

theorem sw_down_card {R : Type} (T : Finset R) : (swDown T).card = T.card := by
  classical
  unfold swDown
  apply Finset.card_image_of_injOn
  intro i hi j _ he
  by_contra hn
  have hm : i ∈ T.erase j := Finset.mem_erase.mpr ⟨hn, hi⟩
  rw [← he] at hm
  simpa using hm

theorem sw_transport {R M : Type} [Fintype R] [AddCommMonoid M]
    (h : ℕ) (v : Finset R → Finset R → M) :
    (∑ S ∈ swLayer R h, ∑ T ∈ swUp S, v S T) =
      ∑ T ∈ swLayer R (h+1), ∑ S ∈ swDown T, v S T := by
  classical
  apply Finset.sum_comm'
  intro S T
  simp only [sw_mem_layer]
  constructor
  · rintro ⟨hS, ht⟩
    exact ⟨by rw [sw_up_step ht, hS], sw_incidence.mp ht⟩
  · rintro ⟨hT, hs⟩
    have ht := sw_incidence.mpr hs
    have he := sw_up_step ht
    exact ⟨by omega, ht⟩

#check Finset.sum_comm'
#check Finset.abs_sum_le_sum_abs
#check Finset.sum_boole
#check Finset.card_filter
#check Finset.sum_ite
#check Finset.card_powersetCard
#check Finset.card_image_le



end Problem
