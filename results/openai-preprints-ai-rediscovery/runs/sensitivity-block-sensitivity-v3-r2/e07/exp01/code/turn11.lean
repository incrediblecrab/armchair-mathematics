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

namespace TrianglePacking

noncomputable def upCross {I : Type} [Fintype I]
    (g : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ S ∧ g (insert i S) ≠ g S

noncomputable def downCross {I : Type} [Fintype I]
    (g : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∈ S ∧ g (S.erase i) ≠ g S

private noncomputable def pull {I J : Type} (A : Finset I) (e : I → J)
    (S : Finset J) : Finset I :=
  A.filter fun i => e i ∈ S

private theorem pull_cross {I J : Type} [Fintype I] [Fintype J]
    (A : Finset I) (e : I → J) (he : Set.InjOn e (↑A : Set I))
    (g : Finset I → Bool) (S : Finset J) :
    (upCross (g ∘ pull A e) S).card ≤ (upCross g (pull A e S)).card ∧
    (downCross (g ∘ pull A e) S).card ≤ (downCross g (pull A e S)).card := by
  classical
  have hout (x : J) (hx : x ∉ A.image e) :
      pull A e (insert x S) = pull A e S ∧ pull A e (S.erase x) = pull A e S := by
    have hne (i : I) (hi : i ∈ A) : e i ≠ x :=
      fun h => hx (Finset.mem_image.mpr ⟨i, hi, h⟩)
    constructor <;> ext i <;> by_cases hi : i ∈ A
    all_goals first | simp [pull, hi, hne i hi] | simp [pull, hi]
  have hin (i : I) (hi : i ∈ A) :
      pull A e (insert (e i) S) = insert i (pull A e S) ∧
      pull A e (S.erase (e i)) = (pull A e S).erase i := by
    have heq (j : I) (hj : j ∈ A) : e j = e i ↔ j = i :=
      ⟨fun h => he hj hi h, congrArg e⟩
    have hne (j : I) (hj : j ∉ A) : j ≠ i := by
      rintro rfl
      exact hj hi
    constructor <;> ext j <;> by_cases hj : j ∈ A
    all_goals first | simp [pull, hj, heq j hj] | simp [pull, hj, hne j hj]
  constructor
  · suffices H : upCross (g ∘ pull A e) S ⊆ (upCross g (pull A e S)).image e from
      (Finset.card_le_card H).trans Finset.card_image_le
    intro x hx
    obtain ⟨_, hxs, hdiff⟩ := Finset.mem_filter.mp hx
    change g (pull A e (insert x S)) ≠ g (pull A e S) at hdiff
    by_cases hm : x ∈ A.image e
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · simp [pull, hxs]
      · rwa [← (hin i hi).1]
    · exact False.elim (hdiff (congrArg g (hout x hm).1))
  · suffices H : downCross (g ∘ pull A e) S ⊆ (downCross g (pull A e S)).image e from
      (Finset.card_le_card H).trans Finset.card_image_le
    intro x hx
    obtain ⟨_, hxs, hdiff⟩ := Finset.mem_filter.mp hx
    change g (pull A e (S.erase x)) ≠ g (pull A e S) at hdiff
    by_cases hm : x ∈ A.image e
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · simp [pull, hi, hxs]
      · rwa [← (hin i hi).2]
    · exact False.elim (hdiff (congrArg g (hout x hm).2))

def pairSlots {m : ℕ} (j : Fin m) : Finset (Fin m × Fin 2) :=
  ({j} : Finset (Fin m)) ×ˢ Finset.univ

/-- Restrict to disjoint blocks of size at most two and pad each to a
    pair. The resulting labeling need not be invariant under any swap.
    The two directional counts decrease separately, so all positive
    input weights and both output-dependent budgets are preserved. -/
theorem disjoint_pair_projection {I : Type} [Fintype I] {m : ℕ} (j₀ : Fin m)
    (B : Fin m → Finset I) (hd : ∀ j k, j ≠ k → Disjoint (B j) (B k))
    (hsize : ∀ j, (B j).card ≤ 2) :
    ∃ π : Finset (Fin m × Fin 2) → Finset I,
      π ∅ = ∅ ∧ (∀ j, π (pairSlots j) = B j) ∧
      ∀ (g : Finset I → Bool) S,
        (upCross (g ∘ π) S).card ≤ (upCross g (π S)).card ∧
        (downCross (g ∘ π) S).card ≤ (downCross g (π S)).card := by
  classical
  let code (j : Fin m) (i : ↥(B j)) : Fin 2 :=
    Fin.castLE (show Fintype.card ↥(B j) ≤ 2 by simpa using hsize j)
      (Fintype.equivFin _ i)
  have hc (j : Fin m) : Function.Injective (code j) := by
    intro a b hab
    apply (Fintype.equivFin _).injective
    apply Fin.ext
    exact congrArg Fin.val hab
  have unique {i : I} {j k : Fin m} (hj : i ∈ B j) (hk : i ∈ B k) : j = k := by
    by_contra h
    exact Finset.disjoint_left.mp (hd j k h) hj hk
  let A := Finset.univ.biUnion B
  have hA {i : I} : i ∈ A ↔ ∃ j, i ∈ B j := by simp [A]
  let e (i : I) : Fin m × Fin 2 :=
    if h : ∃ j, i ∈ B j then (h.choose, code h.choose ⟨i, h.choose_spec⟩)
    else (j₀, 0)
  have he {i : I} {j : Fin m} (hi : i ∈ B j) : e i = (j, code j ⟨i, hi⟩) := by
    have h : ∃ k, i ∈ B k := ⟨j, hi⟩
    dsimp only [e]
    rw [dif_pos h]
    have hk := unique h.choose_spec hi
    cases hk
    rfl
  have hinj : Set.InjOn e (↑A : Set I) := by
    intro a ha b hb hab
    obtain ⟨j, hj⟩ := hA.mp ha
    obtain ⟨k, hk⟩ := hA.mp hb
    rw [he hj, he hk] at hab
    have hjk : j = k := congrArg Prod.fst hab
    subst k
    exact congrArg Subtype.val (hc j (congrArg Prod.snd hab))
  refine ⟨pull A e, by simp [pull], ?_, pull_cross A e hinj⟩
  intro j
  ext i
  by_cases hi : i ∈ A
  · obtain ⟨k, hk⟩ := hA.mp hi
    by_cases hkj : k = j
    · subst k
      simp [pull, pairSlots, hi, he hk, hk]
    · have hnot : i ∉ B j := fun hj => hkj (unique hk hj)
      simp [pull, pairSlots, hi, he hk, hkj, hnot]
  · have hnot : i ∉ B j := fun hj => hi (hA.mpr ⟨j, hj⟩)
    simp [pull, hi, hnot]

end TrianglePacking



end Problem
