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

def tripleTerm {I : Type} (N : I → I → Finset (Fin 3))
    (x : I × Fin 3 → Bool) (i : I) : Prop :=
  (∀ k, x (i, k) = true) ∧ (∀ j, ∀ k ∈ N i j, x (j, k) = false)

noncomputable def tripleFun {I : Type} (N : I → I → Finset (Fin 3))
    (x : I × Fin 3 → Bool) : Bool :=
  if ∃ i, tripleTerm N x i then true else false

noncomputable def tripleMismatch {I : Type} [Fintype I] (N : I → I → Finset (Fin 3))
    (x : I × Fin 3 → Bool) (i : I) : Finset (I × Fin 3) :=
  Finset.univ.filter fun p =>
    (p.1 = i ∨ p.2 ∈ N i p.1) ∧ x p ≠ decide (p.1 = i)

theorem triple_term_agree {I : Type} (N : I → I → Finset (Fin 3))
    (hdiag : ∀ i, N i i = ∅) (x : I × Fin 3 → Bool) (i : I) :
    tripleTerm N x i ↔
      ∀ p : I × Fin 3, (p.1 = i ∨ p.2 ∈ N i p.1) → x p = decide (p.1 = i) := by
  classical
  constructor
  · intro ht
    rintro ⟨j, k⟩ hp
    change j = i ∨ k ∈ N i j at hp
    change x (j, k) = decide (j = i)
    rcases hp with rfl | hk
    · simpa using ht.1 k
    · have hji : j ≠ i := by rintro rfl; simp [hdiag] at hk
      simpa [hji] using ht.2 j k hk
  · intro h
    constructor
    · intro k
      simpa using h (i, k) (Or.inl rfl)
    · intro j k hk
      have hji : j ≠ i := by rintro rfl; simp [hdiag] at hk
      simpa [hji] using h (j, k) (Or.inr hk)

theorem triple_mismatch_subset {I : Type} [Fintype I] (N : I → I → Finset (Fin 3))
    (hdiag : ∀ i, N i i = ∅) (x : I × Fin 3 → Bool) (i : I)
    (B : Finset (I × Fin 3)) (ht : tripleTerm N (flip x B) i) :
    tripleMismatch N x i ⊆ B := by
  classical
  intro p hp
  obtain ⟨hfix, hne⟩ := (Finset.mem_filter.mp hp).2
  by_contra hb
  have he := (triple_term_agree N hdiag _ i).mp ht p hfix
  exact hne (by simpa [flip, hb] using he)

theorem triple_mismatch_realizes {I : Type} [Fintype I] (N : I → I → Finset (Fin 3))
    (hdiag : ∀ i, N i i = ∅) (x : I × Fin 3 → Bool) (i : I) :
    tripleTerm N (flip x (tripleMismatch N x i)) i := by
  classical
  apply (triple_term_agree N hdiag _ i).mpr
  intro p hfix
  by_cases he : x p = decide (p.1 = i)
  · have hn : p ∉ tripleMismatch N x i := fun hp => (Finset.mem_filter.mp hp).2.2 he
    simpa [flip, hn] using he
  · have hm : p ∈ tripleMismatch N x i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix, he⟩
    have swap (u v : Bool) (hne : u ≠ v) : (!u) = v := by
      cases u <;> cases v <;> simp_all
    simpa [flip, hm] using swap _ _ he

theorem triple_mismatch_nonempty {I : Type} [Fintype I] (N : I → I → Finset (Fin 3))
    (hdiag : ∀ i, N i i = ∅) (x : I × Fin 3 → Bool) (hx : tripleFun N x = false)
    (i : I) : (tripleMismatch N x i).Nonempty := by
  classical
  apply Finset.nonempty_iff_ne_empty.mpr
  intro he
  have ht := triple_mismatch_realizes N hdiag x i
  have hzero : flip x ∅ = x := by funext p; simp [flip]
  rw [he, hzero] at ht
  simp [tripleFun, show ∃ j, tripleTerm N x j from ⟨i, ht⟩] at hx

theorem triple_reject_sensitivity_exact {I : Type} [Fintype I]
    (N : I → I → Finset (Fin 3)) (hdiag : ∀ i, N i i = ∅)
    (x : I × Fin 3 → Bool) (hx : tripleFun N x = false) :
    sensitivityAt (tripleFun N) x =
      (Finset.univ.filter fun p => ∃ i, tripleMismatch N x i = {p}).card := by
  classical
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx]
  constructor
  · intro h
    by_cases ex : ∃ i, tripleTerm N (flip x {p}) i
    · obtain ⟨i, ht⟩ := ex
      have hsub := triple_mismatch_subset N hdiag x i {p} ht
      obtain ⟨q, hq⟩ := triple_mismatch_nonempty N hdiag x hx i
      have he : q = p := Finset.mem_singleton.mp (hsub hq)
      refine ⟨i, le_antisymm hsub ?_⟩
      exact Finset.singleton_subset_iff.mpr (he ▸ hq)
    · simp [tripleFun, ex] at h
  · rintro ⟨i, he⟩
    have ht := triple_mismatch_realizes N hdiag x i
    rw [he] at ht
    simp [tripleFun, show ∃ j, tripleTerm N (flip x {p}) j from ⟨i, ht⟩]

theorem triple_minimal_reaching_iff {I : Type} [Fintype I]
    (N : I → I → Finset (Fin 3)) (hdiag : ∀ i, N i i = ∅)
    (x : I × Fin 3 → Bool) (B : Finset (I × Fin 3)) :
    (tripleFun N (flip x B) = true ∧
      ∀ A : Finset (I × Fin 3), A < B → tripleFun N (flip x A) = false) ↔
    (∃ i, B = tripleMismatch N x i) ∧ ∀ j, ¬ tripleMismatch N x j < B := by
  classical
  have acc (A : Finset (I × Fin 3)) :
      tripleFun N (flip x A) = true ↔ ∃ i, tripleTerm N (flip x A) i := by
    simp [tripleFun]
  constructor
  · rintro ⟨hb, hmin⟩
    have hn (j : I) : ¬ tripleMismatch N x j < B := by
      intro hj
      have ha := (acc _).mpr ⟨j, triple_mismatch_realizes N hdiag x j⟩
      rw [hmin _ hj] at ha
      contradiction
    obtain ⟨i, ht⟩ := (acc B).mp hb
    refine ⟨⟨i, ?_⟩, hn⟩
    by_contra he
    exact hn i (lt_of_le_of_ne (triple_mismatch_subset N hdiag x i B ht) (Ne.symm he))
  · rintro ⟨⟨i, rfl⟩, hn⟩
    refine ⟨(acc _).mpr ⟨i, triple_mismatch_realizes N hdiag x i⟩, ?_⟩
    intro A hA
    by_cases ex : ∃ j, tripleTerm N (flip x A) j
    · obtain ⟨j, ht⟩ := ex
      exact (hn j (lt_of_le_of_lt (triple_mismatch_subset N hdiag x j A ht) hA)).elim
    · simp [tripleFun, ex]



end Problem
