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

noncomputable def tripleCyclicMask {T G : Type} [Sub G] (M : G → Finset (Fin 3))
    (i j : T × G) : Finset (Fin 3) :=
  if i.1 = j.1 then M (j.2 - i.2) else ∅

theorem triple_cyclic_diag {T G : Type} [AddCommGroup G] (M : G → Finset (Fin 3))
    (h0 : M 0 = ∅) (i : T × G) : tripleCyclicMask M i i = ∅ := by
  simp [tripleCyclicMask, h0]

theorem triple_cyclic_degrees {T G : Type} [Fintype T] [Fintype G] [AddCommGroup G]
    (M : G → Finset (Fin 3)) (i : T × G) :
    (∑ j, (tripleCyclicMask M i j).card) = (∑ u, (M u).card) ∧
    (∑ j, (tripleCyclicMask M j i).card) = (∑ u, (M u).card) := by
  classical
  let er : G ≃ G :=
    { toFun := fun j => j - i.2
      invFun := fun u => u + i.2
      left_inv := fun j => by simp
      right_inv := fun u => by simp }
  let ec : G ≃ G :=
    { toFun := fun j => i.2 - j
      invFun := fun u => i.2 - u
      left_inv := fun j => by abel
      right_inv := fun u => by abel }
  constructor
  · calc
      _ = ∑ j : G, (M (j - i.2)).card := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp [tripleCyclicMask, apply_ite Finset.card]
      _ = _ := er.sum_comp (fun u => (M u).card)
  · calc
      _ = ∑ j : G, (M (i.2 - j)).card := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp [tripleCyclicMask, apply_ite Finset.card]
      _ = _ := ec.sum_comp (fun u => (M u).card)

theorem triple_cyclic_term_iff {T G : Type} [Sub G] (M : G → Finset (Fin 3))
    (x : (T × G) × Fin 3 → Bool) (t : T) (i : G) :
    tripleTerm (tripleCyclicMask M) x (t, i) ↔
      tripleTerm (fun u v : G => M (v - u)) (fun p => x ((t, p.1), p.2)) i := by
  classical
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro j k hk
    exact h.2 (t, j) k (by simpa [tripleCyclicMask] using hk)
  · intro h
    refine ⟨h.1, ?_⟩
    rintro ⟨u, j⟩ k hk
    by_cases hu : t = u
    · subst u
      exact h.2 j k (by simpa [tripleCyclicMask] using hk)
    · simp [tripleCyclicMask, hu] at hk

theorem triple_cyclic_is_OR {T G : Type} [Sub G] (M : G → Finset (Fin 3))
    (x : (T × G) × Fin 3 → Bool) :
    tripleFun (tripleCyclicMask M) x = true ↔
      ∃ t : T, tripleFun (fun u v : G => M (v - u)) (fun p => x ((t, p.1), p.2)) = true := by
  classical
  have acc {J : Type} (N : J → J → Finset (Fin 3)) (z : J × Fin 3 → Bool) :
      tripleFun N z = true ↔ ∃ i, tripleTerm N z i := by simp [tripleFun]
  simp only [acc]
  constructor
  · rintro ⟨⟨t, i⟩, hi⟩
    exact ⟨t, i, (triple_cyclic_term_iff M x t i).mp hi⟩
  · rintro ⟨t, i, hi⟩
    exact ⟨(t, i), (triple_cyclic_term_iff M x t i).mpr hi⟩



end Problem
