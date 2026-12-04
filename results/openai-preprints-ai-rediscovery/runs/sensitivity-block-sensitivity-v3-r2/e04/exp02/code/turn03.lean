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

theorem triple_class_reject_witness {I K : Type} [Fintype I] [DecidableEq K]
    (N : I → I → Finset (Fin 3)) (hdiag : ∀ i, N i i = ∅)
    (c : I → K) (g : I → Fin 3)
    (hmiss : ∀ i j, c i = c j → ∀ k ∈ N i j, k = g j) (q : K) :
    ∃ x, tripleFun N x = false ∧
      (Finset.univ.filter fun i => c i = q).card ≤ sensitivityAt (tripleFun N) x := by
  classical
  let x : I × Fin 3 → Bool := fun p => decide (c p.1 = q ∧ p.2 ≠ g p.1)
  have hn : ¬ ∃ i, tripleTerm N x i := by
    rintro ⟨i, hi⟩
    simpa [x] using hi.1 (g i)
  have hx : tripleFun N x = false := by simp [tripleFun, hn]
  have hs (i : I) (hi : c i = q) : tripleFun N (flip x {(i, g i)}) = true := by
    have ht : tripleTerm N (flip x {(i, g i)}) i := by
      constructor
      · intro k
        by_cases he : k = g i
        · subst k
          simp [flip, x]
        · simp [flip, x, hi, he]
      · intro j k hk
        have hji : j ≠ i := by
          rintro rfl
          simpa [hdiag] using hk
        by_cases hj : c j = q
        · have he := hmiss i j (hi.trans hj.symm) k hk
          simp [flip, x, hji, he]
        · simp [flip, x, hji, hj]
    simp [tripleFun, show ∃ j, tripleTerm N (flip x {(i, g i)}) j from ⟨i, ht⟩]
  let S := Finset.univ.filter fun i => c i = q
  let D := Finset.univ.filter fun p => tripleFun N (flip x {p}) ≠ tripleFun N x
  let F : ↥S → ↥D := fun i =>
    ⟨(i.val, g i.val), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hs i.val (Finset.mem_filter.mp i.property).2, hx]
      decide⟩⟩
  have hF : Function.Injective F := by
    intro i j hij
    exact Subtype.ext (congrArg (fun p : ↥D => p.val.1) hij)
  refine ⟨x, hx, ?_⟩
  change S.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

theorem triple_color_population {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    (N : I → I → Finset (Fin 3)) (hdiag : ∀ i, N i i = ∅)
    (c : I → K) (g : I → Fin 3)
    (hmiss : ∀ i j, c i = c j → ∀ k ∈ N i j, k = g j) :
    Fintype.card I ≤ Fintype.card K * sensitivity (tripleFun N) := by
  classical
  let S (q : K) := Finset.univ.filter fun i => c i = q
  have hb (q : K) : (S q).card ≤ sensitivity (tripleFun N) := by
    obtain ⟨x, _, h⟩ := triple_class_reject_witness N hdiag c g hmiss q
    exact h.trans (Finset.le_sup (f := sensitivityAt (tripleFun N)) (Finset.mem_univ x))
  have hsum : ∑ q, (S q).card = Fintype.card I := by
    simp only [S, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  calc
    Fintype.card I = ∑ q, (S q).card := hsum.symm
    _ ≤ ∑ _q : K, sensitivity (tripleFun N) := Finset.sum_le_sum fun q _ => hb q
    _ = _ := by simp



end Problem
