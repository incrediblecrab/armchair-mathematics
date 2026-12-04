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

open scoped BigOperators

noncomputable def scFiber {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun x => f x = b).sup (sensitivityAt f)

theorem sc_le_fiber {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    sensitivityAt f x ≤ scFiber f (f x) := by
  classical
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ x, rfl⟩)

theorem sc_fiber_attain {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (b : Bool) (hb : ∃ x, f x = b) :
    ∃ y, f y = b ∧ scFiber f b ≤ sensitivityAt f y := by
  classical
  let S := Finset.univ.filter fun x => f x = b
  obtain ⟨x, hx⟩ := hb
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  obtain ⟨y, hy, hm⟩ := S.exists_max_image (sensitivityAt f) ⟨x, hxS⟩
  exact ⟨y, (Finset.mem_filter.mp hy).2, Finset.sup_le hm⟩

theorem sc_fiber_unreachable {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (b : Bool) (hb : ¬ ∃ x, f x = b) :
    scFiber f b = 0 := by
  classical
  have h : (Finset.univ.filter fun x => f x = b) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hb ⟨x, (Finset.mem_filter.mp hx).2⟩
  simp [scFiber, h]

def scWord {J : Type} {I : J → Type}
    (child : (j : J) → (I j → Bool) → Bool) (x : Sigma I → Bool) : J → Bool :=
  fun j => child j (fun i => x ⟨j, i⟩)

def scComp {J : Type} {I : J → Type} (g : (J → Bool) → Bool)
    (child : (j : J) → (I j → Bool) → Bool) (x : Sigma I → Bool) : Bool :=
  g (scWord child x)

theorem sc_bool {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

theorem sc_flip_word {J : Type} {I : J → Type}
    (child : (j : J) → (I j → Bool) → Bool) (x : Sigma I → Bool)
    (j : J) (i : I j)
    (h : child j (flip (fun k => x ⟨j,k⟩) {i}) ≠ child j (fun k => x ⟨j,k⟩)) :
    scWord child (flip x {⟨j,i⟩}) = flip (scWord child x) {j} := by
  classical
  funext l
  by_cases he : l = j
  · subst l
    have hr : (fun k : I j => flip x {⟨j,i⟩} ⟨j,k⟩) =
        flip (fun k => x ⟨j,k⟩) {i} := by
      funext k
      simp [flip]
    change child j _ = _
    rw [hr]
    simpa [flip, scWord] using sc_bool h
  · have hr : (fun k : I l => flip x {⟨j,i⟩} ⟨l,k⟩) =
        (fun k => x ⟨l,k⟩) := by
      funext k
      have hh : (Sigma.mk l k : Sigma I) ≠ ⟨j,i⟩ :=
        fun e => he (congrArg Sigma.fst e)
      simp [flip, hh]
    change child l _ = _
    rw [hr]
    simp [flip, he, scWord]

noncomputable def scDirs {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

theorem sc_row {J : Type} [Fintype J] {I : J → Type} [∀ j, Fintype (I j)]
    (g : (J → Bool) → Bool) (child : (j : J) → (I j → Bool) → Bool)
    (u : J → Bool) (hu : ∀ j, ∃ z, child j z = u j)
    (A : Finset J) (hA : ∀ j ∈ A, g (flip u {j}) ≠ g u) :
    (∑ j ∈ A, scFiber (child j) (u j)) ≤ scFiber (scComp g child) (g u) := by
  classical
  choose y hy hm using fun j => sc_fiber_attain (child j) (u j) (hu j)
  let X : Sigma I → Bool := fun p => y p.1 p.2
  have hX : scWord child X = u := funext hy
  have hFX : scComp g child X = g u := congrArg g hX
  calc
    (∑ j ∈ A, scFiber (child j) (u j)) ≤
        ∑ j ∈ A, (scDirs (child j) (y j)).card :=
      Finset.sum_le_sum fun j _ => hm j
    _ = (A.sigma fun j => scDirs (child j) (y j)).card := by rw [Finset.card_sigma]
    _ ≤ (scDirs (scComp g child) X).card := by
      apply Finset.card_le_card
      rintro ⟨j,i⟩ hji
      obtain ⟨hj, hi⟩ := Finset.mem_sigma.mp hji
      have hi' : child j (flip (y j) {i}) ≠ child j (y j) :=
        (Finset.mem_filter.mp hi).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change g (scWord child (flip X {⟨j,i⟩})) ≠ g (scWord child X)
      simpa only [sc_flip_word child X j i hi', hX] using
        (show g (flip u {j}) ≠ g u from hA j hj)
    _ ≤ scFiber (scComp g child) (g u) := by
      rw [← hFX]
      exact sc_le_fiber _ _



end Problem
