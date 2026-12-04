```lean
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
```
