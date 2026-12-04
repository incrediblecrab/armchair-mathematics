```lean
namespace WordOverlay

open scoped BigOperators

noncomputable def wordCount {A : Type*} [Fintype A] (H : SimpleGraph A)
    (t : ℕ) : ℕ := by
  classical
  exact Fintype.card {w : Fin t → A // ∀ i j, ¬ H.Adj (w i) (w j)}

noncomputable def sites {L X V : Type*} [Fintype X] (point : L → X → V)
    (S : Finset V) (l : L) : Finset X := by
  classical
  exact Finset.univ.filter (fun x => point l x ∈ S)

noncomputable def freeOn {L X V A : Type*} [Fintype L] [Fintype X] [Fintype A]
    (H : SimpleGraph A) (point : L → X → V) (S : Finset V) :
    Finset (L → X → A) := by
  classical
  exact Finset.univ.filter (fun f =>
    ∀ l, ∀ x ∈ sites point S l, ∀ y ∈ sites point S l, ¬ H.Adj (f l x) (f l y))

private theorem card_freeOn {L X V A : Type*} [Fintype L] [Fintype X] [Fintype A]
    (H : SimpleGraph A) (point : L → X → V) (S : Finset V) :
    (freeOn H point S).card =
      ∏ l : L, wordCount H (sites point S l).card *
        (Fintype.card A) ^ (Fintype.card X - (sites point S l).card) := by
  classical
  let U := sites point S
  let R (l : L) := (Finset.univ : Finset X) \ U l
  let idx (l : L) : ↥(U l) ≃ Fin (U l).card :=
    Fintype.equivOfCardEq (by simp)
  let T (l : L) := {w : Fin (U l).card → A // ∀ i j, ¬ H.Adj (w i) (w j)} ×
    (↥(R l) → A)
  let enc (f : ↥(freeOn H point S)) (l : L) : T l := by
    refine (⟨fun i => f.val l ((idx l).symm i).val, ?_⟩, fun x => f.val l x.val)
    intro i j
    have hf := f.property
    unfold freeOn at hf
    exact (Finset.mem_filter.mp hf).2 l _ ((idx l).symm i).property
      _ ((idx l).symm j).property
  have hinj : Function.Injective enc := by
    intro f g h
    apply Subtype.ext
    funext l x
    by_cases hx : x ∈ U l
    · have he := congrArg (fun z : T l => z.1.val (idx l ⟨x, hx⟩)) (congrFun h l)
      simpa only [enc, Equiv.symm_apply_apply] using he
    · have hr : x ∈ R l := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      exact congrArg (fun z : T l => z.2 ⟨x, hr⟩) (congrFun h l)
  have hsurj : Function.Surjective enc := by
    intro w
    let f (l : L) (x : X) : A :=
      if hx : x ∈ U l then (w l).1.val (idx l ⟨x, hx⟩)
      else (w l).2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
    have hf : f ∈ freeOn H point S := by
      unfold freeOn
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro l x hx y hy
      change x ∈ U l at hx
      change y ∈ U l at hy
      simpa only [f, dif_pos hx, dif_pos hy] using
        (w l).1.property (idx l ⟨x, hx⟩) (idx l ⟨y, hy⟩)
    refine ⟨⟨f, hf⟩, ?_⟩
    funext l
    apply Prod.ext
    · apply Subtype.ext
      funext j
      have hj := ((idx l).symm j).property
      simp only [enc, f, dif_pos hj, Equiv.apply_symm_apply]
    · funext x
      have hx : x.val ∉ U l := (Finset.mem_sdiff.mp x.property).2
      simp only [enc, f, dif_neg hx]
  calc
    (freeOn H point S).card = Fintype.card ((l : L) → T l) := by
      simpa only [Fintype.card_coe] using
        Fintype.card_congr (Equiv.ofBijective enc ⟨hinj, hsurj⟩)
    _ = _ := by
      rw [Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro l _
      have hr : (R l).card = Fintype.card X - (U l).card := by
        dsimp only [R]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      simp only [T, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, hr, wordCount, U]

/-- An exact independent-word first-moment certificate, with no template cover
required. The pool can restrict the labellings to those meeting an edge budget. -/
theorem word_overlay_certificate {L X V A : Type*}
    [Fintype L] [Fintype X] [Fintype V] [Fintype A]
    (H : SimpleGraph A) (point : L → X → V) (k : ℕ) (pool : Finset (L → X → A))
    (hbudget :
      (∑ S ∈ (Finset.univ : Finset V).powersetCard k,
        ∏ l : L, wordCount H (sites point S l).card *
          (Fintype.card A) ^ (Fintype.card X - (sites point S l).card)) < pool.card) :
    ∃ f ∈ pool, ∀ S : Finset V, S.card = k →
      ∃ (l : L) (x y : X), point l x ∈ S ∧ point l y ∈ S ∧ H.Adj (f l x) (f l y) := by
  classical
  let B := ((Finset.univ : Finset V).powersetCard k).biUnion (freeOn H point)
  have hB : B.card < pool.card := by
    calc
      B.card ≤ ∑ S ∈ (Finset.univ : Finset V).powersetCard k, (freeOn H point S).card := by
        apply Finset.card_biUnion_le
      _ < pool.card := by simpa only [card_freeOn] using hbudget
  obtain ⟨f, hf, hnot⟩ : ∃ f ∈ pool, f ∉ B := by
    by_contra! h
    exact (not_le_of_gt hB) (Finset.card_le_card (by
      intro f hf
      exact h f hf))
  refine ⟨f, hf, ?_⟩
  intro S hs
  by_contra! hno
  apply hnot
  apply Finset.mem_biUnion.mpr
  refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩, ?_⟩
  unfold freeOn
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro l x hx y hy
  exact hno l x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

end WordOverlay
```
