```lean
namespace DemandCuts

theorem doubling_sibling_colors {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {Y V : Type*} [Fintype Y] (p : Y → S) (part : ℕ → Y → V)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (near : ∀ i x y, dist (p x) (p y) < r i → part i x = part i y)
    (diam : ∀ i x y, part (i+1) x = part (i+1) y → dist (p x) (p y) ≤ 648*r i) :
    ∃ col : ℕ → Y → Fin (b^11), ∀ i x y, part (i+1) x = part (i+1) y →
      (col i x = col i y ↔ part i x = part i y) := by
  classical
  let B (i : ℕ) (v : V) :=
    (Finset.univ.filter (fun x : Y => part (i+1) x = v)).image (part i)
  have memB (i : ℕ) (v : V) (x : Y) (hx : part (i+1) x = v) :
      part i x ∈ B i v :=
    Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have bound (i : ℕ) (v : V) : Fintype.card ↥(B i v) ≤ b^11 := by
    by_cases h : ∃ o, part (i+1) o = v
    · obtain ⟨o, ho⟩ := h
      have reps (z : ↥(B i v)) : ∃ x : Y, part (i+1) x = v ∧ part i x = z.val := by
        obtain ⟨x, hx, he⟩ := Finset.mem_image.mp z.property
        exact ⟨x, (Finset.mem_filter.mp hx).2, he⟩
      choose rep hparent hchild using reps
      have H := prism_pack_labels hb (fun z => p (rep z)) (r i / 2)
        (by linarith [hr i]) 11 (p o) Finset.univ (by
          intro z _
          have D := diam i (rep z) o ((hparent z).trans ho.symm)
          norm_num
          linarith [hr i]) (by
          intro z _ w _ hne
          by_contra! hlt
          have hd : dist (p (rep z)) (p (rep w)) < r i := by linarith only [hlt]
          apply hne
          exact Subtype.ext ((hchild z).symm.trans ((near i _ _ hd).trans (hchild w))))
      simpa only [Finset.card_univ] using H
    · have he : B i v = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hz
        exact h ⟨x, (Finset.mem_filter.mp hx).2⟩
      simp [he]
  let enc (i : ℕ) (v : V) : ↥(B i v) ↪ Fin (b^11) :=
    ⟨fun z => ⟨(Fintype.equivFin _ z).val,
        (Fintype.equivFin _ z).isLt.trans_le (bound i v)⟩,
      fun _ _ he => (Fintype.equivFin _).injective (Fin.ext (congrArg Fin.val he))⟩
  let label (i : ℕ) (v : V) (x : Y) (hx : part (i+1) x = v) : Fin (b^11) :=
    enc i v ⟨part i x, memB i v x hx⟩
  let col (i : ℕ) (x : Y) := label i (part (i+1) x) x rfl
  have eqLabel (i : ℕ) (x : Y) (v : V) (hx : part (i+1) x = v) :
      col i x = label i v x hx := by subst v; rfl
  refine ⟨col, ?_⟩
  intro i x y hxy
  rw [eqLabel i x _ hxy, eqLabel i y _ rfl]
  exact ⟨fun he => congrArg Subtype.val ((enc i _).injective he),
    fun he => congrArg (enc i _) (Subtype.ext he)⟩

end DemandCuts
```
