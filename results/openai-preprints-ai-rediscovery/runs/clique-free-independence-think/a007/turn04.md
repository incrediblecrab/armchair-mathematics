```lean
/-- At least half the labelings meet twice the mean edge budget. Take `L i` to
be the ordered pairs of distinct points on common lines of direction `i`, and
`w` to be the adjacency indicator of the gadget. The resulting `good` can be
used in `line_template_overlay_selection`; no regularity of the gadget or
independence between different pairs on a line is needed. -/
theorem line_overlay_half_within_edge_budget
    {I V C : Type*} [Fintype I] [Fintype V] [Fintype C]
    (L : I → Finset (V × V)) (hL : ∀ i, ∀ p ∈ L i, p.1 ≠ p.2)
    (w : C → C → ℕ) :
    ∃ good : Finset (I → V → C),
      Fintype.card (I → V → C) ≤ 2 * good.card ∧
      ∀ f ∈ good,
        Fintype.card C ^ 2 * (∑ i : I, ∑ p ∈ L i, w (f i p.1) (f i p.2)) ≤
          2 * (∑ i : I, (L i).card) * (∑ a : C, ∑ b : C, w a b) := by
  classical
  let F := I → V → C
  let W := ∑ a : C, ∑ b : C, w a b
  let budget := (∑ i : I, (L i).card) * W
  let cost (f : F) :=
    Fintype.card C ^ 2 * (∑ i : I, ∑ p ∈ L i, w (f i p.1) (f i p.2))
  have hpair (i : I) (x y : V) (hxy : x ≠ y) :
      Fintype.card C ^ 2 * (∑ f : F, w (f i x) (f i y)) = Fintype.card F * W := by
    let patch (f : F) (z : C × C) : F :=
      Function.update f i (Function.update (Function.update (f i) x z.1) y z.2)
    have hpx (f : F) (z : C × C) : patch f z i x = z.1 := by
      simp [patch, Function.update, hxy]
    have hpy (f : F) (z : C × C) : patch f z i y = z.2 := by
      simp [patch]
    have hrestore (f : F) (z : C × C) : patch (patch f z) (f i x, f i y) = f := by
      funext j v
      by_cases hj : j = i
      · subst j
        by_cases hx : v = x
        · subst v
          exact hpx _ _
        · by_cases hy : v = y
          · subst v
            exact hpy _ _
          · simp [patch, Function.update, hx, hy]
      · simp [patch, Function.update, hj]
    let sw (p : F × (C × C)) : F × (C × C) :=
      (patch p.1 p.2, (p.1 i x, p.1 i y))
    have hinv : Function.Involutive sw := by
      rintro ⟨f, z⟩
      exact Prod.ext (hrestore f z) (Prod.ext (hpx f z) (hpy f z))
    let e : (F × (C × C)) ≃ (F × (C × C)) := ⟨sw, sw, hinv, hinv⟩
    let g (p : F × (C × C)) := w (p.1 i x) (p.1 i y)
    calc
      _ = ∑ p : F × (C × C), g p := by
        simp [g, Fintype.sum_prod_type, pow_two, Finset.mul_sum, Nat.mul_assoc]
      _ = ∑ p : F × (C × C), g (e p) := (Equiv.sum_comp e g).symm
      _ = ∑ _f : F, ∑ a : C, ∑ b : C, w a b := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro f _
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        change w (patch f (a,b) i x) (patch f (a,b) i y) = w a b
        rw [hpx, hpy]
      _ = _ := by simp [W]
  have hswap : (∑ f : F, ∑ i : I, ∑ p ∈ L i, w (f i p.1) (f i p.2)) =
      ∑ i : I, ∑ p ∈ L i, ∑ f : F, w (f i p.1) (f i p.2) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have htotal : (∑ f : F, cost f) = Fintype.card F * budget := by
    calc
      _ = Fintype.card C ^ 2 *
          (∑ f : F, ∑ i : I, ∑ p ∈ L i, w (f i p.1) (f i p.2)) := by
        simp only [cost, Finset.mul_sum]
      _ = ∑ i : I, ∑ p ∈ L i, Fintype.card C ^ 2 *
          (∑ f : F, w (f i p.1) (f i p.2)) := by
        rw [hswap]
        simp only [Finset.mul_sum]
      _ = ∑ i : I, ∑ _p ∈ L i, Fintype.card F * W :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p hp =>
          hpair i p.1 p.2 (hL i p hp)
      _ = ∑ i : I, (L i).card * (Fintype.card F * W) := by simp
      _ = (∑ i : I, (L i).card) * (Fintype.card F * W) := by rw [Finset.sum_mul]
      _ = _ := by dsimp only [budget]; ac_rfl
  let good := Finset.univ.filter fun f : F => cost f ≤ 2 * budget
  let bad := (Finset.univ : Finset F) \ good
  have hcards : bad.card + good.card = Fintype.card F := by
    dsimp only [bad]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ good), Finset.card_univ]
    exact Nat.sub_add_cancel (by simpa using Finset.card_le_card (Finset.subset_univ good))
  have hbad : bad.card * (2 * budget + 1) ≤ Fintype.card F * budget := calc
    _ = ∑ _f ∈ bad, 2 * budget + 1 := by simp
    _ ≤ ∑ f ∈ bad, cost f := by
      apply Finset.sum_le_sum
      intro f hf
      have hn : ¬ cost f ≤ 2 * budget := fun he =>
        (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      omega
    _ ≤ ∑ f : F, cost f := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := htotal
  refine ⟨good, ?_, ?_⟩
  · change Fintype.card F ≤ 2 * good.card
    by_contra! hn
    have hl : Fintype.card F ≤ 2 * bad.card := by omega
    have hp : 0 < bad.card := by omega
    have hm := Nat.mul_le_mul_right budget hl
    nlinarith only [hm, hbad, hp]
  · intro f hf
    have he : cost f ≤ 2 * budget := (Finset.mem_filter.mp hf).2
    simpa only [cost, budget, W, Nat.mul_assoc] using he
```
