```lean
open scoped ENNReal

/-- On product sections, certificates for incompatible direction menus can be
spliced. The error is controlled by one-coordinate overlaps *outside* the
rails. In particular it vanishes if distinct menus have essentially disjoint
supports in both coordinates at almost every height. The repair sets themselves
need not be rectangles. -/
theorem railSplice_integrated_cover_bound
    {H X Y I : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype I] [Nonempty I]
    (dh : Measure H) (dx : Measure X) (dy : Measure Y)
    (A R : H → Set X) (B S : H → Set Y)
    (F : H → I → Set X) (G : H → I → Set Y)
    (C : H → I → Set (X × Y)) (σ : H → I → Measure (X × Y))
    (w err : H → ℝ≥0∞)
    (hbox : ∀ t i, C t i ⊆ F t i ×ˢ G t i)
    (hcover : ∀ t, ∀ x ∈ A t, ∀ y ∈ B t,
      x ∈ R t ∨ y ∈ S t ∨ ∃ i, (x, y) ∈ C t i)
    (hmass : ∀ t i, w t ≤ σ t i (A t ×ˢ B t))
    (hrow : ∀ t i (D : Set X), σ t i (D ×ˢ Set.univ) ≤ dx D)
    (hcol : ∀ t i (E : Set Y), σ t i (Set.univ ×ˢ E) ≤ dy E)
    (herrX : ∀ t, dx {x | x ∈ A t \ R t ∧
      ∃ i j : I, i ≠ j ∧ x ∈ F t i ∧ x ∈ F t j} ≤ err t)
    (herrY : ∀ t, dy {y | y ∈ B t \ S t ∧
      ∃ i j : I, i ≠ j ∧ y ∈ G t i ∧ y ∈ G t j} ≤ err t)
    (hrail : Measurable (fun t => dx (R t) + dy (S t)))
    (hprice : ∀ i, Measurable (fun t => σ t i (C t i))) :
    (∫⁻ t, w t ∂dh) ≤ (∫⁻ t, dx (R t) + dy (S t) ∂dh) +
      (∑ i, ∫⁻ t, σ t i (C t i) ∂dh) + ∫⁻ t, err t ∂dh := by
  classical
  have slice (t : H) :
      w t ≤ dx (R t) + dy (S t) + (∑ i, σ t i (C t i)) + err t := by
    let D : Set X := {x | x ∈ A t \ R t ∧
      ∃ i j : I, i ≠ j ∧ x ∈ F t i ∧ x ∈ F t j}
    let E : Set Y := {y | y ∈ B t \ S t ∧
      ∃ i j : I, i ≠ j ∧ y ∈ G t i ∧ y ∈ G t j}
    let L : Set (X × Y) := R t ×ˢ Set.univ
    let M : Set (X × Y) := Set.univ ×ˢ S t
    have charge (i : I) (Q : Set (X × Y))
        (hc : A t ×ˢ B t ⊆ ((L ∪ M) ∪ C t i) ∪ Q)
        (hq : σ t i Q ≤ err t) :
        w t ≤ dx (R t) + dy (S t) + (∑ j, σ t j (C t j)) + err t := by
      have hLM : σ t i (L ∪ M) ≤ dx (R t) + dy (S t) :=
        (measure_union_le _ _).trans (add_le_add (hrow t i (R t)) (hcol t i (S t)))
      have hi : σ t i (C t i) ≤ ∑ j, σ t j (C t j) :=
        Finset.single_le_sum (fun j _ => zero_le (σ t j (C t j))) (Finset.mem_univ i)
      calc
        w t ≤ σ t i (A t ×ˢ B t) := hmass t i
        _ ≤ σ t i (((L ∪ M) ∪ C t i) ∪ Q) := measure_mono hc
        _ ≤ σ t i ((L ∪ M) ∪ C t i) + σ t i Q := measure_union_le _ _
        _ ≤ (σ t i (L ∪ M) + σ t i (C t i)) + σ t i Q :=
          add_le_add (measure_union_le _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add hLM hi) hq
    let i₀ : I := Classical.choice ‹Nonempty I›
    by_cases hD : A t \ R t ⊆ D
    · apply charge i₀ (D ×ˢ Set.univ) _ ((hrow t i₀ D).trans (herrX t))
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      by_cases hr : x ∈ R t
      · exact Or.inl (Or.inl (Or.inl ⟨hr, Set.mem_univ y⟩))
      · exact Or.inr ⟨hD ⟨hx, hr⟩, Set.mem_univ y⟩
    by_cases hE : B t \ S t ⊆ E
    · apply charge i₀ (Set.univ ×ˢ E) _ ((hcol t i₀ E).trans (herrY t))
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      by_cases hs : y ∈ S t
      · exact Or.inl (Or.inl (Or.inr ⟨Set.mem_univ x, hs⟩))
      · exact Or.inr ⟨Set.mem_univ x, hE ⟨hy, hs⟩⟩
    obtain ⟨x₀, hx₀, _⟩ := Set.not_subset.mp hD
    obtain ⟨y₀, hy₀, hyE⟩ := Set.not_subset.mp hE
    have rest (x : X) (hx : x ∈ A t \ R t) (y : Y) (hy : y ∈ B t \ S t) :
        ∃ i, (x, y) ∈ C t i :=
      ((hcover t x hx.1 y hy.1).resolve_left hx.2).resolve_left hy.2
    obtain ⟨i, hi⟩ := rest x₀ hx₀ y₀ hy₀
    -- The unambiguous column y₀ forces every remaining row into menu i.
    have rows (x : X) (hx : x ∈ A t \ R t) : x ∈ F t i := by
      obtain ⟨j, hj⟩ := rest x hx y₀ hy₀
      have he : j = i := by
        by_contra hn
        exact hyE ⟨hy₀, j, i, hn, (hbox t j hj).2, (hbox t i hi).2⟩
      subst j
      exact (hbox t i hj).1
    apply charge i (D ×ˢ Set.univ) _ ((hrow t i D).trans (herrX t))
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hr : x ∈ R t
    · exact Or.inl (Or.inl (Or.inl ⟨hr, Set.mem_univ y⟩))
    by_cases hs : y ∈ S t
    · exact Or.inl (Or.inl (Or.inr ⟨Set.mem_univ x, hs⟩))
    have hx' : x ∈ A t \ R t := ⟨hx, hr⟩
    obtain ⟨j, hj⟩ := rest x hx' y ⟨hy, hs⟩
    by_cases he : j = i
    · subst j
      exact Or.inl (Or.inr hj)
    · exact Or.inr ⟨⟨hx', j, i, he, (hbox t j hj).1, rows x hx'⟩, Set.mem_univ y⟩
  have sum_rule (s : Finset I) :
      Measurable (fun t => ∑ i ∈ s, σ t i (C t i)) ∧
      (∫⁻ t, ∑ i ∈ s, σ t i (C t i) ∂dh) = ∑ i ∈ s, ∫⁻ t, σ t i (C t i) ∂dh := by
    induction s using Finset.induction_on with
    | empty => simp [measurable_const]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine ⟨(hprice i).add ih.1, ?_⟩
      rw [lintegral_add_left (hprice i), ih.2]
  have hall := sum_rule (Finset.univ : Finset I)
  calc
    (∫⁻ t, w t ∂dh) ≤ ∫⁻ t, (dx (R t) + dy (S t) + (∑ i, σ t i (C t i))) +
        err t ∂dh := lintegral_mono slice
    _ = _ := by
      rw [lintegral_add_left (hrail.add hall.1), lintegral_add_left hrail, hall.2]
```
