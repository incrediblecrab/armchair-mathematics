```lean
open scoped ENNReal

/-- Fix the repair cylinders first. If their horizontal sections are rectangles
`Xᵢ(t) × Yᵢ(t)`, the cheapest completion by the two horizontal axes is attained,
and its exact price is an integral of finite minima. The same repair may serve
arbitrarily many heights; its base need not be split or charged per window. -/
theorem oppositeEdge_exact_rectangular_repair_completion
    {n : ℕ} (D E : Set (ℝ × ℝ)) (X Y : Fin n → Set (ℝ × ℝ))
    (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hX : ∀ i, MeasurableSet (X i)) (hY : ∀ i, MeasurableSet (Y i)) :
    let row := fun s : Finset (Fin n) =>
      {p : ℝ × ℝ | ∀ i, p ∈ X i ↔ i ∈ s}
    let left := fun k : Finset (Finset (Fin n)) => D \ (⋃ s ∈ k, row s)
    let right := fun k : Finset (Finset (Fin n)) =>
      E ∩ (⋃ s ∈ k, ⋂ i ∈ s, (Y i)ᶜ)
    let covers := fun A B : Set (ℝ × ℝ) =>
      ∀ t x y : ℝ, (t,x) ∈ D → (t,y) ∈ E →
        (t,x) ∈ A ∨ (t,y) ∈ B ∨ ∃ i, (t,x) ∈ X i ∧ (t,y) ∈ Y i
    IsLeast {q : ℝ≥0∞ | ∃ A B : Set (ℝ × ℝ),
      MeasurableSet A ∧ MeasurableSet B ∧ covers A B ∧
        q = (volume.prod volume) A + (volume.prod volume) B}
      (∫⁻ t : ℝ, ⨅ k : Finset (Finset (Fin n)),
        volume (Prod.mk t ⁻¹' left k) + volume (Prod.mk t ⁻¹' right k)) := by
  classical
  intro row left right covers
  let Menu := Finset (Finset (Fin n))
  let mask (p : ℝ × ℝ) := Finset.univ.filter (fun i : Fin n => p ∈ X i)
  have hmask (p : ℝ × ℝ) (i : Fin n) : i ∈ mask p ↔ p ∈ X i := by
    simp [mask]
  have hrow (p : ℝ × ℝ) (s : Finset (Fin n)) : p ∈ row s ↔ mask p = s := by
    change (∀ i, p ∈ X i ↔ i ∈ s) ↔ mask p = s
    constructor
    · intro h
      ext i
      exact (hmask p i).trans (h i)
    · intro h i
      rw [← h, hmask]
  have mrow (s : Finset (Fin n)) : MeasurableSet (row s) := by
    have heq : row s = ⋂ i : Fin n, if i ∈ s then X i else (X i)ᶜ := by
      ext p
      change (∀ i, p ∈ X i ↔ i ∈ s) ↔ _
      rw [Set.mem_iInter]
      apply forall_congr'
      intro i
      by_cases hi : i ∈ s <;> simp [hi]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    split_ifs
    · exact hX i
    · exact (hX i).compl
  have mL (k : Menu) : MeasurableSet (left k) :=
    hD.diff (MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => mrow s)
  have mR (k : Menu) : MeasurableSet (right k) :=
    hE.inter (MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hY i).compl)
  have memL (k : Menu) (p : ℝ × ℝ) :
      p ∈ left k ↔ p ∈ D ∧ mask p ∉ k := by
    have hh : p ∈ (⋃ s ∈ k, row s) ↔ mask p ∈ k := by
      simp only [Set.mem_iUnion, exists_prop, hrow]
      exact ⟨fun ⟨s, hs, e⟩ => e.symm ▸ hs, fun h => ⟨_, h, rfl⟩⟩
    change (p ∈ D ∧ p ∉ (⋃ s ∈ k, row s)) ↔ _
    rw [hh]
  have memR (k : Menu) (p : ℝ × ℝ) :
      p ∈ right k ↔ p ∈ E ∧ ∃ s ∈ k, ∀ i ∈ s, p ∉ Y i := by
    simp [right]

  -- At one height, keep precisely the row masks realized outside A.
  -- This shrinks both bases and reduces an arbitrary completion to a menu entry.
  have shrink (A B : Set (ℝ × ℝ)) (hc : covers A B) (t : ℝ) :
      ∃ k : Menu, (Prod.mk t ⁻¹' left k) ⊆ Prod.mk t ⁻¹' A ∧
        (Prod.mk t ⁻¹' right k) ⊆ Prod.mk t ⁻¹' B := by
    let k : Menu := Finset.univ.filter fun s =>
      ∃ x : ℝ, (t,x) ∈ D ∧ (t,x) ∉ A ∧ mask (t,x) = s
    refine ⟨k, ?_, ?_⟩
    · intro x hx
      obtain ⟨hd, hn⟩ := (memL k (t,x)).mp hx
      by_contra ha
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hd, ha, rfl⟩)
    · intro y hy
      obtain ⟨he, s, hs, hall⟩ := (memR k (t,y)).mp hy
      obtain ⟨x, hd, ha, heq⟩ := (Finset.mem_filter.mp hs).2
      rcases hc t x y hd he with hx | hb | ⟨i, hx, hy'⟩
      · exact (ha hx).elim
      · exact hb
      · have hi : i ∈ s := heq ▸ (hmask (t,x) i).2 hx
        exact (hall i hi hy').elim

  let price (t : ℝ) (k : Menu) :=
    volume (Prod.mk t ⁻¹' left k) + volume (Prod.mk t ⁻¹' right k)
  have mfiber {W : Set (ℝ × ℝ)} (hW : MeasurableSet W) :
      Measurable (fun t : ℝ => volume (Prod.mk t ⁻¹' W)) := by
    first | exact measurable_measure_prodMk_left hW | exact?
  have mprice (k : Menu) : Measurable (fun t => price t k) :=
    (mfiber (mL k)).add (mfiber (mR k))
  let opt (t : ℝ) := Finset.univ.filter (fun k : Menu => ∀ j, price t k ≤ price t j)
  have isopt (t : ℝ) (k : Menu) : k ∈ opt t ↔ ∀ j, price t k ≤ price t j := by
    simp [opt]
  have neopt (t : ℝ) : (opt t).Nonempty := by
    obtain ⟨k, _, hk⟩ :=
      Finset.exists_min_image (Finset.univ : Finset Menu) (price t) Finset.univ_nonempty
    exact ⟨k, (isopt t k).2 fun j => hk j (Finset.mem_univ _)⟩
  let idx (k : Menu) : ℕ := ((Fintype.equivFin Menu) k).val
  have inj : Function.Injective idx :=
    fun a b h => (Fintype.equivFin Menu).injective (Fin.ext h)
  have pick (t : ℝ) : ∃ k ∈ opt t, ∀ j ∈ opt t, idx k ≤ idx j :=
    Finset.exists_min_image _ idx (neopt t)
  choose g hg hidx using pick
  have mopt (k : Menu) : MeasurableSet {t : ℝ | k ∈ opt t} := by
    have heq : {t : ℝ | k ∈ opt t} = ⋂ j : Menu, {t | price t k ≤ price t j} := by
      ext t
      simpa only [Set.mem_setOf_eq, Set.mem_iInter] using isopt t k
    rw [heq]
    exact MeasurableSet.iInter fun j => measurableSet_le (mprice k) (mprice j)
  have mg (k : Menu) : MeasurableSet {t : ℝ | g t = k} := by
    have heq : {t : ℝ | g t = k} =
        {t | k ∈ opt t} \ (⋃ j : Menu, ⋃ (_ : idx j < idx k), {t | j ∈ opt t}) := by
      ext t
      change g t = k ↔ k ∈ opt t ∧ _
      constructor
      · rintro rfl
        refine ⟨hg t, ?_⟩
        intro hz
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
        obtain ⟨hl, hm⟩ := Set.mem_iUnion.mp hj
        exact (not_lt_of_ge (hidx t j hm)) hl
      · rintro ⟨hk, hn⟩
        apply inj
        apply le_antisymm (hidx t k hk)
        apply le_of_not_gt
        intro hl
        exact hn (Set.mem_iUnion.mpr ⟨g t, Set.mem_iUnion.mpr ⟨hl, hg t⟩⟩)
    rw [heq]
    exact (mopt k).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => mopt j)
  let glue (Z : Menu → Set (ℝ × ℝ)) :=
    ⋃ k : Menu, (Prod.fst ⁻¹' {t | g t = k}) ∩ Z k
  have mglue (Z : Menu → Set (ℝ × ℝ)) (hZ : ∀ k, MeasurableSet (Z k)) :
      MeasurableSet (glue Z) :=
    MeasurableSet.iUnion fun k => ((mg k).preimage measurable_fst).inter (hZ k)
  have memglue (Z : Menu → Set (ℝ × ℝ)) (p : ℝ × ℝ) :
      p ∈ glue Z ↔ p ∈ Z (g p.1) := by
    simp [glue]
  have sec (Z : Menu → Set (ℝ × ℝ)) (t : ℝ) :
      Prod.mk t ⁻¹' glue Z = Prod.mk t ⁻¹' Z (g t) := by
    ext x
    exact memglue Z (t,x)
  have hok : covers (glue left) (glue right) := by
    intro t x y hx hy
    by_cases hk : mask (t,x) ∈ g t
    · by_cases hi : ∃ i ∈ mask (t,x), (t,y) ∈ Y i
      · obtain ⟨i, hm, hy'⟩ := hi
        exact Or.inr (Or.inr ⟨i, (hmask (t,x) i).mp hm, hy'⟩)
      · apply Or.inr ∘ Or.inl
        apply (memglue right (t,y)).2
        exact (memR _ _).2 ⟨hy, _, hk, fun i hm hy' => hi ⟨i, hm, hy'⟩⟩
    · exact Or.inl ((memglue left (t,x)).2 ((memL _ _).2 ⟨hx, hk⟩))
  have areaeq {A B : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
      (volume.prod volume) A + (volume.prod volume) B =
        ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' A) + volume (Prod.mk t ⁻¹' B) := by
    rw [Measure.prod_apply hA, Measure.prod_apply hB, lintegral_add_left (mfiber hA)]
  constructor
  · refine ⟨glue left, glue right, mglue left mL, mglue right mR, hok, ?_⟩
    rw [areaeq (mglue left mL) (mglue right mR)]
    apply lintegral_congr
    intro t
    simp only [sec]
    change (⨅ k : Menu, price t k) = price t (g t)
    exact le_antisymm (iInf_le _ _) (le_iInf ((isopt t _).mp (hg t)))
  · rintro q ⟨A, B, hA, hB, hc, rfl⟩
    rw [areaeq hA hB]
    apply lintegral_mono
    intro t
    obtain ⟨k, hl, hr⟩ := shrink A B hc t
    exact (iInf_le (price t) k).trans (add_le_add (measure_mono hl) (measure_mono hr))
```
