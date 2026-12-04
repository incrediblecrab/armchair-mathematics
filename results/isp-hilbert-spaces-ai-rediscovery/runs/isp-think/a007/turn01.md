```lean
/-- A finite decoder test: the targets may vary within a compact set of cyclic
vectors, and the error directions need only satisfy a weighted Bessel bound.
The packets need not be compatible as the requested weight increases. -/
theorem notP_of_finite_decoder_packets
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hdim : ¬ FiniteDimensional ℂ H)
    (T : H →L[ℂ] H)
    (hpack : ∀ x : H, x ≠ 0 →
      ∃ K : Set H, IsCompact K ∧ (∀ e ∈ K, orbitClosure T e = ⊤) ∧
        ∀ ε : ℝ, 0 < ε → ∀ B : ℝ,
          ∃ (m : ℕ) (w : Fin m → ℝ) (e r v : Fin m → H),
            (∀ i, 0 ≤ w i) ∧ B < ∑ i, w i ∧
            (∀ z : H, ∑ i, w i * ‖inner ℂ z (r i)‖ ^ 2 ≤ ‖z‖ ^ 2) ∧
            (∀ i, e i ∈ K) ∧ (∀ i, v i ∈ orbitSpan T x) ∧
            ∀ i, ‖e i + r i - v i‖ ≤ ε) :
    ¬ P := by
  classical
  intro hP
  obtain ⟨M, hc, hbot, htop, hi⟩ := hP H hdim T
  obtain ⟨x, hxM, hx⟩ : ∃ x ∈ M, x ≠ (0 : H) := by
    by_contra! hz
    apply hbot
    refine le_antisymm ?_ bot_le
    intro y hy
    simpa using hz y hy
  obtain ⟨K, hK, hcyc, pack⟩ := hpack x hx
  have hsep (p : K) : ∃ f : H →L[ℂ] ℂ,
      f (p : H) = 1 ∧ M ≤ LinearMap.ker f.toLinearMap := by
    apply normalized_annihilator_of_notMem M hc
    intro hp
    have hle := orbitClosure_le_of_invariant T (p : H) M hc hi hp
    rw [hcyc p p.property] at hle
    exact htop (le_antisymm le_top hle)
  choose f hfp hfM using hsep
  let U (p : K) : Set H := {z | (1 / 2 : ℝ) < ‖f p z‖}
  have hopen (p : K) : IsOpen (U p) :=
    isOpen_lt continuous_const (f p).continuous.norm
  have hcover : K ⊆ ⋃ p : K, U p := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    change (1 / 2 : ℝ) < ‖f ⟨z, hz⟩ z‖
    norm_num [show f ⟨z, hz⟩ z = 1 from hfp ⟨z, hz⟩]
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hopen hcover
  let C : ℝ := 1 + ∑ p ∈ s, ‖f p‖
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  have hfC (p : K) (hp : p ∈ s) : ‖f p‖ ≤ C := by
    have h : ‖f p‖ ≤ ∑ q ∈ s, ‖f q‖ :=
      Finset.single_le_sum (fun q _ => norm_nonneg (f q)) hp
    dsimp only [C]
    linarith
  let ε : ℝ := 1 / (4 * C)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hCε : C * ε = 1 / 4 := by
    dsimp only [ε]
    field_simp [hC.ne'] <;> ring
  let k (p : K) : H := (InnerProductSpace.toDual ℂ H).symm (f p)
  have hrepr (p : K) (z : H) : inner ℂ (k p) z = f p z := by
    change ((InnerProductSpace.toDual ℂ H) (k p)) z = f p z
    rw [show (InnerProductSpace.toDual ℂ H) (k p) = f p from
      (InnerProductSpace.toDual ℂ H).apply_symm_apply (f p)]
  obtain ⟨m, w, e, r, v, hw, hmass, hframe, he, hv, herr⟩ :=
    pack ε hε (∑ p ∈ s, 16 * ‖k p‖ ^ 2)
  have hle := orbitClosure_le_of_invariant T x M hc hi hxM
  have hfv (p : K) (i : Fin m) : f p (v i) = 0 :=
    hfM p (hle (show v i ∈ closure (orbitSpan T x : Set H) from
      subset_closure (hv i)))
  have hpoint (i : Fin m) :
      w i ≤ ∑ p ∈ s, 16 * (w i * ‖inner ℂ (k p) (r i)‖ ^ 2) := by
    obtain ⟨p, hpU⟩ := Set.mem_iUnion.mp (hs (he i))
    obtain ⟨hp, hlarge⟩ := Set.mem_iUnion.mp hpU
    change (1 / 2 : ℝ) < ‖f p (e i)‖ at hlarge
    have hsmall : ‖f p (e i) + f p (r i)‖ ≤ 1 / 4 := calc
      _ = ‖f p (e i + r i - v i)‖ := by
        simp only [map_sub, map_add, hfv, sub_zero]
      _ ≤ ‖f p‖ * ‖e i + r i - v i‖ := (f p).le_opNorm _
      _ ≤ C * ε := mul_le_mul (hfC p hp) (herr i) (norm_nonneg _) hC.le
      _ = _ := hCε
    have htri : ‖f p (e i)‖ ≤ ‖f p (e i) + f p (r i)‖ + ‖f p (r i)‖ := by
      simpa using norm_sub_le (f p (e i) + f p (r i)) (f p (r i))
    have hlow : (1 / 4 : ℝ) ≤ ‖f p (r i)‖ := by
      linarith only [hlarge, hsmall, htri]
    have hsq : 1 ≤ 16 * ‖f p (r i)‖ ^ 2 := by
      nlinarith only [hlow, sq_nonneg (‖f p (r i)‖ - 1 / 4)]
    calc
      w i = w i * 1 := (mul_one _).symm
      _ ≤ w i * (16 * ‖f p (r i)‖ ^ 2) := mul_le_mul_of_nonneg_left hsq (hw i)
      _ = 16 * (w i * ‖inner ℂ (k p) (r i)‖ ^ 2) := by rw [hrepr]; ring
      _ ≤ _ := Finset.single_le_sum
        (fun q _ => mul_nonneg (by norm_num : (0 : ℝ) ≤ 16)
          (mul_nonneg (hw i) (sq_nonneg ‖inner ℂ (k q) (r i)‖))) hp
  apply hmass.not_ge
  calc
    ∑ i, w i ≤ ∑ i, ∑ p ∈ s, 16 * (w i * ‖inner ℂ (k p) (r i)‖ ^ 2) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = ∑ p ∈ s, ∑ i, 16 * (w i * ‖inner ℂ (k p) (r i)‖ ^ 2) := Finset.sum_comm
    _ = ∑ p ∈ s, 16 * ∑ i, w i * ‖inner ℂ (k p) (r i)‖ ^ 2 := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ p ∈ s, 16 * ‖k p‖ ^ 2 := Finset.sum_le_sum (fun p _ =>
      mul_le_mul_of_nonneg_left (hframe (k p)) (by norm_num))
```
