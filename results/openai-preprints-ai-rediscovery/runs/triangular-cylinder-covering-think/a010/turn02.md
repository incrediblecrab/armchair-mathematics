```lean
private theorem plankEvacuation_transfer
    {E α : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [Fintype α] (μ : Measure E)
    (hμ : ∀ d : E, MeasurePreserving (fun x : E => x - d) μ μ)
    (d : α → E) (C : α → Set E) (hC : ∀ i, IsClosed (C i))
    {S T : Set E} (hS : MeasurableSet S)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ C i)
    (hland : ∀ i, ∀ x ∈ S, x ∈ C i → x + d i ∈ T)
    (hsep : ∀ i j, ∀ x ∈ C i, ∀ y ∈ C j, x + d i = y + d j → d i = d j) :
    μ S ≤ μ T := by
  classical
  letI : Fintype (Set.range d) := (Set.finite_range d).fintype
  let A (v : Set.range d) :=
    S ∩ ⋃ i : {i : α // d i = v.val}, C i.val
  let B (v : Set.range d) := (fun x : E => x - v.val) ⁻¹' A v
  have hA (v : Set.range d) : MeasurableSet (A v) :=
    hS.inter (MeasurableSet.iUnion fun i => (hC i.val).measurableSet)
  have hB (v : Set.range d) : MeasurableSet (B v) :=
    (hA v).preimage (hμ v.val).measurable
  have hmass (v : Set.range d) : μ (B v) = μ (A v) := by
    first
    | exact (hμ v.val).measure_preimage (hA v).nullMeasurableSet
    | exact (hμ v.val).measure_preimage (hA v)
  have hAB : Pairwise (fun v w => Disjoint (B v) (B w)) := by
    intro v w hvw
    apply Set.disjoint_left.mpr
    intro x hx hy
    change x - v.val ∈ A v at hx
    change x - w.val ∈ A w at hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx.2
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy.2
    have he := hsep i.val j.val _ hi _ hj (by
      simp only [i.property, j.property, sub_add_cancel])
    apply hvw
    apply Subtype.ext
    simpa only [i.property, j.property] using he
  have hsrc : S ⊆ ⋃ v, A v := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    refine Set.mem_iUnion.mpr ⟨⟨d i, i, rfl⟩, hx, ?_⟩
    exact Set.mem_iUnion.mpr ⟨⟨i, rfl⟩, hi⟩
  have hdst : (⋃ v, B v) ⊆ T := by
    intro x hx
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
    change x - v.val ∈ A v at hv
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv.2
    simpa only [i.property, sub_add_cancel] using hland i.val _ hv.1 hi
  calc
    μ S ≤ μ (⋃ v, A v) := measure_mono hsrc
    _ ≤ ∑' v, μ (A v) := measure_iUnion_le _
    _ = ∑' v, μ (B v) := tsum_congr fun v => (hmass v).symm
    _ = μ (⋃ v, B v) := (measure_iUnion hAB hB).symm
    _ ≤ μ T := measure_mono hdst

theorem plankEvacuation_convex_slice_reserve
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (μ : Measure E)
    (hμ : ∀ d : E, MeasurePreserving (fun x : E => x - d) μ μ)
    {K : Set E} (hc : IsCompact K) (hK : Convex ℝ K)
    (u p : ι → E) (l w a : ι → ℝ)
    (hu : ∀ i, ‖u i‖ = 1) (hl : ∀ i, 0 ≤ l i) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i ≤ 1) (hp : ∀ i, p i ∈ K)
    (hq : ∀ i, p i + l i • u i ∈ K) :
    μ ((fun x : E => (1 - ∑ i, w i) • x) '' K) ≤
      μ {x ∈ K | ∀ i, w i * l i / 2 ≤ |inner ℝ (u i) x - a i|} := by
  classical
  let δ := 1 - ∑ i, w i
  let r := fun i => w i * l i
  let v := fun i => r i • u i
  let z := fun s : Finset ι => ∑ i ∈ s, v i
  let b := ∑ i, w i • p i
  let q := fun i => p i + l i • u i
  have hδ : 0 ≤ δ := sub_nonneg.mpr hs
  have hsum (s : Finset ι) :
      b + z s = ∑ i, w i • (if i ∈ s then q i else p i) := by
    have hf : Finset.univ.filter (fun i : ι => i ∈ s) = s := by ext; simp
    have he : (∑ i, if i ∈ s then v i else 0) = z s := by
      calc
        _ = ∑ i ∈ Finset.univ.filter (fun i : ι => i ∈ s), v i := by
          rw [Finset.sum_filter]
        _ = z s := by rw [hf]
    dsimp only [b]
    rw [← he, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s <;> simp [hi, q, v, r, smul_add, smul_smul]
  have hstay (s : Finset ι) (x : E) (hx : x ∈ K) : δ • x + (b + z s) ∈ K := by
    let W : Option ι → ℝ
      | none => δ
      | some i => w i
    let Q : Option ι → E
      | none => x
      | some i => if i ∈ s then q i else p i
    have hW : ∑ j, W j = 1 := by
      rw [Fintype.sum_option]
      dsimp [W, δ]
      ring
    have hW₀ (j : Option ι) : 0 ≤ W j := by
      cases j with
      | none => exact hδ
      | some i => exact hw i
    have hQ (j : Option ι) : Q j ∈ K := by
      cases j with
      | none => exact hx
      | some i =>
        by_cases hi : i ∈ s
        · simpa only [Q, if_pos hi, q] using hq i
        · simpa only [Q, if_neg hi] using hp i
    have H : (∑ j, W j • Q j) ∈ K :=
      hK.sum_mem (fun j _ => hW₀ j) hW (fun j _ => hQ j)
    rw [hsum]
    simpa only [Fintype.sum_option, W, Q, add_comm] using H
  obtain ⟨C, hcl, hcov, hout, hsep⟩ :=
    plankEvacuation_expansive_cells v (fun i => r i * a i)
  change μ ((fun x : E => δ • x) '' K) ≤ _
  apply plankEvacuation_transfer μ hμ (fun s => b + z s)
    (fun s => (fun x : E => x + b) ⁻¹' C s)
  · exact fun s => (hcl s).preimage (continuous_id.add continuous_const)
  · exact (hc.image (continuous_const.smul continuous_id)).measurableSet
  · exact fun x _ => hcov (x + b)
  · intro s x hx hcell
    obtain ⟨k, hk, rfl⟩ := hx
    refine ⟨hstay s k hk, ?_⟩
    intro i
    have H : ‖v i‖^2 / 2 ≤
        |inner ℝ (v i) ((δ • k + b) + z s) - r i * a i| :=
      hout s _ hcell i
    have hr : 0 ≤ r i := mul_nonneg (hw i) (hl i)
    change r i / 2 ≤ |inner ℝ (u i) (δ • k + (b + z s)) - a i|
    rcases eq_or_lt_of_le hr with he | hpos
    · rw [← he, zero_div]
      exact abs_nonneg _
    · simp only [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hu i, mul_one,
        real_inner_smul_left, ← mul_sub, abs_mul, add_assoc] at H
      by_contra! hbad
      have Hbad := mul_lt_mul_of_pos_left hbad hpos
      nlinarith only [H, Hbad]
  · intro s t x hx y hy he
    have H := hsep s t (x + b) hx (y + b) hy
    change ‖(x + b) - (y + b)‖^2 + ‖z s - z t‖^2 ≤
      ‖((x + b) + z s) - ((y + b) + z t)‖^2 at H
    have he' : (x + b) + z s = (y + b) + z t := by
      simpa only [add_assoc] using he
    rw [he', sub_self, norm_zero] at H
    have hd : z s = z t := by
      by_contra hn
      have hpos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
      linarith only [H, hpos, sq_nonneg ‖(x + b) - (y + b)‖]
    change b + z s = b + z t
    rw [hd]
```
