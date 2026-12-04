```lean
theorem plankEvacuation_expansive_cells
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (v : ι → E) (a : ι → ℝ) :
    let z := fun s : Finset ι => ∑ i ∈ s, v i
    ∃ C : Finset ι → Set E,
      (∀ s, IsClosed (C s)) ∧
      (∀ x : E, ∃ s, x ∈ C s) ∧
      (∀ s, ∀ x ∈ C s, ∀ i,
        ‖v i‖^2 / 2 ≤ |inner ℝ (v i) (x + z s) - a i|) ∧
      ∀ s t, ∀ x ∈ C s, ∀ y ∈ C t,
        ‖x - y‖^2 + ‖z s - z t‖^2 ≤ ‖(x + z s) - (y + z t)‖^2 := by
  classical
  intro z
  let F (s : Finset ι) (x : E) := ‖x + z s‖^2 - 2 * ∑ j ∈ s, a j
  let C (s : Finset ι) := {x : E | ∀ t : Finset ι, F t x ≤ F s x}
  have hc (s : Finset ι) : Continuous (F s) := by
    dsimp only [F]
    fun_prop
  have hz {s : Finset ι} {i : ι} (hi : i ∉ s) :
      z (insert i s) = z s + v i := by
    change (∑ j ∈ insert i s, v j) = (∑ j ∈ s, v j) + v i
    rw [Finset.sum_insert hi, add_comm]
  have increment {s : Finset ι} {i : ι} (hi : i ∉ s) (x : E) :
      F (insert i s) x = F s x +
        2 * (inner ℝ (v i) (x + z s) - a i) + ‖v i‖^2 := by
    unfold F
    rw [hz hi, ← add_assoc x (z s) (v i), norm_add_sq_real (x + z s) (v i),
      Finset.sum_insert hi, real_inner_comm (v i) (x + z s)]
    ring
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro s
    have he : C s = ⋂ t : Finset ι, {x : E | F t x ≤ F s x} := by
      ext x
      simp [C]
    rw [he]
    exact isClosed_iInter fun t => isClosed_le (hc t) (hc s)
  · intro x
    obtain ⟨s, _, hs⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Finset ι)) (fun t => F t x) Finset.univ_nonempty
    exact ⟨s, fun t => hs t (Finset.mem_univ _)⟩
  · intro s x hx i
    by_cases hi : i ∈ s
    · let t := s.erase i
      have ht : i ∉ t := by simp [t]
      have he : insert i t = s := Finset.insert_erase hi
      have hF := increment ht x
      rw [he] at hF
      have hmax : F t x ≤ F s x := hx t
      have hzt : z s = z t + v i := by simpa only [he] using hz ht
      refine le_trans ?_ (le_abs_self _)
      rw [hzt, ← add_assoc x (z t) (v i), inner_add_right, real_inner_self_eq_norm_sq]
      linarith only [hF, hmax]
    · have hmax : F (insert i s) x ≤ F s x := hx _
      rw [increment hi x] at hmax
      refine le_trans ?_ (neg_le_abs _)
      linarith only [hmax]
  · intro s t x hx y hy
    have h₁ : F t x ≤ F s x := hx t
    have h₂ : F s y ≤ F t y := hy s
    simp only [F, norm_add_sq_real] at h₁ h₂
    have h : 0 ≤ inner ℝ (x - y) (z s - z t) := by
      simp only [inner_sub_left, inner_sub_right]
      linarith only [h₁, h₂]
    rw [show (x + z s) - (y + z t) = (x - y) + (z s - z t) by abel,
      norm_add_sq_real]
    linarith only [h]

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
  have hmass (v : Set.range d) : μ (B v) = μ (A v) :=
    (hμ v.val).measure_preimage (hA v).nullMeasurableSet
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

private theorem plankEvacuation_dilation_mono
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (hμ : ∀ d : E, MeasurePreserving (fun x : E => x - d) μ μ)
    {K : Set E} (hc : IsCompact K) (hK : Convex ℝ K)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    μ ((fun x : E => a • x) '' K) ≤ μ ((fun x : E => b • x) '' K) := by
  rcases K.eq_empty_or_nonempty with he | ⟨p, hp⟩
  · simp [he]
  by_cases hb : b = 0
  · have he : a = b := le_antisymm hab (by simpa only [hb] using ha)
    rw [he]
  have hb' : 0 < b := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb)
  let d := (b-a) • p
  let T := (fun x : E => b • x) '' K
  have hm : MeasurableSet T := (hc.image (continuous_const.smul continuous_id)).measurableSet
  calc
    _ ≤ μ ((fun x : E => x - (-d)) ⁻¹' T) := by
      apply measure_mono
      rintro _ ⟨x, hx, rfl⟩
      change a • x - -d ∈ T
      rw [sub_neg_eq_add]
      have ht : 0 ≤ a/b := div_nonneg ha hb'.le
      have ht' : a/b ≤ 1 := (div_le_one hb').mpr hab
      refine ⟨(a/b) • x + (1-a/b) • p,
        hK hx hp ht (sub_nonneg.mpr ht') (by ring), ?_⟩
      have he : b*(a/b) = a := by field_simp
      have he' : b*(1-a/b) = b-a := by rw [mul_sub, mul_one, he]
      change b • ((a/b) • x + (1-a/b) • p) = a • x + (b-a) • p
      rw [smul_add, smul_smul, smul_smul, he, he']
    _ = _ := (hμ (-d)).measure_preimage hm.nullMeasurableSet

theorem plankEvacuation_localized_open_reserve
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (hμ : ∀ d : E, MeasurePreserving (fun x : E => x - d) μ μ)
    {K U : Set E} (hc : IsCompact K) (hK : Convex ℝ K) (hU : IsOpen U)
    (u p : ι → E) (l w a : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ i, ‖u i‖ = 1) (hl : ∀ i, 0 ≤ l i) (hw : ∀ i, 0 ≤ w i)
    (hbudget : ∀ s : Finset ι, δ + ∑ i ∈ s, w i ≤ 1)
    (hp : ∀ i, p i ∈ K) (hq : ∀ i, p i + l i • u i ∈ K)
    (hcover : ∀ x ∈ K, x ∈ U ∨ ∃ i, |inner ℝ (u i) x - a i| < w i * l i / 2) :
    μ ((fun x : E => δ • x) '' K) ≤ μ (K ∩ U) := by
  classical
  let D (i : ι) := {x : E | |inner ℝ (u i) x - a i| < w i * l i / 2}
  have hD (i : ι) : IsOpen (D i) := by
    apply isOpen_lt <;> fun_prop
  have hcov : K \ U ⊆ ⋃ i, D i := fun x hx =>
    Set.mem_iUnion.mpr ((hcover x hx.1).resolve_left hx.2)
  have hcompact : IsCompact (K \ U) := hc.inter_right hU.isClosed_compl
  obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover D hD hcov
  let W := ∑ i : ↥s, w i.val
  have hW : W = ∑ i ∈ s, w i := Finset.sum_coe_sort s w
  have hd : δ ≤ 1-W := by linarith only [hW, hbudget s]
  have hsW : W ≤ 1 := by linarith
  have H := plankEvacuation_convex_slice_reserve μ hμ hc hK
    (fun i : ↥s => u i.val) (fun i : ↥s => p i.val)
    (fun i : ↥s => l i.val) (fun i : ↥s => w i.val) (fun i : ↥s => a i.val)
    (fun i => hu _) (fun i => hl _) (fun i => hw _) hsW (fun i => hp _) (fun i => hq _)
  apply (plankEvacuation_dilation_mono μ hμ hc hK hδ hd).trans
  apply H.trans
  apply measure_mono
  intro x hx
  refine ⟨hx.1, ?_⟩
  by_contra hn
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs ⟨hx.1, hn⟩)
  obtain ⟨his, hxi⟩ := Set.mem_iUnion.mp hi
  exact (not_lt_of_ge (hx.2 ⟨i, his⟩)) hxi

theorem plankEvacuation_stack_intercept_budget
    {E J ι ρ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype J] [Fintype ρ]
    (μ : Measure E) (hμ : ∀ d : E, MeasurePreserving (fun x : E => x - d) μ μ)
    (K : J → Set E) (t δ : J → ℝ) (v : ρ → E) (B : ρ → Set E)
    (u p : J → ι → E) (l w a : J → ι → ℝ)
    (hc : ∀ j, IsCompact (K j)) (hK : ∀ j, Convex ℝ (K j))
    (hB : ∀ i, IsOpen (B i)) (hδ : ∀ j, 0 ≤ δ j)
    (hu : ∀ j i, ‖u j i‖ = 1) (hl : ∀ j i, 0 ≤ l j i) (hw : ∀ j i, 0 ≤ w j i)
    (hbudget : ∀ j (s : Finset ι), δ j + ∑ i ∈ s, w j i ≤ 1)
    (hp : ∀ j i, p j i ∈ K j) (hq : ∀ j i, p j i + l j i • u j i ∈ K j)
    (hcover : ∀ j, ∀ x ∈ K j,
      (∃ i, x - t j • v i ∈ B i) ∨
      ∃ k, |inner ℝ (u j k) x - a j k| < w j k * l j k / 2) :
    ∑ j, μ ((fun x : E => δ j • x) '' K j) ≤
      ∑ i, ∑ j, μ (B i ∩ {y : E | y + t j • v i ∈ K j}) := by
  classical
  let U (j : J) := ⋃ i, (fun x : E => x - t j • v i) ⁻¹' B i
  let F (i : ρ) (j : J) := B i ∩ {y : E | y + t j • v i ∈ K j}
  have hU (j : J) : IsOpen (U j) :=
    isOpen_iUnion fun i => (hB i).preimage (continuous_id.sub continuous_const)
  have hF (i : ρ) (j : J) : MeasurableSet (F i j) :=
    (hB i).measurableSet.inter ((hc j).measurableSet.preimage
      (continuous_id.add (continuous_const (y := t j • v i))).measurable)
  have hres (j : J) : μ ((fun x : E => δ j • x) '' K j) ≤ μ (K j ∩ U j) := by
    apply plankEvacuation_localized_open_reserve μ hμ (hc j) (hK j) (hU j)
      (u j) (p j) (l j) (w j) (a j) (hδ j) (hu j) (hl j) (hw j) (hbudget j)
      (hp j) (hq j)
    intro x hx
    rcases hcover j x hx with H | H
    · exact Or.inl (Set.mem_iUnion.mpr H)
    · exact Or.inr H
  have hcut (j : J) :
      K j ∩ U j ⊆ ⋃ i, (fun x : E => x - t j • v i) ⁻¹' F i j := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx.2
    refine Set.mem_iUnion.mpr ⟨i, hi, ?_⟩
    change x - t j • v i + t j • v i ∈ K j
    simpa only [sub_add_cancel] using hx.1
  calc
    _ ≤ ∑ j, ∑ i, μ (F i j) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ μ (K j ∩ U j) := hres j
        _ ≤ μ (⋃ i, (fun x : E => x - t j • v i) ⁻¹' F i j) := measure_mono (hcut j)
        _ ≤ ∑ i, μ ((fun x : E => x - t j • v i) ⁻¹' F i j) := by
          simpa only [tsum_fintype] using
            (measure_iUnion_le (μ := μ) (fun i => (fun x : E => x - t j • v i) ⁻¹' F i j))
        _ = _ := Finset.sum_congr rfl fun i _ =>
          (hμ _).measure_preimage (hF i j).nullMeasurableSet
    _ = _ := Finset.sum_comm

theorem plankEvacuation_eroded_reserve
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (μ : Measure E) (hμ : ∀ d : E, MeasurePreserving (fun x : E => x - d) μ μ)
    {K S : Set E} (hS : MeasurableSet S) (v : ι → E) (a : ι → ℝ)
    (hstay : ∀ x ∈ S, ∀ s : Finset ι, x + (∑ i ∈ s, v i) ∈ K) :
    μ S ≤ μ {x ∈ K | ∀ i, ‖v i‖^2 / 2 ≤ |inner ℝ (v i) x - a i|} := by
  classical
  let z (s : Finset ι) := ∑ i ∈ s, v i
  obtain ⟨C, hcl, hcov, hout, hsep⟩ := plankEvacuation_expansive_cells v a
  apply plankEvacuation_transfer μ hμ z C hcl hS
  · exact fun x _ => hcov x
  · exact fun s x hx hcell => ⟨hstay x hx s, hout s x hcell⟩
  · intro s t x hx y hy he
    have H := hsep s t x hx y hy
    change ‖x - y‖^2 + ‖z s - z t‖^2 ≤ ‖(x + z s) - (y + z t)‖^2 at H
    rw [he, sub_self, norm_zero] at H
    by_contra hn
    have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    linarith only [H, hp, sq_nonneg ‖x - y‖]

open scoped ENNReal

theorem plankEvacuation_residual_stack_price
    {E J ι ρ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype J] [Fintype ι] [Fintype ρ]
    (μ : Measure E) (hμ : ∀ d : E, MeasurePreserving (fun x : E => x - d) μ μ)
    (K S : J → Set E) (v : J → ι → E) (a : J → ι → ℝ)
    (d : J → ρ → E) (B : ρ → Set E) (w : J → ℝ≥0∞) (q : ρ → ℝ≥0∞)
    (hK : ∀ j, MeasurableSet (K j)) (hS : ∀ j, MeasurableSet (S j))
    (hB : ∀ i, MeasurableSet (B i))
    (hstay : ∀ j, ∀ x ∈ S j, ∀ s : Finset ι, x + (∑ k ∈ s, v j k) ∈ K j) :
    let R (j : J) := {x ∈ K j | ∀ k, ‖v j k‖^2 / 2 ≤ |inner ℝ (v j k) x - a j k|}
    (∀ j, ∀ x ∈ R j, ∃ i, x - d j i ∈ B i) →
    (∀ i, ∀ y ∈ B i,
      (∑ j, (R j).indicator (fun _ => w j) (y + d j i)) ≤ q i) →
    ∑ j, w j * μ (S j) ≤ ∑ i, q i * μ (B i) := by
  classical
  intro R hcover hcap
  have hmR (j : J) : MeasurableSet (R j) := by
    have he : R j = K j ∩ ⋂ k : ι,
        {x : E | ‖v j k‖^2 / 2 ≤ |inner ℝ (v j k) x - a j k|} := by
      ext x
      simp only [R, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [he]
    apply (hK j).inter
    apply MeasurableSet.iInter
    intro k
    have hc : IsClosed {x : E | ‖v j k‖^2 / 2 ≤ |inner ℝ (v j k) x - a j k|} :=
      isClosed_le continuous_const (by fun_prop)
    exact hc.measurableSet
  let D (i : ρ) (j : J) := B i ∩ (fun y : E => y + d j i) ⁻¹' R j
  have hmD (i : ρ) (j : J) : MeasurableSet (D i j) :=
    (hB i).inter ((hmR j).preimage
      (continuous_id.add (continuous_const (y := d j i))).measurable)
  have hrow (j : J) : μ (S j) ≤ ∑ i, μ (D i j) := by
    calc
      _ ≤ μ (R j) :=
        plankEvacuation_eroded_reserve μ hμ (hS j) (v j) (a j) (hstay j)
      _ ≤ μ (⋃ i, (fun x : E => x - d j i) ⁻¹' D i j) := by
        apply measure_mono
        intro x hx
        obtain ⟨i, hi⟩ := hcover j x hx
        refine Set.mem_iUnion.mpr ⟨i, hi, ?_⟩
        change x - d j i + d j i ∈ R j
        simpa only [sub_add_cancel] using hx
      _ ≤ ∑ i, μ ((fun x : E => x - d j i) ⁻¹' D i j) := by
        simpa only [tsum_fintype] using
          (measure_iUnion_le (μ := μ) (fun i => (fun x : E => x - d j i) ⁻¹' D i j))
      _ = _ := Finset.sum_congr rfl fun i _ =>
        (hμ _).measure_preimage (hmD i j).nullMeasurableSet
  have hcol (i : ρ) : (∑ j, w j * μ (D i j)) ≤ q i * μ (B i) := by
    let f (j : J) := (D i j).indicator (fun _ => w j)
    have hf (j : J) : Measurable (f j) := measurable_const.indicator (hmD i j)
    have hsum (s : Finset J) :
        (∫⁻ y, ∑ j ∈ s, f j y ∂μ) = ∑ j ∈ s, ∫⁻ y, f j y ∂μ := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj, lintegral_add_left (hf j), ih]
    have hfi (j : J) : (∫⁻ y, f j y ∂μ) = w j * μ (D i j) := by
      simp [f, lintegral_indicator (hmD i j), hmD i j]
    have hpoint (y : E) : (∑ j, f j y) ≤ (B i).indicator (fun _ => q i) y := by
      by_cases hy : y ∈ B i
      · rw [Set.indicator_of_mem hy]
        apply le_trans ?_ (hcap i y hy)
        apply Finset.sum_le_sum
        intro j _
        by_cases hr : y + d j i ∈ R j <;> simp [f, D, Set.indicator, hy, hr]
      · simp [f, D, Set.indicator, hy]
    calc
      _ = ∑ j, ∫⁻ y, f j y ∂μ := Finset.sum_congr rfl fun j _ => (hfi j).symm
      _ = (∫⁻ y, ∑ j, f j y ∂μ) := (hsum Finset.univ).symm
      _ ≤ ∫⁻ y, (B i).indicator (fun _ => q i) y ∂μ := lintegral_mono hpoint
      _ = _ := by simp [lintegral_indicator (hB i), hB i]
  calc
    _ ≤ ∑ j, w j * (∑ i, μ (D i j)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_left' (hrow j) _
    _ = ∑ i, ∑ j, w j * μ (D i j) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => hcol i
```
