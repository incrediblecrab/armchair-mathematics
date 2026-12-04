```lean
open scoped ENNReal Pointwise

theorem mesh_open_cover_cores {E ι : Type*} [MetricSpace E]
    {K : Set E} (hK : IsCompact K) (O : ι → Set E)
    (ho : ∀ i, IsOpen (O i)) (hcov : K ⊆ ⋃ i, O i) :
    ∃ A : ι → Set E, (∀ i, IsCompact (A i) ∧ A i ⊆ O i) ∧ K ⊆ ⋃ i, A i := by
  obtain ⟨r, hr, hball⟩ := lebesgue_number_lemma_of_metric hK ho hcov
  let A (i : ι) := K ∩ ⋂ y : ↥((O i)ᶜ), {x : E | r ≤ dist y.val x}
  have hm (i : ι) (x : E) : x ∈ A i ↔ x ∈ K ∧ ∀ y ∉ O i, r ≤ dist y x := by
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨hx,fun y hy => Set.mem_iInter.mp h ⟨y,hy⟩⟩
    · rintro ⟨hx,h⟩
      exact ⟨hx,Set.mem_iInter.mpr fun y => h y.val y.property⟩
  refine ⟨A, fun i => ⟨hK.inter_right (isClosed_iInter fun y =>
    isClosed_le continuous_const (continuous_const.dist continuous_id)), ?_⟩, ?_⟩
  · intro x hx
    by_contra hn
    have H := ((hm i x).mp hx).2 x hn
    simpa [not_le.mpr hr] using H
  · intro x hx
    obtain ⟨i,hi⟩ := hball x hx
    exact Set.mem_iUnion.mpr ⟨i,(hm i x).mpr ⟨hx,fun y hy =>
      le_of_not_gt fun h => hy (hi (Metric.mem_ball.mpr h))⟩⟩

theorem mesh_convex_outer
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {C : Set E} (hc : Convex ℝ C) (hb : Bornology.IsBounded C)
    {r : ℝ≥0∞} (hr : volume C < r) :
    ∃ W : Set E, C ⊆ W ∧ IsOpen W ∧ Convex ℝ W ∧ volume W < r := by
  classical
  have hnull : volume (frontier C) = 0 := by
    first | exact hc.addHaar_frontier volume | exact hc.addHaar_frontier | exact?
  have hsub : closure C ⊆ C ∪ frontier C := fun x hx => by
    by_cases h : x ∈ C
    · exact Or.inl h
    · exact Or.inr ⟨hx, fun hi => h (interior_subset hi)⟩
  have hlim : volume (closure C) < r := by
    have H := (measure_mono (μ := volume) hsub).trans (measure_union_le C (frontier C))
    rw [hnull, add_zero] at H
    exact H.trans_lt hr
  obtain ⟨O, hO, ho, hp⟩ := (closure C).exists_isOpen_lt_of_lt r hlim
  have hK : IsCompact (closure C) := by
    first | exact hb.isCompact_closure | exact isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hb.closure⟩
  have hcov : closure C ⊆ ⋃ _ : Unit, O := fun x hx => Set.mem_iUnion.mpr ⟨(),hO hx⟩
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric hK (fun _ : Unit => ho) hcov
  let W := closure C + Metric.ball (0 : E) ε
  have hW : W ⊆ O := by
    rintro z ⟨x,hx,y,hy,rfl⟩
    obtain ⟨i,hi⟩ := hball x hx
    apply hi
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  refine ⟨W, ?_, ?_, hc.closure.add (convex_ball _ _), (measure_mono hW).trans_lt hp⟩
  · intro x hx
    exact ⟨x, subset_closure hx, 0, Metric.mem_ball_self hε, add_zero x⟩
  · first | exact Metric.isOpen_ball.add_left | exact IsOpen.add_left Metric.isOpen_ball | exact?

theorem mesh_core_separators
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B U : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (ho : IsOpen U) (hAU : A ⊆ U) :
    ∃ s : Finset (E × ℝ), ∀ x ∈ A, ∀ y ∈ B, y ∉ U →
      ∃ q ∈ s, inner ℝ q.1 x < q.2 ∧ q.2 < inner ℝ q.1 y := by
  classical
  let W (q : E × ℝ) : Set (E × E) :=
    {x : E | inner ℝ q.1 x < q.2} ×ˢ {y : E | q.2 < inner ℝ q.1 y}
  have hw (q : E × ℝ) : IsOpen (W q) := by
    apply IsOpen.prod
    · apply isOpen_lt <;> fun_prop
    · apply isOpen_lt <;> fun_prop
  have cov : A ×ˢ (B \ U) ⊆ ⋃ q, W q := by
    rintro ⟨x,y⟩ ⟨hx,hy,hy'⟩
    change x ∈ A at hx
    change y ∉ U at hy'
    have hne : y - x ≠ 0 := sub_ne_zero.mpr (fun he => hy' (he.symm ▸ hAU hx))
    have hpos : 0 < inner ℝ (y-x) (y-x) := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [inner_sub_right] at hpos
    obtain ⟨t, ht, ht'⟩ := exists_between (sub_pos.mp hpos)
    exact Set.mem_iUnion.mpr ⟨(y-x,t), ht, ht'⟩
  obtain ⟨s,hs⟩ := (hA.prod (hB.inter_right ho.isClosed_compl)).elim_finite_subcover W hw cov
  refine ⟨s, ?_⟩
  intro x hx y hy hy'
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp (hs (show (x,y) ∈ A ×ˢ (B \ U) from ⟨hx,hy,hy'⟩))
  obtain ⟨hq',h⟩ := Set.mem_iUnion.mp hq
  exact ⟨q,hq',h⟩

theorem mesh_compact_core_partition
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {A B U : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (hcv : Convex ℝ B) (ho : IsOpen U) (hAB : A ⊆ B) (hAU : A ⊆ U)
    (μ : Measure E) :
    ∃ (n : ℕ) (C : Fin n → Set E),
      (∀ j, Convex ℝ (C j) ∧ MeasurableSet (C j) ∧ C j ⊆ B) ∧
      A ⊆ ⋃ j, C j ∧ (⋃ j, C j) ⊆ U ∧ (∑ j, μ (C j)) ≤ μ U := by
  classical
  obtain ⟨s,hs⟩ := mesh_core_separators hA hB ho hAU
  let σ (x : E) (i : ↥s) : Bool := decide (inner ℝ i.val.1 x < i.val.2)
  let T := {k : ↥s → Bool // ∃ x ∈ A, σ x = k}
  let e := (Fintype.equivFin T).symm
  let H (i : ↥s) (b : Bool) : Set E := {x | σ x i = b}
  have HH (i : ↥s) (b : Bool) : Convex ℝ (H i b) ∧ MeasurableSet (H i b) := by
    let f : E →ₗ[ℝ] ℝ := (innerSL ℝ i.val.1).toLinearMap
    cases b
    · have he : H i false = {x | i.val.2 ≤ f x} := by
        ext x
        simp [H,σ,f,not_lt]
      rw [he]
      refine ⟨?_, ?_⟩
      · intro x hx y hy a b ha hb hab
        change i.val.2 ≤ f (a • x + b • y)
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        calc
          _ = a*i.val.2 + b*i.val.2 := by rw [← add_mul, hab, one_mul]
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      · exact (isClosed_le continuous_const (innerSL ℝ i.val.1).continuous).measurableSet
    · have he : H i true = {x | f x < i.val.2} := by
        ext x
        simp [H,σ,f]
      rw [he]
      exact ⟨(convex_Iio i.val.2).linear_preimage f,
        (isOpen_lt (innerSL ℝ i.val.1).continuous continuous_const).measurableSet⟩
  let C (j : Fin (Fintype.card T)) := B ∩ ⋂ i, H i ((e j).val i)
  have hm (x : E) (j) : x ∈ C j ↔ x ∈ B ∧ σ x = (e j).val := by
    constructor
    · intro ⟨hx, h⟩
      exact ⟨hx, funext (Set.mem_iInter.mp h)⟩
    · rintro ⟨hx,h⟩
      exact ⟨hx, Set.mem_iInter.mpr fun i => congrFun h i⟩
  have hprop (j) : Convex ℝ (C j) ∧ MeasurableSet (C j) ∧ C j ⊆ B :=
    ⟨hcv.inter (convex_iInter fun i => (HH i _).1),
      hB.measurableSet.inter (MeasurableSet.iInter fun i => (HH i _).2),
      Set.inter_subset_left⟩
  have incl : (⋃ j, C j) ⊆ U := by
    intro y hy
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    obtain ⟨x,hx,hx'⟩ := (e j).property
    obtain ⟨hyB,hy'⟩ := (hm y j).mp hj
    by_contra hn
    obtain ⟨q,hq,h₁,h₂⟩ := hs x hx y hyB hn
    have H' := congrFun (hx'.trans hy'.symm) (⟨q,hq⟩ : ↥s)
    simp [σ,h₁,not_lt.mpr h₂.le] at H'
  have hd : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    exact hij (e.injective (Subtype.ext (((hm x i).mp h₁).2.symm.trans ((hm x j).mp h₂).2)))
  refine ⟨_, C, hprop, ?_, incl, ?_⟩
  · intro x hx
    let t : T := ⟨σ x,x,hx,rfl⟩
    refine Set.mem_iUnion.mpr ⟨e.symm t, (hm _ _).mpr ⟨hAB hx, ?_⟩⟩
    simp [t]
  · have H' := measure_mono (μ := μ) incl
    rwa [measure_iUnion hd (fun j => (hprop j).2.1), tsum_fintype] at H'

theorem mesh_core_convex_budget
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {A U : Set E}
    (hA : IsCompact A) (ho : IsOpen U) (hAU : A ⊆ U) (hf : volume U ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (W : Fin n → Set E), A ⊆ ⋃ j, W j ∧
      (∀ j, IsOpen (W j) ∧ Convex ℝ (W j) ∧ volume (W j) ≠ ⊤) ∧
      (∑ j, (volume (W j)).toReal) < (volume U).toReal + δ := by
  classical
  obtain ⟨R,hR⟩ := hA.isBounded.subset_closedBall (0 : E)
  obtain ⟨n,C,hC,hcov,_,hsum⟩ := mesh_compact_core_partition hA
    (isCompact_closedBall (0 : E) R) (convex_closedBall _ _) ho hR hAU volume
  let q := δ / ((n:ℝ)+1)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : (n:ℝ)*q < δ := by
    calc
      _ < ((n:ℝ)+1)*q := mul_lt_mul_of_pos_right (by linarith) hq
      _ = δ := by dsimp [q]; field_simp
  have hfc (j : Fin n) : volume (C j) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hf
    exact (Finset.single_le_sum (f := fun i => volume (C i))
      (fun i _ => zero_le _) (Finset.mem_univ j)).trans hsum
  have H (j : Fin n) : ∃ W : Set E, C j ⊆ W ∧ IsOpen W ∧ Convex ℝ W ∧
      volume W < ENNReal.ofReal ((volume (C j)).toReal + q) := by
    apply mesh_convex_outer (hC j).1 (Metric.isBounded_closedBall.subset (hC j).2.2)
    rw [← ENNReal.ofReal_toReal (hfc j)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  choose W hc hw hv hp using H
  have hfw (j) : volume (W j) ≠ ⊤ := ((hp j).trans_le le_top).ne
  refine ⟨n,W,hcov.trans (Set.iUnion_mono hc),fun j => ⟨hw j,hv j,hfw j⟩,?_⟩
  have hprice (j : Fin n) : (volume (W j)).toReal ≤ (volume (C j)).toReal + q := by
    have h := (ENNReal.toReal_lt_toReal (hfw j) ENNReal.ofReal_ne_top).mpr (hp j)
    simpa [ENNReal.toReal_ofReal (show 0 ≤ (volume (C j)).toReal + q by positivity)] using h.le
  have hmon := ENNReal.toReal_mono hf hsum
  rw [ENNReal.toReal_sum (fun j _ => hfc j)] at hmon
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hprice j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hh
  linarith
```
