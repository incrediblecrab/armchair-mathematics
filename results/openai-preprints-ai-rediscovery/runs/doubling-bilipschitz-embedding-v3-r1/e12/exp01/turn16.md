```lean
namespace SparsePeel

theorem compact_chart_of_finite_charts
    {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [ProperSpace E]
    (C U : ℝ) (hU : 0 ≤ U)
    (localCharts : ∀ T : Finset X, ∃ f : T → E, ∀ x y : T,
      dist x y ≤ C * dist (f x) (f y) ∧ dist (f x) (f y) ≤ U * dist x y) :
    ∃ f : X → E, ∀ x y : X,
      dist x y ≤ C * dist (f x) (f y) ∧ dist (f x) (f y) ≤ U * dist x y := by
  classical
  by_cases ne : Nonempty X
  swap
  · exact ⟨fun _ => 0, fun x => (ne ⟨x⟩).elim⟩
  let o : X := Classical.choice ne
  let K (x : X) := Metric.closedBall (0 : E) (U * dist x o)
  letI (x : X) : CompactSpace (K x) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) (U * dist x o))
  let Z := ∀ x : X, K x
  let good (z : X × X) : Set Z := {g |
    dist z.1 z.2 ≤ C * dist (g z.1 : E) (g z.2 : E) ∧
      dist (g z.1 : E) (g z.2 : E) ≤ U * dist z.1 z.2}
  have ev (x : X) : Continuous (fun g : Z => (g x : E)) :=
    continuous_subtype_val.comp (continuous_apply x)
  have closed (z : X × X) : IsClosed (good z) := by
    have d := (ev z.1).dist (ev z.2)
    exact (isClosed_le continuous_const (continuous_const.mul d)).inter
      (isClosed_le d continuous_const)
  have finiteHit (J : Finset (X × X)) : ∃ g : Z, ∀ z ∈ J, g ∈ good z := by
    let T := insert o (J.image Prod.fst ∪ J.image Prod.snd)
    let root : T := ⟨o, Finset.mem_insert_self ..⟩
    obtain ⟨f, hf⟩ := localCharts T
    let g (x : X) : K x := if hx : x ∈ T then
      ⟨f ⟨x,hx⟩ - f root, by
        change dist (f ⟨x,hx⟩ - f root) 0 ≤ U * dist x o
        rw [dist_zero_right, ← dist_eq_norm]
        exact (hf ⟨x,hx⟩ root).2⟩
      else ⟨0, by
        change dist (0 : E) 0 ≤ U * dist x o
        rw [dist_self]
        exact mul_nonneg hU dist_nonneg⟩
    have val (x : X) (hx : x ∈ T) : (g x : E) = f ⟨x,hx⟩ - f root := by
      simp only [g, dif_pos hx]
    refine ⟨g, ?_⟩
    intro z hz
    have hx : z.1 ∈ T := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hz))
    have hy : z.2 ∈ T := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hz))
    have eqd : dist (g z.1 : E) (g z.2 : E) = dist (f ⟨z.1,hx⟩) (f ⟨z.2,hy⟩) := by
      rw [val _ hx, val _ hy, dist_eq_norm, dist_eq_norm]
      congr 1 <;> abel
    change dist z.1 z.2 ≤ C * dist (g z.1 : E) (g z.2 : E) ∧
      dist (g z.1 : E) (g z.2 : E) ≤ U * dist z.1 z.2
    rw [eqd]
    exact hf ⟨_,hx⟩ ⟨_,hy⟩
  have hit : ∃ g : Z, ∀ z, g ∈ good z := by
    by_contra hn
    have sub : (Set.univ : Set Z) ⊆ ⋃ z, (good z)ᶜ := by
      intro g _
      apply Set.mem_iUnion.mpr
      by_contra! h
      apply hn
      refine ⟨g, fun z => ?_⟩
      by_contra hz
      exact h z hz
    obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover
      (fun z => (good z)ᶜ) (fun z => (closed z).isOpen_compl) sub
    obtain ⟨g, hg⟩ := finiteHit J
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hJ (Set.mem_univ g))
    obtain ⟨hzJ, hbad⟩ := Set.mem_iUnion.mp hz
    exact hbad (hg z hzJ)
  obtain ⟨g, hg⟩ := hit
  exact ⟨fun x => (g x : E), fun x y => hg (x,y)⟩

theorem sparse_subset_doubling {T S : Set RealL2} {b : ℕ}
    (sub : T ⊆ S) (hb : DoublingAtMost S b) : DoublingAtMost T (b^2) := by
  classical
  intro o r hr
  let inc (x : T) : S := ⟨x.val, sub x.property⟩
  obtain ⟨N, hN, cover⟩ := partition_doubling_cover S b hb (inc o) (r/4) (by positivity) 2
  have recenter (c : S) : ∃ z : T, ∀ y : T, dist (inc y) c < r/4 → dist y z < r/2 := by
    by_cases H : ∃ z : T, dist (inc z) c < r/4
    · obtain ⟨z, hz⟩ := H
      refine ⟨z, ?_⟩
      intro y hy
      change dist (inc y) (inc z) < r/2
      have tri := dist_triangle (inc y) c (inc z)
      rw [dist_comm c (inc z)] at tri
      linarith only [tri, hy, hz]
    · exact ⟨o, fun y hy => (H ⟨y,hy⟩).elim⟩
  choose z hz using recenter
  refine ⟨N.image z, Finset.card_image_le.trans hN, ?_⟩
  intro y hy
  have e : (2:ℝ)^2*(r/4) = r := by ring
  obtain ⟨c, hc, hyc⟩ := cover (inc y) (by rw [e]; exact hy)
  exact ⟨z c, Finset.mem_image_of_mem z hc, hz c y hyc⟩

theorem extend_uniform_sparse_charts (b s k : ℕ) (C U : ℝ) (hC : 0 < C) (hU : 0 ≤ U)
    (finiteCharts : ∀ (T : Set RealL2) [Fintype T], DoublingAtMost T (b^2) →
      (∀ x : T, ∃ A : Finset ℕ, A.card ≤ s ∧ ∀ i ∉ A, (x : RealL2) i = 0) →
      ∃ f : T → EuclideanSpace ℝ (Fin k), ∀ x y : T,
        dist x y ≤ C * dist (f x) (f y) ∧ dist (f x) (f y) ≤ U * dist x y)
    (S : Set RealL2) (hb : DoublingAtMost S b)
    (sparse : ∀ x : S, ∃ A : Finset ℕ, A.card ≤ s ∧ ∀ i ∉ A, (x : RealL2) i = 0) :
    AdmitsBiLipschitzEmbedding S k := by
  classical
  have loc (J : Finset S) : ∃ f : J → EuclideanSpace ℝ (Fin k), ∀ x y : J,
      dist x y ≤ C * dist (f x) (f y) ∧ dist (f x) (f y) ≤ U * dist x y := by
    let W := J.image (fun x : S => x.val)
    let T : Set RealL2 := W
    letI : Fintype T := W.finite_toSet.fintype
    have sub : T ⊆ S := by
      intro v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (show v ∈ W from hv)
      exact x.property
    obtain ⟨f, hf⟩ := finiteCharts T (sparse_subset_doubling sub hb)
      (fun x => sparse ⟨x.val, sub x.property⟩)
    let inc (x : J) : T := ⟨x.val.val, Finset.mem_image_of_mem _ x.property⟩
    exact ⟨fun x => f (inc x), fun x y => hf (inc x) (inc y)⟩
  obtain ⟨f, hf⟩ := compact_chart_of_finite_charts C U hU loc
  refine ⟨f, 1/C, by positivity, max 1 (U*C), le_max_left .., ?_⟩
  intro x y
  obtain ⟨lo, hi⟩ := hf x y
  constructor
  · calc
      (1/C) * dist x y = dist x y / C := by ring
      _ ≤ _ := (div_le_iff₀ hC).mpr (by simpa only [mul_comm C] using lo)
  · have hs : U ≤ max 1 (U*C) * (1/C) := by
      rw [← mul_div_assoc, mul_one]
      exact (le_div_iff₀ hC).mpr (le_max_right ..)
    exact hi.trans (mul_le_mul_of_nonneg_right hs dist_nonneg)

end SparsePeel
```
