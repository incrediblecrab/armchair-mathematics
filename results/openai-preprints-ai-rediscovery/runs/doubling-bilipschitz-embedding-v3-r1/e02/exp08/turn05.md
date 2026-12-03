```lean
open MeasureTheory
open scoped ENNReal

theorem parallelDisk_fiber_volume {X V : Type*} [Fintype X]
    [PseudoMetricSpace V] [MeasurableSpace V] (μ : Measure V) (q : ℕ)
    (hvol : ∀ (w : V) (s : ℝ), 0 ≤ s →
      μ (Metric.closedBall w s) = ENNReal.ofReal (s ^ q))
    (o v : V) (R : X → ℝ) (hR : ∀ x, 0 ≤ R x) (r U : ℝ) (hr : 0 ≤ r)
    (F : X → Set V) (A : Finset X)
    (hown : ∀ x, F x ⊆ Metric.closedBall o (R x))
    (hvert : ∀ x, F x ⊆ Metric.closedBall v r)
    (hout : ∀ x, x ∉ A → F x = ∅)
    (hcap : (∑ x ∈ A, (min r (R x)) ^ q) ≤ U)
    (hinside : ∃ (y : X) (w : V), Metric.closedBall w (r / 8) ⊆ F y) :
    ENNReal.ofReal ((r / 8) ^ q) ≤ (∑ x : X, μ (F x)) ∧
      (∑ x : X, μ (F x)) ≤ ENNReal.ofReal U := by
  classical
  have hb (x : X) : μ (F x) ≤ ENNReal.ofReal ((min r (R x)) ^ q) := by
    rcases le_total r (R x) with h | h
    · rw [min_eq_left h, ← hvol v r hr]
      exact measure_mono (hvert x)
    · rw [min_eq_right h, ← hvol o (R x) (hR x)]
      exact measure_mono (hown x)
  have hsum (C : Finset X) :
      (∑ x ∈ C, ENNReal.ofReal ((min r (R x)) ^ q)) =
        ENNReal.ofReal (∑ x ∈ C, (min r (R x)) ^ q) := by
    induction C using Finset.induction_on with
    | empty => simp
    | insert x C hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, ih,
        ENNReal.ofReal_add (pow_nonneg (le_min hr (hR x)) q)
          (Finset.sum_nonneg fun y _ => pow_nonneg (le_min hr (hR y)) q)]
  constructor
  · obtain ⟨y, w, hy⟩ := hinside
    rw [← hvol w (r / 8) (by linarith)]
    exact (measure_mono hy).trans (Finset.single_le_sum
      (f := fun z => μ (F z)) (fun _ _ => bot_le) (Finset.mem_univ y))
  · calc
      (∑ x : X, μ (F x)) = ∑ x ∈ A, μ (F x) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ A)
        intro x _ hx
        simp [hout x hx]
      _ ≤ ∑ x ∈ A, ENNReal.ofReal ((min r (R x)) ^ q) :=
        Finset.sum_le_sum fun x _ => hb x
      _ = _ := hsum A
      _ ≤ _ := ENNReal.ofReal_le_ofReal hcap

theorem parallelDisk_common_slice {X V Y : Type*} [Fintype X]
    [PseudoMetricSpace V] [MeasurableSpace V]
    (μ : Measure V) (o : V) (t : ℝ) (R : X → ℝ) (hR : ∀ x, t ≤ R x)
    (put : X → V → Y) (G : Set Y)
    (hloss : (∑ x : X, μ {v : V | dist v o ≤ R x ∧ put x v ∉ G}) <
      μ (Metric.ball o t)) :
    ∃ v ∈ Metric.ball o t, ∀ x, put x v ∈ G := by
  classical
  let bad (x : X) : Set V := {v | dist v o ≤ R x ∧ put x v ∉ G}
  let B (A : Finset X) : Set V := {v | ∃ x ∈ A, v ∈ bad x}
  have hub (A : Finset X) : μ (B A) ≤ ∑ x ∈ A, μ (bad x) := by
    induction A using Finset.induction_on with
    | empty => simp [B]
    | insert x A hx ih =>
      have hsub : B (insert x A) ⊆ bad x ∪ B A := by
        intro v hv
        obtain ⟨y, hy, hvy⟩ := hv
        rcases Finset.mem_insert.mp hy with he | hy'
        · exact Or.inl (by simpa only [he] using hvy)
        · exact Or.inr ⟨y, hy', hvy⟩
      calc
        μ (B (insert x A)) ≤ μ (bad x ∪ B A) := measure_mono hsub
        _ ≤ μ (bad x) + μ (B A) := measure_union_le _ _
        _ ≤ _ := by
          rw [Finset.sum_insert hx]
          exact add_le_add le_rfl ih
  by_contra hno
  have hsub : Metric.ball o t ⊆ B Finset.univ := by
    intro v hv
    by_contra hn
    apply hno
    refine ⟨v, hv, fun x => ?_⟩
    by_contra hx
    exact hn ⟨x, Finset.mem_univ x, (Metric.mem_ball.mp hv).le.trans (hR x), hx⟩
  exact (not_le_of_gt hloss) ((measure_mono hsub).trans (hub Finset.univ))

theorem parallelDisk_conull_restrict {S : Set RealL2} [Fintype S] {V Y : Type*}
    [PseudoMetricSpace V] [MeasurableSpace V] [PseudoMetricSpace Y]
    (μ : Measure V) (o : V) (hpos : ∀ t : ℝ, 0 < t → 0 < μ (Metric.ball o t))
    (R : S → ℝ) (hR : ∀ x, 0 < R x)
    (put : S → V → Y) (hslice : ∀ v x y, dist (put x v) (put y v) = dist x y)
    (G : Set Y)
    (hnull : (∑ x : S, μ {v : V | dist v o ≤ R x ∧ put x v ∉ G}) = 0)
    (k : ℕ) (f : G → EuclideanSpace ℝ (Fin k))
    (a D : ℝ) (ha : 0 < a) (hD : 1 ≤ D)
    (hf : ∀ x y : G, a * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ D * a * dist x y) :
    AdmitsBiLipschitzEmbedding S k := by
  classical
  have hmin (A : Finset S) : ∃ t : ℝ, 0 < t ∧ ∀ x ∈ A, t ≤ R x := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | insert x A hx ih =>
      obtain ⟨t, ht, h⟩ := ih
      refine ⟨min t (R x), lt_min ht (hR x), ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with he | hy'
      · rw [he]
        exact min_le_right .. 
      · exact (min_le_left ..).trans (h y hy')
  obtain ⟨t, ht, h⟩ := hmin Finset.univ
  obtain ⟨v, _, hv⟩ := parallelDisk_common_slice μ o t R
    (fun x => h x (Finset.mem_univ x)) put G (by rw [hnull]; exact hpos t ht)
  let g (x : S) : G := ⟨put x v, hv x⟩
  refine ⟨fun x => f (g x), a, ha, D, hD, ?_⟩
  intro x y
  have he : dist (g x) (g y) = dist x y := hslice v x y
  simpa only [he] using hf (g x) (g y)
```
