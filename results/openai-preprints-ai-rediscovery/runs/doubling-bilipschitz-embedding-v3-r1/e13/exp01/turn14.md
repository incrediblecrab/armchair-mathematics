```lean
namespace BoxChartLimit

def Chart (X : Type*) [PseudoMetricSpace X] (k : ℕ) (K : ℝ) : Prop :=
  ∃ g : Fin k → X → ℝ, (∀ i x y, |g i x - g i y| ≤ dist x y) ∧
    ∀ x y, ∃ i, dist x y ≤ K * |g i x - g i y|

-- Pin every coordinate at a common origin before taking the product.
-- The finite-test hypothesis imposes no consistency between different tests.
theorem compact_scalar_charts {X : Type*} [PseudoMetricSpace X] {k : ℕ} {K : ℝ}
    (tests : ∀ A : Finset X, ∃ g : Fin k → X → ℝ,
      (∀ i, ∀ x ∈ A, ∀ y ∈ A, |g i x - g i y| ≤ dist x y) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∃ i, dist x y ≤ K * |g i x - g i y|) :
    Chart X k K := by
  classical
  by_cases hn : Nonempty X
  · obtain ⟨o⟩ := hn
    let B (x : X) := Set.Icc (-dist x o) (dist x o)
    let T := (x : X) → Fin k → ↥(B x)
    have ev (x : X) (i : Fin k) : Continuous (fun t : T => (t x i).val) :=
      continuous_subtype_val.comp ((continuous_apply i).comp (continuous_apply x))
    let diff (z : X × X) (i : Fin k) (t : T) := |(t z.1 i).val - (t z.2 i).val|
    have cont (z : X × X) (i : Fin k) : Continuous (diff z i) :=
      ((ev z.1 i).sub (ev z.2 i)).abs
    let good (z : X × X) : Set T :=
      (⋂ i : Fin k, {t | diff z i t ≤ dist z.1 z.2}) ∩
      (⋃ i : Fin k, {t | dist z.1 z.2 ≤ K * diff z i t})
    have closedG (z : X × X) : IsClosed (good z) := by
      apply IsClosed.inter
      · exact isClosed_iInter (fun i => isClosed_le (cont z i) continuous_const)
      · exact isClosed_iUnion_of_finite (fun i =>
          isClosed_le continuous_const (continuous_const.mul (cont z i)))
    have finiteGood (A : Finset (X × X)) : ∃ t : T, ∀ z ∈ A, t ∈ good z := by
      let S := insert o ((A.image Prod.fst) ∪ (A.image Prod.snd))
      have ho : o ∈ S := Finset.mem_insert_self ..
      obtain ⟨g,hl,hd⟩ := tests S
      let t (x : X) (i : Fin k) : ↥(B x) :=
        if hx : x ∈ S then ⟨g i x - g i o, abs_le.mp (hl i x hx o ho)⟩
        else ⟨0, neg_nonpos.mpr dist_nonneg, dist_nonneg⟩
      refine ⟨t, ?_⟩
      intro z hz
      have hx : z.1 ∈ S := Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
      have hy : z.2 ∈ S := Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
      have eqd (i : Fin k) : diff z i t = |g i z.1 - g i z.2| := by
        simp only [diff, t, dif_pos hx, dif_pos hy, sub_sub_sub_cancel_right]
      constructor
      · apply Set.mem_iInter.mpr
        intro i
        change diff z i t ≤ _
        rw [eqd]
        exact hl i _ hx _ hy
      · obtain ⟨i,hi⟩ := hd _ hx _ hy
        apply Set.mem_iUnion.mpr
        exact ⟨i, by change _ ≤ K * diff z i t; rwa [eqd]⟩
    have common : ∃ t : T, ∀ z, t ∈ good z := by
      by_contra! h
      let U (z : X × X) : Set T := (good z)ᶜ
      have cover : (Set.univ : Set T) ⊆ ⋃ z, U z := by
        intro t _
        obtain ⟨z,hz⟩ := h t
        exact Set.mem_iUnion.mpr ⟨z,hz⟩
      obtain ⟨A,hA⟩ := isCompact_univ.elim_finite_subcover U
        (fun z => (closedG z).isOpen_compl) cover
      obtain ⟨t,ht⟩ := finiteGood A
      obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hA (Set.mem_univ t))
      obtain ⟨ha,hbad⟩ := Set.mem_iUnion.mp hz
      exact hbad (ht z ha)
    obtain ⟨t,ht⟩ := common
    refine ⟨fun i x => (t x i).val, ?_, ?_⟩
    · intro i x y
      exact Set.mem_iInter.mp (ht (x,y)).1 i
    · intro x y
      exact Set.mem_iUnion.mp (ht (x,y)).2
  · exact ⟨fun _ _ => 0, fun _ x _ => (hn ⟨x⟩).elim, fun x _ => (hn ⟨x⟩).elim⟩

theorem scalar_to_chord {X : Type*} [PseudoMetricSpace X] {k : ℕ} {K : ℝ}
    (hK : 0 < K) (C : Chart X k K) :
    ∃ f : X → EuclideanSpace ℝ (Fin k), ∀ x y,
      dist x y / K ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ Real.sqrt (k : ℝ) * dist x y := by
  classical
  obtain ⟨g,hl,hd⟩ := C
  let f (x : X) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i => g i x)
  have he (x y : X) : dist (f x) (f y)^2 = ∑ i, (g i x-g i y)^2 := by
    rw [EuclideanSpace.dist_eq]
    simp only [f, WithLp.ofLp_toLp, Real.dist_eq, sq_abs]
    exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  refine ⟨f, fun x y => ⟨?_, ?_⟩⟩
  · obtain ⟨i,hi⟩ := hd x y
    have H : |g i x-g i y| ≤ dist (f x) (f y) := by
      apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
      rw [sq_abs, he]
      exact Finset.single_le_sum (f := fun t => (g t x-g t y)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    apply (div_le_iff₀ hK).mpr
    simpa only [mul_comm (dist (f x) (f y)) K] using
      hi.trans (mul_le_mul_of_nonneg_left H hK.le)
  · apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
    rw [he, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    calc
      _ ≤ ∑ _i : Fin k, dist x y^2 := Finset.sum_le_sum (fun i _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hl i x y) 2)
      _ = _ := by simp

end BoxChartLimit
```
