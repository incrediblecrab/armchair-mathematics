```lean
namespace PlanarSquared

private theorem finite_window {X : Type*} [MetricSpace X] (A : Finset X)
    {C B : ℝ} (hC : 0 < C) (hB : 1 < B) :
    ∃ s : ℝ, 0 < s ∧ ∃ n : ℕ,
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → C*s < dist x y) ∧
      (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ C*(B^n*s)) := by
  classical
  have bounds (T : Finset (X × X)) : ∃ l : ℝ, 0 < l ∧ ∃ u : ℝ,
      ∀ z ∈ T, (z.1 ≠ z.2 → l ≤ dist z.1 z.2) ∧ dist z.1 z.2 ≤ u := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, 0, by simp⟩
    | insert z T hz ih =>
      obtain ⟨l, hl, u, H⟩ := ih
      let d := dist z.1 z.2
      let l' := if z.1 = z.2 then l else min l d
      have hl' : 0 < l' := by
        by_cases e : z.1 = z.2
        · simpa only [l', if_pos e] using hl
        · simpa only [l', if_neg e] using lt_min hl (dist_pos.mpr e)
      have small : l' ≤ l := by by_cases e : z.1 = z.2 <;> simp [l',e]
      refine ⟨l', hl', max d u, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with he | he
      · subst w
        refine ⟨fun h => ?_, le_max_left ..⟩
        simp [l',h,d]
      · exact ⟨fun h => small.trans ((H w he).1 h), (H w he).2.trans (le_max_right ..)⟩
  obtain ⟨l, hl, u, H⟩ := bounds (A.product A)
  let s := l/(2*C)
  have hs : 0 < s := by dsimp [s]; positivity
  have hCs : C*s = l/2 := by dsimp [s]; field_simp [hC.ne'] <;> ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (u/(C*s)) hB
  have upper := (div_lt_iff₀ (mul_pos hC hs)).mp hn
  refine ⟨s,hs,n,?_,?_⟩
  · intro x hx y hy hne
    have h : l ≤ dist x y := (H (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)).1 hne
    rw [hCs]
    linarith
  · intro x hx y hy
    calc
      dist x y ≤ u := (H (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)).2
      _ ≤ C*(B^n*s) := by linarith only [upper]

theorem scalar_compactness {X : Type*} [PseudoMetricSpace X] (U V : ℝ) (hV : 0 ≤ V)
    (localCharts : ∀ A : Finset X, ∃ g : X → ℝ, ∀ x ∈ A, ∀ y ∈ A,
      dist x y ≤ U*|g x-g y| ∧ |g x-g y| ≤ V*dist x y) :
    ∃ g : X → ℝ, ∀ x y, dist x y ≤ U*|g x-g y| ∧ |g x-g y| ≤ V*dist x y := by
  classical
  by_cases hn : Nonempty X
  case neg => exact ⟨fun _ => 0, fun x => (hn ⟨x⟩).elim⟩
  let o := Classical.choice hn
  let K (x : X) : Set ℝ := Set.Icc (-(V*dist x o)) (V*dist x o)
  letI (x : X) : CompactSpace ↥(K x) := by dsimp [K]; infer_instance
  let Z := (x : X) → ↥(K x)
  let val (f : Z) (x : X) : ℝ := (f x).val
  let good (z : X × X) : Set Z := {f |
    dist z.1 z.2 ≤ U*|val f z.1-val f z.2| ∧
      |val f z.1-val f z.2| ≤ V*dist z.1 z.2}
  have ev (x : X) : Continuous (fun f : Z => val f x) :=
    continuous_subtype_val.comp (continuous_apply x)
  have closed (z : X × X) : IsClosed (good z) := by
    have D := ((ev z.1).sub (ev z.2)).abs
    exact (isClosed_le continuous_const (continuous_const.mul D)).inter
      (isClosed_le D continuous_const)
  have simultaneous (T : Finset (X × X)) : ∃ f : Z, ∀ z ∈ T, f ∈ good z := by
    let A := insert o (T.image Prod.fst ∪ T.image Prod.snd)
    have ho : o ∈ A := Finset.mem_insert_self .. 
    obtain ⟨g,H⟩ := localCharts A
    let g' (x : X) := if x ∈ A then g x - g o else 0
    have bd (x : X) : g' x ∈ K x := by
      change -(V*dist x o) ≤ g' x ∧ g' x ≤ V*dist x o
      by_cases hx : x ∈ A
      · simpa only [g',if_pos hx] using abs_le.mp (H x hx o ho).2
      · have h := mul_nonneg hV (dist_nonneg : 0 ≤ dist x o)
        simp only [g',if_neg hx]
        exact ⟨neg_nonpos.mpr h,h⟩
    refine ⟨fun x => ⟨g' x,bd x⟩, ?_⟩
    intro z hz
    have hx : z.1 ∈ A := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hz))
    have hy : z.2 ∈ A := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hz))
    have diff : g' z.1 - g' z.2 = g z.1-g z.2 := by
      simp only [g',if_pos hx,if_pos hy] <;> ring
    change dist z.1 z.2 ≤ U*|g' z.1-g' z.2| ∧ |g' z.1-g' z.2| ≤ V*dist z.1 z.2
    rw [diff]
    exact H _ hx _ hy
  have common : ∃ f : Z, ∀ z, f ∈ good z := by
    by_contra he
    have cover : (Set.univ : Set Z) ⊆ ⋃ z, (good z)ᶜ := by
      intro f _
      by_contra h
      apply he
      refine ⟨f, fun z => ?_⟩
      by_contra hz
      exact h (Set.mem_iUnion.mpr ⟨z,hz⟩)
    obtain ⟨T,ht⟩ := isCompact_univ.elim_finite_subcover
      (fun z => (good z)ᶜ) (fun z => (closed z).isOpen_compl) cover
    obtain ⟨f,hf⟩ := simultaneous T
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ f))
    obtain ⟨hzT,hbad⟩ := Set.mem_iUnion.mp hz
    exact hbad (hf z hzT)
  obtain ⟨f,hf⟩ := common
  exact ⟨val f, fun x y => hf (x,y)⟩

theorem line_embedding_from_scales (S : Set RealL2) (C B : ℝ) (hC : 0 < C)
    (hB : 1 < B)
    (charts : ∀ (s : ℝ), 0 < s → ∀ (n : ℕ) (A : Finset S),
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → C*s < dist x y) →
      (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ C*(B^n*s)) →
      ∃ g : S → ℝ, (∀ x ∈ A, 0 ≤ g x ∧ g x ≤ B^n*s) ∧
        ∀ x ∈ A, ∀ y ∈ A,
          dist x y ≤ C*B*|g x-g y| ∧ |g x-g y| ≤ B*dist x y) :
    AdmitsBiLipschitzEmbedding S 1 := by
  have hB' : 0 < B := lt_trans zero_lt_one hB
  obtain ⟨g,hg⟩ := scalar_compactness (X := S) (C*B) B hB'.le (by
    intro A
    obtain ⟨s,hs,n,small,big⟩ := finite_window A hC hB
    obtain ⟨f,_,H⟩ := charts s hs n A small big
    exact ⟨f,H⟩)
  let U := C*B
  have hU : 0 < U := mul_pos hC hB'
  let f (x : S) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => g x)
  have he (x y : S) : dist (f x) (f y) = |g x-g y| := by
    simp [EuclideanSpace.dist_eq, f, Real.dist_eq, Real.sqrt_sq_eq_abs]
  refine ⟨f,U⁻¹,inv_pos.mpr hU,max 1 (B*U),le_max_left ..,?_⟩
  intro x y
  rw [he]
  constructor
  · calc
      U⁻¹ * dist x y ≤ U⁻¹ * (U*|g x-g y|) :=
        mul_le_mul_of_nonneg_left (hg x y).1 (inv_nonneg.mpr hU.le)
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hU.ne',one_mul]
  · calc
      |g x-g y| ≤ B*dist x y := (hg x y).2
      _ = (B*U)*U⁻¹*dist x y := by rw [mul_assoc B U, mul_inv_cancel₀ hU.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) (inv_nonneg.mpr hU.le)) dist_nonneg

end PlanarSquared
```
