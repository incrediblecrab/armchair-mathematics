```lean
namespace SparsePeel

theorem sparse_euclidean_compare {I : Type*} [Fintype I] (v w : I → ℝ)
    (A B : Finset I) (s : ℕ) (hA : A.card ≤ s) (hB : B.card ≤ s)
    (hv : ∀ i ∉ A, v i = 0) (hw : ∀ i ∉ B, w i = 0) :
    let V : EuclideanSpace ℝ I := WithLp.toLp 2 v
    let W : EuclideanSpace ℝ I := WithLp.toLp 2 w
    dist v w ≤ dist V W ∧ dist V W ≤ Real.sqrt (2*(s : ℝ)) * dist v w := by
  classical
  let d (i : I) := |v i - w i|
  let U := A ∪ B
  have hc : U.card ≤ 2*s :=
    (Finset.card_union_le A B).trans (by omega)
  have bound (i : I) : d i ≤ dist v w :=
    (dist_pi_le_iff (dist_nonneg : 0 ≤ dist v w)).mp le_rfl i
  have form : dist (WithLp.toLp 2 v : EuclideanSpace ℝ I) (WithLp.toLp 2 w) =
      Real.sqrt (∑ i, d i^2) := by
    rw [EuclideanSpace.dist_eq]
    rfl
  change dist v w ≤ _ ∧ _ ≤ Real.sqrt (2*(s : ℝ)) * dist v w
  rw [form]
  constructor
  · apply (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr
    intro i
    change d i ≤ _
    have h := Finset.single_le_sum (f := fun j => d j ^ 2)
      (fun j (_ : j ∈ (Finset.univ : Finset I)) => sq_nonneg (d j)) (Finset.mem_univ i)
    simpa only [Real.sqrt_sq (show 0 ≤ d i from abs_nonneg _)] using Real.sqrt_le_sqrt h
  · have restrict : ∑ i, d i ^ 2 = ∑ i ∈ U, d i ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ U)
      intro i _ hi
      have ha : i ∉ A := fun h => hi (Finset.mem_union.mpr (Or.inl h))
      have hb : i ∉ B := fun h => hi (Finset.mem_union.mpr (Or.inr h))
      simp [d, hv i ha, hw i hb]
    have total : (∑ i, d i^2) ≤ (2*(s : ℝ))*(dist v w)^2 := calc
      _ = ∑ i ∈ U, d i^2 := restrict
      _ ≤ ∑ _i ∈ U, (dist v w)^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (abs_nonneg _) (bound i) 2
      _ = (U.card : ℝ)*(dist v w)^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
    simpa only [Real.sqrt_mul (show 0 ≤ 2*(s : ℝ) by positivity),
      Real.sqrt_sq dist_nonneg] using Real.sqrt_le_sqrt total

theorem sparse_transport_cover {Y : Type*} [PseudoMetricSpace Y]
    {S : Set RealL2} {b n : ℕ} (hb : DoublingAtMost S b)
    (q : S → Y) (onto : Function.Surjective q) (A : ℝ) (hA : 0 < A)
    (scale : 2*A ≤ (2:ℝ)^n)
    (upper : ∀ x y, dist (q x) (q y) ≤ dist x y)
    (lower : ∀ x y, dist x y ≤ A * dist (q x) (q y)) :
    ∀ o : Y, ∀ r : ℝ, 0 < r → ∃ C : Finset Y, C.card ≤ b^n ∧
      ∀ y : Y, dist y o < r → ∃ c ∈ C, dist y c < r/2 := by
  classical
  intro o r hr
  obtain ⟨x, rfl⟩ := onto o
  obtain ⟨C, hC, cover⟩ := partition_doubling_cover S b hb x (r/2) (by positivity) n
  refine ⟨C.image q, Finset.card_image_le.trans hC, ?_⟩
  intro w hw
  obtain ⟨y, rfl⟩ := onto w
  have hy : dist y x < (2:ℝ)^n*(r/2) := calc
    _ ≤ A*dist (q y) (q x) := lower y x
    _ < A*r := mul_lt_mul_of_pos_left hw hA
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right scale hr.le]
  obtain ⟨c, hc, hyc⟩ := cover y hy
  exact ⟨q c, Finset.mem_image_of_mem q hc, (upper y c).trans_lt hyc⟩

theorem sparse_transport_chart {Y : Type*} [PseudoMetricSpace Y]
    {S : Set RealL2} {k : ℕ} (q : S → Y) (A : ℝ) (hA : 0 < A)
    (upper : ∀ x y, dist (q x) (q y) ≤ dist x y)
    (lower : ∀ x y, dist x y ≤ A * dist (q x) (q y))
    (F : Y → EuclideanSpace ℝ (Fin k)) (C U : ℝ) (hC : 0 < C) (hU : 0 ≤ U)
    (chart : ∀ x y, dist x y ≤ C * dist (F x) (F y) ∧
      dist (F x) (F y) ≤ U * dist x y) :
    AdmitsBiLipschitzEmbedding S k := by
  let L := A*C
  have hL : 0 < L := mul_pos hA hC
  refine ⟨fun x => F (q x), 1/L, by positivity, max 1 (U*L), le_max_left .., ?_⟩
  intro x y
  obtain ⟨lo, hi⟩ := chart (q x) (q y)
  constructor
  · have h := (lower x y).trans (mul_le_mul_of_nonneg_left lo hA.le)
    rw [← mul_assoc] at h
    calc
      (1/L) * dist x y = dist x y / L := by ring
      _ ≤ _ := (div_le_iff₀ hL).mpr (by simpa only [L, mul_comm (dist _ _) _] using h)
  · have hscale : U ≤ max 1 (U*L) * (1/L) := by
      rw [← mul_div_assoc, mul_one]
      exact (le_div_iff₀ hL).mpr (le_max_right ..)
    exact hi.trans ((mul_le_mul_of_nonneg_left (upper x y) hU).trans
      (mul_le_mul_of_nonneg_right hscale dist_nonneg))

end SparsePeel

#check @lp.single
#check @lp.single_apply
#check @lp.norm_single
#check @lp.norm_apply_le_norm
```
