```lean
namespace SparsePeel

def ScalarChart (X : Type*) [PseudoMetricSpace X] (m : ℕ) (C : ℝ) : Prop :=
  ∃ G : Fin m → X → ℝ,
    (∀ i x y, |G i x - G i y| ≤ dist x y) ∧
    ∀ x y, ∃ i, dist x y ≤ C * |G i x - G i y|

theorem chart_join {X : Type*} [PseudoMetricSpace X] {m n : ℕ} {C : ℝ}
    (A : Fin m → X → ℝ) (B : Fin n → X → ℝ)
    (hA : ∀ i x y, |A i x - A i y| ≤ dist x y)
    (hB : ∀ i x y, |B i x - B i y| ≤ dist x y)
    (detect : ∀ x y, (∃ i, dist x y ≤ C * |A i x - A i y|) ∨
      ∃ j, dist x y ≤ C * |B j x - B j y|) :
    ScalarChart X (m+n) C := by
  let G : Fin (m+n) → X → ℝ := Fin.addCases A B
  refine ⟨G, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa [G] using hA j
    · intro j
      simpa [G] using hB j
  · intro x y
    rcases detect x y with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨Fin.castAdd n i, by simpa [G] using hi⟩
    · exact ⟨Fin.natAdd m j, by simpa [G] using hj⟩

theorem chart_pullback {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {m : ℕ} {C : ℝ} (f : X → Y) (hf : ∀ x y, dist (f x) (f y) = dist x y)
    (H : ScalarChart Y m C) : ScalarChart X m C := by
  obtain ⟨G, hG, hlow⟩ := H
  refine ⟨fun i x => G i (f x), fun i x y => (hG i _ _).trans_eq (hf x y), ?_⟩
  intro x y
  simpa only [hf] using hlow (f x) (f y)

theorem chart_head_succ {H : Type*} [PseudoMetricSpace H] {a : ℕ} {C : ℝ}
    (hC : 1 ≤ C) (chart : ScalarChart H a C) :
    ScalarChart (H × ℝ) (a+1) C := by
  obtain ⟨G, hG, hlow⟩ := chart
  apply chart_join (fun i (x : H × ℝ) => G i x.1) (fun (_ : Fin 1) x => x.2)
  · intro i x y
    exact (hG i x.1 y.1).trans (le_max_left ..)
  · intro i x y
    rw [← Real.dist_eq]
    exact le_max_right ..
  · intro x y
    rcases le_total (dist x.2 y.2) (dist x.1 y.1) with H | H
    · left
      simpa only [Prod.dist_eq, max_eq_left H] using hlow x.1 y.1
    · right
      refine ⟨0, ?_⟩
      rw [Prod.dist_eq, max_eq_right H, Real.dist_eq]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (abs_nonneg (x.2-y.2))

theorem lift_chart {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {m n : ℕ} {C : ℝ} (hC : 1 ≤ C) (base : ScalarChart Y m C)
    (p : X → Y) (h : X → ℝ)
    (lip : ∀ x y, dist (p x) (p y) ≤ 2 * dist x y)
    (collapsed : ∀ x y, 8 * dist (p x) (p y) < dist x y →
      max (h x) (h y) ≤ dist x y ∧ dist x y < 4 * min (h x) (h y))
    (detectors : ∃ G : Fin n → X → ℝ, (∀ t x y, |G t x - G t y| ≤ dist x y) ∧
      ∀ x y, 0 < h x / 8 → h x / 8 ≤ h y / 8 →
        8 * (h x / 8) ≤ dist x y → dist x y ≤ 32 * (h x / 8) →
        ∃ t, 2 * (h x / 8) ≤ |G t x - G t y|) :
    ScalarChart X (m+n) (16*C) := by
  obtain ⟨A, hA, low⟩ := base
  obtain ⟨B, hB, det⟩ := detectors
  have half (t : Fin m) (x y : X) :
      |A t (p x)/2 - A t (p y)/2| = |A t (p x) - A t (p y)|/2 := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have bad (x y : X) (H : 8 * dist (p x) (p y) < dist x y) (leH : h x ≤ h y) :
      ∃ j, dist x y ≤ 16*C * |B j x - B j y| := by
    obtain ⟨L, U⟩ := collapsed x y H
    rw [max_eq_right leH] at L
    rw [min_eq_left leH] at U
    obtain ⟨i, hi⟩ := det x y (by linarith only [U, dist_nonneg (x := x) (y := y)])
      (by linarith only [leH]) (by linarith only [L, leH]) (by linarith only [U])
    have scale := mul_le_mul_of_nonneg_right hC (abs_nonneg (B i x - B i y))
    exact ⟨i, by linarith only [U, hi, scale]⟩
  refine chart_join (fun t x => A t (p x)/2) B ?_ hB ?_
  · intro t x y
    rw [half]
    linarith only [hA t (p x) (p y), lip x y]
  · intro x y
    by_cases H : dist x y ≤ 8 * dist (p x) (p y)
    · left
      obtain ⟨t, ht⟩ := low (p x) (p y)
      refine ⟨t, ?_⟩
      rw [half]
      linarith only [ht, H]
    · right
      rcases le_total (h x) (h y) with hxy | hyx
      · exact bad x y (lt_of_not_ge H) hxy
      · have rev : 8 * dist (p y) (p x) < dist y x := by
          rw [dist_comm (p y) (p x), dist_comm y x]
          exact lt_of_not_ge H
        obtain ⟨i, hi⟩ := bad y x rev hyx
        rw [dist_comm y x, abs_sub_comm (B i y) (B i x)] at hi
        exact ⟨i, hi⟩

theorem chart_head_fin (a : ℕ) : ScalarChart (Fin a → ℝ) (a+1) 1 := by
  classical
  refine chart_join (fun i (x : Fin a → ℝ) => x i) (fun (_ : Fin 1) _ => 0) ?_ ?_ ?_
  · intro i x y
    rw [← Real.dist_eq]
    exact (dist_pi_le_iff (dist_nonneg : 0 ≤ dist x y)).mp le_rfl i
  · intro _ x y
    simpa using (dist_nonneg : 0 ≤ dist x y)
  · intro x y
    by_cases H : (Finset.univ : Finset (Fin a)).Nonempty
    · left
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
        (fun j => dist (x j) (y j)) H
      refine ⟨i, ?_⟩
      rw [one_mul, ← Real.dist_eq]
      exact (dist_pi_le_iff dist_nonneg).mpr (fun j => hi j (Finset.mem_univ _))
    · right
      refine ⟨0, ?_⟩
      simp only [sub_self, abs_zero, one_mul]
      exact (dist_pi_le_iff le_rfl).mpr (fun j => (H ⟨j, Finset.mem_univ _⟩).elim)

theorem scalarChart_euclidean {X : Type*} [PseudoMetricSpace X] {m : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (chart : ScalarChart X m C) :
    ∃ F : X → EuclideanSpace ℝ (Fin m), ∀ x y,
      dist x y ≤ C * dist (F x) (F y) ∧
        dist (F x) (F y) ≤ Real.sqrt (m : ℝ) * dist x y := by
  obtain ⟨G, hG, hdet⟩ := chart
  let F (x : X) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i => G i x
  refine ⟨F, ?_⟩
  intro x y
  let d (i : Fin m) := |G i x - G i y|
  have form : dist (F x) (F y) = Real.sqrt (∑ i, d i ^ 2) := by
    rw [EuclideanSpace.dist_eq]
    rfl
  rw [form]
  constructor
  · obtain ⟨i, hi⟩ := hdet x y
    apply hi.trans (mul_le_mul_of_nonneg_left _ hC)
    change d i ≤ Real.sqrt (∑ j, d j ^ 2)
    have sub : d i ^ 2 ≤ ∑ j, d j ^ 2 :=
      Finset.single_le_sum (f := fun j => d j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [Real.sqrt_sq (show 0 ≤ d i from abs_nonneg _)] using Real.sqrt_le_sqrt sub
  · have sub : (∑ i, d i ^ 2) ≤ (m : ℝ) * (dist x y)^2 := calc
      _ ≤ ∑ _i : Fin m, (dist x y)^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (abs_nonneg _) (hG i x y) 2
      _ = _ := by simp
    simpa only [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq dist_nonneg] using
      Real.sqrt_le_sqrt sub

end SparsePeel
```
