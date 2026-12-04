```lean
namespace DemandCuts

theorem scalar_detectors_of_chart
    {X : Type*} [PseudoMetricSpace X] {J : ℕ} (hJ : 0 < J)
    (f : X → EuclideanSpace ℝ (Fin J)) (a : ℝ) (ha : 0 < a)
    (hf : ∀ x y, a * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ (J : ℝ) * a * dist x y) :
    ∃ G : Fin J → X → ℝ,
      (∀ t x y, dist (G t x) (G t y) ≤ dist x y) ∧
      ∀ x y, ∃ t, dist x y / (J : ℝ)^2 ≤ dist (G t x) (G t y) := by
  classical
  have hR : 0 < (J : ℝ) := by exact_mod_cast hJ
  have h1 : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  let L : ℝ := (J : ℝ) * a
  have hL : 0 < L := mul_pos hR ha
  let G (t : Fin J) (x : X) : ℝ := (f x).ofLp t / L
  have hd (t : Fin J) (x y : X) :
      dist (G t x) (G t y) = dist ((f x).ofLp t) ((f y).ofLp t) / L := by
    simp only [G, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hL]
  refine ⟨G, ?_, ?_⟩
  · intro t x y
    rw [hd, div_le_iff₀ hL]
    calc
      _ ≤ dist (f x) (f y) := PiLp.dist_apply_le (f x) (f y) t
      _ ≤ _ := by simpa [L, mul_comm, mul_left_comm, mul_assoc] using (hf x y).2
  · intro x y
    let v (s : Fin J) : ℝ := dist ((f x).ofLp s) ((f y).ofLp s)
    have hne : (Finset.univ : Finset (Fin J)).Nonempty :=
      ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
    obtain ⟨t, _, hm⟩ := Finset.exists_max_image Finset.univ v hne
    have hv : 0 ≤ v t := dist_nonneg
    have hs : dist (f x) (f y)^2 ≤ (J : ℝ) * (v t)^2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
      calc
        _ ≤ ∑ _s : Fin J, (v t)^2 :=
          Finset.sum_le_sum fun s h =>
            pow_le_pow_left₀ (show 0 ≤ v s from dist_nonneg) (hm s h) 2
        _ = _ := by simp [nsmul_eq_mul]
    have hc : (J : ℝ) * (v t)^2 ≤ ((J : ℝ) * v t)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr h1)]) (sq_nonneg _)
    have hb : dist (f x) (f y) ≤ (J : ℝ) * v t := by
      simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (mul_nonneg hR.le hv)]
        using Real.sqrt_le_sqrt (hs.trans hc)
    refine ⟨t, ?_⟩
    rw [hd, div_le_div_iff₀ (by positivity) hL]
    change dist x y * ((J : ℝ) * a) ≤ v t * (J : ℝ)^2
    calc
      _ = (J : ℝ) * (a * dist x y) := by ring
      _ ≤ (J : ℝ) * ((J : ℝ) * v t) :=
        mul_le_mul_of_nonneg_left ((hf x y).1.trans hb) hR.le
      _ = _ := by ring

end DemandCuts
```
