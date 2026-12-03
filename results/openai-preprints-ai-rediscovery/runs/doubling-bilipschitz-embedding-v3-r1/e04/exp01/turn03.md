```lean
noncomputable def netGraphPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u v n : E) (t : ℝ) : E :=
  u + t • (v - u) + ((dist v u / 2) * min t (1 - t)) • n

theorem netGraph_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v n : E) (t s : ℝ) :
    netGraphPoint u v n t - netGraphPoint u v n s =
      (t-s) • (v-u) + ((dist v u / 2) * (min t (1-t) - min s (1-s))) • n := by
  simp only [netGraphPoint, mul_sub, sub_smul]
  abel

theorem netGraph_chord_upper {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u v n : E) (hn : ‖n‖ = 1) (t s : ℝ) :
    dist (netGraphPoint u v n t) (netGraphPoint u v n s) ≤
      (3 / 2 : ℝ) * |t - s| * dist v u := by
  have hm : |min t (1-t) - min s (1-s)| ≤ |t-s| := by
    apply abs_le.mpr
    simp only [min_def]
    split_ifs <;> constructor <;> linarith [le_abs_self (t-s), neg_le_abs (t-s)]
  have hd : 0 ≤ dist v u / 2 := by positivity
  calc
    _ = ‖(t-s) • (v-u) + ((dist v u / 2) * (min t (1-t) - min s (1-s))) • n‖ := by
      rw [dist_eq_norm, netGraph_diff]
    _ ≤ _ := norm_add_le _ _
    _ = |t-s| * dist v u + (dist v u / 2) * |min t (1-t) - min s (1-s)| := by
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, hn, mul_one, abs_of_nonneg hd,
        ← dist_eq_norm v u]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hm hd]

theorem netGraph_chord_lower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v n : E)
    (hu : inner ℝ u n = 0) (hv : inner ℝ v n = 0) (t s : ℝ) :
    |t-s| * dist v u ≤ dist (netGraphPoint u v n t) (netGraphPoint u v n s) := by
  let A := (t-s) • (v-u)
  let B := ((dist v u / 2) * (min t (1-t) - min s (1-s))) • n
  have hort : inner ℝ A B = 0 := by
    simp [A, B, real_inner_smul_left, real_inner_smul_right, inner_sub_left, hu, hv]
  have hsq : ‖A‖^2 ≤ ‖A+B‖^2 := by
    rw [norm_add_sq_real, hort]
    linarith [sq_nonneg ‖B‖]
  calc
    _ = ‖A‖ := by simp only [A, norm_smul, Real.norm_eq_abs, dist_eq_norm]
    _ ≤ ‖A+B‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    _ = _ := by
      rw [dist_eq_norm (netGraphPoint u v n t) (netGraphPoint u v n s), netGraph_diff]

theorem netGraph_private_height {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v n x : E) (hn : ‖n‖ = 1)
    (hu : inner ℝ u n = 0) (hv : inner ℝ v n = 0) (hx : inner ℝ x n = 0)
    (t : ℝ) :
    dist v u / 2 * min t (1-t) ≤ dist (netGraphPoint u v n t) x := by
  have he : inner ℝ (netGraphPoint u v n t - x) n = dist v u / 2 * min t (1-t) := by
    simp [netGraphPoint, inner_add_left, inner_sub_left, real_inner_smul_left,
      hu, hv, hx, hn]
  calc
    _ = inner ℝ (netGraphPoint u v n t - x) n := he.symm
    _ ≤ |inner ℝ (netGraphPoint u v n t - x) n| := le_abs_self _
    _ ≤ ‖netGraphPoint u v n t - x‖ * ‖n‖ := abs_real_inner_le_norm _ _
    _ = _ := by rw [hn, mul_one, dist_eq_norm]

theorem netGraph_escape {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v n x : E) (hn : ‖n‖ = 1)
    (hu : inner ℝ u n = 0) (hv : inner ℝ v n = 0) (hx : inner ℝ x n = 0)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ e : ℝ, (e = 0 ∨ e = 1) ∧
      (3/2 : ℝ) * |t-e| * dist v u ≤ 3 * dist (netGraphPoint u v n t) x := by
  have H := netGraph_private_height u v n x hn hu hv hx t
  by_cases h : t ≤ 1-t
  · refine ⟨0, Or.inl rfl, ?_⟩
    rw [min_eq_left h] at H
    rw [sub_zero, abs_of_nonneg ht]
    linarith
  · refine ⟨1, Or.inr rfl, ?_⟩
    rw [min_eq_right (le_of_not_ge h)] at H
    rw [abs_of_nonpos (sub_nonpos.mpr ht')]
    linarith

theorem netGraph_cross_route {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v n U V N : E) (t s C : ℝ)
    (hn : ‖n‖ = 1) (hN : ‖N‖ = 1) (hC : 0 ≤ C)
    (hu : inner ℝ u n = 0) (hv : inner ℝ v n = 0)
    (hU : inner ℝ U N = 0) (hV : inner ℝ V N = 0)
    (hy : inner ℝ (netGraphPoint U V N s) n = 0)
    (hx : inner ℝ (netGraphPoint u v n t) N = 0)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ e f : ℝ, (e = 0 ∨ e = 1) ∧ (f = 0 ∨ f = 1) ∧
      (3/2 : ℝ) * |t-e| * dist v u +
      C * dist (netGraphPoint u v n e) (netGraphPoint U V N f) +
      (3/2 : ℝ) * |s-f| * dist V U ≤
      (6+7*C) * dist (netGraphPoint u v n t) (netGraphPoint U V N s) := by
  let p := netGraphPoint u v n
  let q := netGraphPoint U V N
  obtain ⟨e, he, h₁⟩ := netGraph_escape u v n (q s) hn hu hv hy t ht.1 ht.2
  obtain ⟨f, hf, h₂⟩ := netGraph_escape U V N (p t) hN hU hV hx s hs.1 hs.2
  change 3/2 * |t-e| * dist v u ≤ 3 * dist (p t) (q s) at h₁
  change 3/2 * |s-f| * dist V U ≤ 3 * dist (q s) (p t) at h₂
  rw [dist_comm (q s) (p t)] at h₂
  have h₃ : dist (p e) (p t) ≤ 3 * dist (p t) (q s) := by
    rw [dist_comm (p e) (p t)]
    exact (netGraph_chord_upper u v n hn t e).trans h₁
  have h₄ : dist (q s) (q f) ≤ 3 * dist (p t) (q s) :=
    (netGraph_chord_upper U V N hN s f).trans h₂
  have h₅ : dist (p e) (q f) ≤ 7 * dist (p t) (q s) := by
    linarith only [dist_triangle (p e) (p t) (q f), dist_triangle (p t) (q s) (q f),
      h₃, h₄]
  refine ⟨e, f, he, hf, ?_⟩
  change 3/2 * |t-e| * dist v u + C * dist (p e) (q f) +
    3/2 * |s-f| * dist V U ≤ (6+7*C) * dist (p t) (q s)
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left h₅ hC]
```
