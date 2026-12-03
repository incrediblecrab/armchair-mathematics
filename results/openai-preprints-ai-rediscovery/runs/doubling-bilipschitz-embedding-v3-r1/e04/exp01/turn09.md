```lean
theorem netGraph_lift_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v H : E) (a b : ℝ) (hH : ‖H‖ = 1)
    (hu : inner ℝ u H = 0) (hv : inner ℝ v H = 0) :
    dist (u + a • H) (v + b • H)^2 = dist u v ^ 2 + (a-b)^2 := by
  have hd : (u + a • H) - (v + b • H) = (u-v) + (a-b) • H := by
    rw [sub_smul]
    abel
  have ho : inner ℝ (u-v) ((a-b) • H) = 0 := by
    simp [real_inner_smul_right, inner_sub_left, hu, hv]
  rw [dist_eq_norm, hd, norm_add_sq_real, ho, norm_smul, hH, Real.norm_eq_abs,
    mul_one, sq_abs, dist_eq_norm u v]
  ring

theorem netGraph_lift_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v H : E) (a b : ℝ) (hH : ‖H‖ = 1)
    (hu : inner ℝ u H = 0) (hv : inner ℝ v H = 0) :
    let δ := dist (u + a • H) (v + b • H)
    dist u v ≤ δ ∧ |a-b| ≤ δ ∧ δ ≤ dist u v + |a-b| := by
  dsimp only
  have hs := netGraph_lift_sq u v H a b hH hu hv
  refine ⟨(sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_,
    (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp ?_,
    (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg (abs_nonneg _))).mp ?_⟩
  · linarith only [hs, sq_nonneg (a-b)]
  · linarith only [hs, sq_abs (a-b), sq_nonneg (dist u v)]
  · nlinarith only [hs, sq_abs (a-b),
      mul_nonneg (dist_nonneg : 0 ≤ dist u v) (abs_nonneg (a-b))]

noncomputable def netGraphPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u v n : E) (t : ℝ) : E :=
  u + t • (v - u) + ((dist v u / 2) * min t (1 - t)) • n

theorem netGraph_coordinate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U V n H : E) (a b t : ℝ) (hu : inner ℝ U H = a)
    (hv : inner ℝ V H = b) (hn : inner ℝ n H = 0) :
    inner ℝ (netGraphPoint U V n t) H = (1-t)*a + t*b := by
  simp only [netGraphPoint, inner_add_left, inner_sub_left, real_inner_smul_left,
    hu, hv, hn, mul_zero, add_zero]
  ring

theorem netGraph_edge_height {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U V n H : E) (a b t l h : ℝ)
    (hu : inner ℝ U H = a) (hv : inner ℝ V H = b) (hn : inner ℝ n H = 0)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc l h) (hb : b ∈ Set.Icc l h) :
    inner ℝ (netGraphPoint U V n t) H ∈ Set.Icc l h := by
  rw [netGraph_coordinate U V n H a b t hu hv hn]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.1),
      mul_nonneg ht.1 (sub_nonneg.mpr hb.1)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.2),
      mul_nonneg ht.1 (sub_nonneg.mpr hb.2)]

theorem netGraph_end_proximity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U V n : E) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (hn : ‖n‖ = 1) :
    dist (netGraphPoint U V n t) U ≤ 3/2 * dist V U ∧
    dist (netGraphPoint U V n t) V ≤ 3/2 * dist V U := by
  let m := U + t • (V-U)
  have hmin : 0 ≤ min t (1-t) := le_min ht.1 (sub_nonneg.mpr ht.2)
  have hcap : min t (1-t) ≤ 1 := (min_le_left _ _).trans ht.2
  have hpm : dist (netGraphPoint U V n t) m ≤ dist V U / 2 := by
    change dist (m + ((dist V U / 2) * min t (1-t)) • n) m ≤ _
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hn, mul_one,
      abs_of_nonneg (mul_nonneg (by positivity) hmin)]
    linarith only [mul_le_mul_of_nonneg_left hcap (show 0 ≤ dist V U / 2 by positivity)]
  have hmU : dist m U ≤ dist V U := by
    change dist (U + t • (V-U)) U ≤ _
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1, ← dist_eq_norm V U]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (dist_nonneg : 0 ≤ dist V U)
  have eqV : m - V = (t-1) • (V-U) := by
    simp only [m, sub_smul, one_smul]
    abel
  have hmV : dist m V ≤ dist V U := by
    rw [dist_eq_norm, eqV, norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr ht.2), ← dist_eq_norm V U]
    have h := mul_le_mul_of_nonneg_right (show -(t-1) ≤ 1 by linarith only [ht.1])
      (dist_nonneg : 0 ≤ dist V U)
    simpa only [one_mul] using h
  constructor
  · linarith only [hpm, hmU, dist_triangle (netGraphPoint U V n t) m U]
  · linarith only [hpm, hmV, dist_triangle (netGraphPoint U V n t) m V]

theorem netGraph_foot_proximity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v H n : E) (a b h t : ℝ)
    (hn : ‖n‖ = 1) (hH : ‖H‖ = 1) (hu : inner ℝ u H = 0)
    (hv : inner ℝ v H = 0) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : |a| ≤ 2*h) (hb : |b| ≤ 2*h) (hlen : dist u v + |a-b| ≤ 8*h) :
    let p := netGraphPoint (u + a • H) (v + b • H) n t
    dist p u ≤ 14*h ∧ dist p v ≤ 14*h := by
  let U := u + a • H
  let V := v + b • H
  let p := netGraphPoint U V n t
  change dist p u ≤ 14*h ∧ dist p v ≤ 14*h
  have L : dist V U ≤ 8*h := by
    rw [dist_comm]
    exact (netGraph_lift_bounds u v H a b hH hu hv).2.2.trans hlen
  have f (w : E) (c : ℝ) : dist (w + c • H) w = |c| := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hH, Real.norm_eq_abs, mul_one]
  obtain ⟨hU,hV⟩ := netGraph_end_proximity U V n t ht hn
  change dist p U ≤ _ at hU
  change dist p V ≤ _ at hV
  have hu' : dist U u ≤ 2*h := (f u a).le.trans ha
  have hv' : dist V v ≤ 2*h := (f v b).le.trans hb
  constructor
  · linarith only [dist_triangle p U u, hU, L, hu']
  · linarith only [dist_triangle p V v, hV, L, hv']

theorem netGraph_layer_resolution (h : ℕ → ℝ) (m n : ℕ) (δ : ℝ)
    (hp : ∀ k, 0 ≤ h k) (hd : ∀ k, h (k+1) = 2*h k)
    (hsame : m = n → h m ≤ δ)
    (hgap : |(if m = 0 then 0 else h m) - (if n = 0 then 0 else h n)| ≤ δ) :
    h (max m n) ≤ 2*δ := by
  let z (k : ℕ) := if k = 0 then (0:ℝ) else h k
  change |z m - z n| ≤ δ at hgap
  have mono : Monotone h := monotone_nat_of_le_succ (fun k => by linarith only [hd k, hp k])
  have jump {i j : ℕ} (hij : i < j) : h j ≤ 2*(z j-z i) := by
    have hi : z i ≤ h i := by
      by_cases he : i = 0
      · simpa only [z, if_pos he] using hp i
      · simp [z, he]
    have hj : z j = h j := if_neg (by omega)
    rw [hj]
    linarith only [hi, hd i, mono (show i+1 ≤ j from hij)]
  rcases lt_trichotomy m n with hl | he | hg
  · rw [max_eq_right hl.le]
    linarith only [jump hl, (abs_le.mp hgap).1]
  · rw [max_eq_left he.ge]
    linarith only [hsame he, hp m]
  · rw [max_eq_left hg.le]
    linarith only [jump hg, (abs_le.mp hgap).2]
```
