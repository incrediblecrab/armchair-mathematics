```lean
theorem fibre_glueQ_scaleVec {m : Type*} [Fintype m] (A : Matrix m m ℝ)
    (v : m → ℝ) (r : ℝ) : glueQ A (r • v) = r^2 * glueQ A v := by
  simp only [glueQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem fibre_glueQ_sub {m : Type*} [Fintype m] (A B : Matrix m m ℝ)
    (v : m → ℝ) : glueQ (A - B) v = glueQ A v - glueQ B v := by
  simp [glueQ, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem fibre_psd_contact {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : A.PosSemidef)
    (hcut : ∀ s : ℝ, 0 < s → ¬ (A - s • (1 : Matrix m m ℝ)).PosSemidef) :
    ∃ w : m → ℝ, w ≠ 0 ∧ A.mulVec w = 0 := by
  classical
  by_contra! h
  let Z := Metric.sphere (0 : m → ℝ) 1
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F : ℝ × Z → ℝ := fun q =>
    glueQ A q.2.val - q.1 * glueQ (1 : Matrix m m ℝ) q.2.val
  have hc (M : Matrix m m ℝ) : Continuous (fun q : ℝ × Z => glueQ M q.2.val) := by
    have hk (k : m) : Continuous (fun q : ℝ × Z => q.2.val k) :=
      (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
    have H (S : Finset m) (g : m → ℝ × Z → ℝ) (hg : ∀ j, Continuous (g j)) :
        Continuous (fun q => ∑ j ∈ S, g j q) := by
      induction S using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous (fun _ : ℝ × Z => (0 : ℝ)))
      | insert i S hi ih =>
        simpa only [Finset.sum_insert hi, Pi.add_def] using (hg i).add ih
    let G (i j : m) (q : ℝ × Z) := q.2.val i * M i j * q.2.val j
    have hG (i j : m) : Continuous (G i j) := by
      simpa only [G, Pi.mul_def] using ((hk i).mul (continuous_const (y := M i j))).mul (hk j)
    exact H Finset.univ (fun i q => ∑ j, G i j q) (fun i => H Finset.univ (G i) (hG i))
  have hF : Continuous F := (hc A).sub (continuous_fst.mul (hc 1))
  have h0 (z : Z) : 0 < F (0,z) := by
    have hz : ‖z.val‖ = 1 := by simpa [Metric.mem_sphere] using z.property
    have hn : z.val ≠ 0 := by intro he; simp [he] at hz
    have hp := hA.dotProduct_mulVec_nonneg z.val
    have hne := mt (hA.dotProduct_mulVec_zero_iff (x := z.val)).mp (h z.val hn)
    simpa [F, glueQ_eq] using lt_of_le_of_ne hp (Ne.symm hne)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (faceSchur_pos_near F hF h0)
  let s := r/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsball : s ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
    dsimp [s]; linarith
  have hall : ∀ z : Z, 0 < F (s,z) := hball hsball
  apply hcut s hs
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    have hij : A j i = A i j := congrFun (congrFun hA.isHermitian i) j
    change A j i - s * (1 : Matrix m m ℝ) j i = A i j - s * (1 : Matrix m m ℝ) i j
    simp [hij, Matrix.one_apply, eq_comm]
  · intro v
    rw [← glueQ_eq, fibre_glueQ_sub, glueQ_smul]
    by_cases hv : v = 0
    · simp [hv, glueQ]
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u := ‖v‖⁻¹ • v
    have hu : u ∈ Z := by
      change u ∈ Metric.sphere (0 : m → ℝ) 1
      simp [u, norm_smul, inv_mul_cancel₀ hn.ne']
    have hh := hall ⟨u, hu⟩
    change 0 < glueQ A (‖v‖⁻¹ • v) - s * glueQ (1 : Matrix m m ℝ) (‖v‖⁻¹ • v) at hh
    rw [fibre_glueQ_scaleVec, fibre_glueQ_scaleVec] at hh
    exact (pos_of_mul_pos_right (show 0 < ‖v‖⁻¹^2 *
      (glueQ A v - s * glueQ (1 : Matrix m m ℝ) v) by linarith only [hh])
      (sq_nonneg _)).le

theorem fibre_q_one {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ) :
    glueQ (1 : Matrix n n ℝ) a = ∑ i, a i^2 := by
  simp [glueQ, Matrix.one_apply, mul_ite, ite_mul, pow_two]

theorem fibre_q_outer {n : Type*} [Fintype n] (y a : n → ℝ) :
    glueQ (Matrix.vecMulVec y y) a = (∑ i, a i*y i)^2 := by
  simp only [glueQ, Matrix.vecMulVec_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem fibre_threshold_common_kernel {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hT : ∀ M, M.PosSemidef → (T M).PosSemidef) (hI : T 1 = 1)
    (B : Matrix m m ℝ)
    (hiff : ∀ H : Matrix n n ℝ, H.IsSymm → (H.PosSemidef ↔ (T H + B).PosSemidef))
    (y : n → ℝ) (hy : ∑ k, y k^2 = 1) :
    ∃ w : m → ℝ, w ≠ 0 ∧ (T (1 - Matrix.vecMulVec y y)).mulVec w = 0 ∧
      B.mulVec w = 0 := by
  let D : Matrix n n ℝ := 1 - Matrix.vecMulVec y y
  have symD : D.IsSymm := by
    ext i j
    change (1 : Matrix n n ℝ) j i - y j * y i = (1 : Matrix n n ℝ) i j - y i * y j
    simp [Matrix.one_apply, eq_comm, mul_comm]
  have hD : D.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨?_, ?_⟩
    · ext i j
      exact congrFun (congrFun symD i) j
    · intro a
      rw [← glueQ_eq]
      change 0 ≤ glueQ (1 - Matrix.vecMulVec y y) a
      rw [fibre_glueQ_sub, fibre_q_one, fibre_q_outer]
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a y
      simpa only [hy, mul_one] using sub_nonneg.mpr h
  have hB : B.PosSemidef := by
    simpa using (hiff 0 (by simp [Matrix.IsSymm])).mp Matrix.PosSemidef.zero
  have hneg (s : ℝ) (hs : 0 < s) : ¬ (D - s • (1 : Matrix n n ℝ)).PosSemidef := by
    intro h
    have hp := h.dotProduct_mulVec_nonneg y
    rw [← glueQ_eq, fibre_glueQ_sub, glueQ_smul] at hp
    have hDy : glueQ D y = 0 := by
      change glueQ (1 - Matrix.vecMulVec y y) y = 0
      rw [fibre_glueQ_sub, fibre_q_one, fibre_q_outer]
      simpa only [← pow_two, hy] using (show (1 : ℝ) - 1^2 = 0 by norm_num)
    rw [hDy, fibre_q_one, hy] at hp
    linarith
  have hcut (s : ℝ) (hs : 0 < s) : ¬ (T D + B - s • (1 : Matrix m m ℝ)).PosSemidef := by
    intro h
    apply hneg s hs
    apply (hiff _ ?_).mpr
    · simpa only [map_sub, map_smul, hI, sub_add_eq_add_sub] using h
    · ext i j
      have hh := congrFun (congrFun symD i) j
      change D j i - s * (1 : Matrix n n ℝ) j i = D i j - s * (1 : Matrix n n ℝ) i j
      change D j i = D i j at hh
      simp [hh, Matrix.one_apply, eq_comm]
  obtain ⟨w, hw, hk⟩ := fibre_psd_contact _ ((hT D hD).add hB) hcut
  have hs0 : glueQ (T D + B) w = 0 := by simp [glueQ_eq, hk]
  rw [glueQ_add, glueQ_eq, glueQ_eq] at hs0
  have h1 := (hT D hD).dotProduct_mulVec_nonneg w
  have h2 := hB.dotProduct_mulVec_nonneg w
  exact ⟨w, hw, (hT D hD).dotProduct_mulVec_zero_iff.mp (by linarith only [hs0, h2, h1]),
    hB.dotProduct_mulVec_zero_iff.mp (by linarith only [hs0, h2, h1])⟩

private theorem fibre_sqsum_pos {n : Type*} [Fintype n] {v : n → ℝ} (hv : v ≠ 0) :
    0 < ∑ k, v k^2 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ i))

theorem fibre_test_on_span {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (hT : ∀ M, M.PosSemidef → (T M).PosSemidef) (hI : T 1 = 1)
    (B : Matrix m m ℝ)
    (hiff : ∀ H : Matrix n n ℝ, H.IsSymm → (H.PosSemidef ↔ (T H + B).PosSemidef))
    (W : Submodule ℝ (m → ℝ))
    (hW : ∀ y : n → ℝ, ∑ k, y k^2 = 1 → ∀ w : m → ℝ,
      (T (1 - Matrix.vecMulVec y y)).mulVec w = 0 → w ∈ W)
    (heval : ∀ y : n → ℝ, ∑ k, y k^2 = 1 → ∀ w : m → ℝ,
      (T (1 - Matrix.vecMulVec y y)).mulVec w = 0 →
      ∀ H : Matrix n n ℝ, H.IsSymm → glueQ (T H) w = (∑ k, w k^2) * glueQ H y)
    (H : Matrix n n ℝ) (hH : H.IsSymm) :
    H.PosSemidef ↔ ∀ w ∈ W, 0 ≤ glueQ (T H + B) w := by
  constructor
  · intro h w _
    rw [glueQ_eq]
    exact ((hiff H hH).mp h).dotProduct_mulVec_nonneg w
  · intro ht
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      exact congrFun (congrFun hH i) j
    intro v
    rw [← glueQ_eq]
    by_cases hv : v = 0
    · simp [hv, glueQ]
    have hp := fibre_sqsum_pos hv
    let c := (Real.sqrt (∑ k, v k^2))⁻¹
    have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hp)
    let y := c • v
    have hy : ∑ k, y k^2 = 1 := by
      simp only [y, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      simpa only [c, inv_pow, Real.sq_sqrt hp.le] using inv_mul_cancel₀ hp.ne'
    obtain ⟨w, hw, hk, hb⟩ := fibre_threshold_common_kernel T hT hI B hiff y hy
    have hh := ht w (hW y hy w hk)
    have hBw : glueQ B w = 0 := by simp [glueQ_eq, hb]
    rw [glueQ_add, hBw, add_zero, heval y hy w hk H hH] at hh
    have hyy := nonneg_of_mul_nonneg_right hh (fibre_sqsum_pos hw)
    change 0 ≤ glueQ H (c • v) at hyy
    rw [fibre_glueQ_scaleVec] at hyy
    exact nonneg_of_mul_nonneg_right hyy (sq_pos_of_pos hc)

theorem fibre_shift_threshold {n m : Type*} (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ)
    (Q : Matrix n n ℝ) (hQ : Q.IsSymm) (S : Matrix m m ℝ)
    (h : ∀ Y : Matrix n n ℝ, Y.IsSymm →
      ((Y - Q).PosSemidef ↔ (T Y - S).PosSemidef))
    (H : Matrix n n ℝ) (hH : H.IsSymm) :
    H.PosSemidef ↔ (T H + (T Q - S)).PosSemidef := by
  simpa only [add_sub_cancel_right, map_add, add_sub_assoc] using h (H + Q) (hH.add hQ)
```
