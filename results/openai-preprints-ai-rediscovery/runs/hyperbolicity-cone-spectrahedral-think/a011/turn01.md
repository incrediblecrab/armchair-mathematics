```lean
private theorem markedGraph_shift_eval {ι : Type} (p : MvPolynomial ι ℝ)
    (e y : ι → ℝ) (s : ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial p e (y - s • e)) =
      Polynomial.aeval (t + (s : ℂ)) (linePolynomial p e y) := by
  unfold linePolynomial
  induction p using MvPolynomial.induction_on
  · simp
  · rename_i f g hf hg
    simp only [MvPolynomial.eval₂_add, map_add, hf, hg]
  · rename_i f i hf
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_sub,
      Polynomial.aeval_C, Polynomial.aeval_X, hf]
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> push_cast <;> ring

private theorem markedGraph_inward_step {ι : Type} (p : MvPolynomial ι ℝ)
    (e y : ι → ℝ) (hy : y ∈ hyperbolicityCone p e)
    (h0 : Polynomial.aeval (0 : ℂ) (linePolynomial p e y) ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ y - s • e ∈ hyperbolicityCone p e := by
  let Q := (linePolynomial p e y).map (algebraMap ℝ ℂ)
  have hQ (t : ℂ) : Q.eval t = Polynomial.aeval t (linePolynomial p e y) := by
    simp only [Q, Polynomial.eval_map, Polynomial.aeval_def]
  have ho : IsOpen {t : ℂ | Q.eval t ≠ 0} := isOpen_ne Q.continuous continuous_const
  have hm : (0 : ℂ) ∈ {t : ℂ | Q.eval t ≠ 0} := by
    change Q.eval 0 ≠ 0
    rwa [hQ]
  obtain ⟨s, hs, hb⟩ := Metric.isOpen_iff.mp ho 0 hm
  refine ⟨s, hs, ?_⟩
  intro t ht
  rw [markedGraph_shift_eval] at ht
  obtain ⟨him, hre⟩ := hy (t + (s : ℂ)) ht
  have hi : t.im = 0 := by simpa using him
  have hr : 0 ≤ t.re + s := by simpa using hre
  refine ⟨hi, ?_⟩
  by_contra! hneg
  have htR : t + (s : ℂ) = ((t.re + s : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hi]
  have htB : t + (s : ℂ) ∈ Metric.ball 0 s := by
    rw [Metric.mem_ball, dist_zero_right, htR]
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] using
      (show t.re + s < s by linarith)
  exact (hb htB) ((hQ _).trans ht)

set_option maxHeartbeats 800000 in
/-- On an affine marked slice of a cone pencil, definiteness at one height and
a nonzero PSD mark force a marked kernel vector at the polynomial graph height.
No divisibility of the pencil determinant or prior feasibility of the graph
point is assumed. -/
theorem markedGraph_kernel_of_cone_pencil {ι : Type} {n : ℕ}
    (p : MvPolynomial ι ℝ) (e x m : ι → ℝ)
    (L : (ι → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hrep : ∀ y, y ∈ hyperbolicityCone p e ↔ (L y).PosSemidef)
    (he : ∀ w : Fin n → ℝ, w ≠ 0 → 0 < glueQ (L e) w)
    (hm : (L m).PosSemidef) (hm0 : L m ≠ 0)
    (s₀ : ℝ) (hsym : (L (x + s₀ • m)).IsSymm)
    (hbase : ∀ w : Fin n → ℝ, w ≠ 0 → 0 < glueQ (L (x + s₀ • m)) w)
    (a b : ℝ) (ha : a ≠ 0)
    (hgraph : ∀ s : ℝ, Polynomial.aeval (0 : ℂ) (linePolynomial p e (x + s • m)) =
      ((b + s * a : ℝ) : ℂ)) :
    x + (-b / a) • m ∈ hyperbolicityCone p e ∧
      ∃ w : Fin n → ℝ, (L (x + (-b / a) • m)).mulVec w = 0 ∧
        (L m).mulVec w ≠ 0 := by
  classical
  let A := L m
  let B := L (x + s₀ • m)
  let S := Metric.sphere (0 : Fin n → ℝ) 1
  let R (w : Fin n → ℝ) := glueQ A w / glueQ B w
  have hB (w : Fin n → ℝ) (hw : w ≠ 0) : 0 < glueQ B w := hbase w hw
  have hscale (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (w : Fin n → ℝ) :
      glueQ M (c • w) = c ^ 2 * glueQ M w := by
    simp only [glueQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hunit (w : Fin n → ℝ) (hw : w ≠ 0) : ‖w‖⁻¹ • w ∈ S := by
    change dist (‖w‖⁻¹ • w) 0 = 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hne (w : Fin n → ℝ) (hw : w ∈ S) : w ≠ 0 := by
    rintro rfl
    have hh : dist (0 : Fin n → ℝ) 0 = 1 := hw
    simpa using hh
  have hc (M : Matrix (Fin n) (Fin n) ℝ) : Continuous (glueQ M) := by
    unfold glueQ
    fun_prop
  have hRc : ContinuousOn R S :=
    (hc A).continuousOn.div (hc B).continuousOn (fun w hw => (hB w (hne w hw)).ne')
  obtain ⟨v, hv⟩ := glueQ_exists_pos hm hm0
  have hv0 : v ≠ 0 := by
    rintro rfl
    simpa [glueQ] using hv
  obtain ⟨u, hu, hmax⟩ :=
    (isCompact_sphere (0 : Fin n → ℝ) (1 : ℝ)).exists_isMaxOn
      ⟨_, hunit v hv0⟩ hRc
  have hu0 := hne u hu
  have hle (w : Fin n → ℝ) (hw : w ≠ 0) : R w ≤ R u := by
    have hh : R (‖w‖⁻¹ • w) = R w := by
      simp only [R, hscale]
      field_simp [norm_ne_zero_iff.mpr hw, (hB w hw).ne'] <;> ring
    rw [← hh]
    exact (isMaxOn_iff.mp hmax) _ (hunit w hw)
  have hru : 0 < R u := (div_pos hv (hB v hv0)).trans_le (hle v hv0)
  have hAu : glueQ A u = R u * glueQ B u :=
    (div_mul_cancel₀ _ (hB u hu0).ne').symm
  let s := s₀ - (R u)⁻¹
  let y := x + s • m
  have hM : L y = B + (-(R u)⁻¹) • A := by
    simp only [y, s, B, A, map_add, map_smul, sub_smul, neg_smul] <;> abel
  have hpsd : (L y).PosSemidef := by
    rw [hM]
    apply glue_shift_psd hsym hm
    intro w
    by_cases hw : w = 0
    · simp [hw, glueQ]
    have hh : glueQ A w ≤ R u * glueQ B w := (div_le_iff₀ (hB w hw)).1 (hle w hw)
    have hd : glueQ A w / R u ≤ glueQ B w :=
      (div_le_iff₀ hru).2 (by simpa only [mul_comm (glueQ B w) (R u)] using hh)
    rw [neg_mul, ← sub_eq_add_neg, mul_comm (R u)⁻¹, ← div_eq_mul_inv]
    exact sub_nonneg.mpr hd
  have hnull : glueQ (L y) u = 0 := by
    rw [hM, glueQ_add, glueQ_smul, hAu]
    field_simp [hru.ne'] <;> ring
  have hy := (hrep y).2 hpsd
  have hroot : Polynomial.aeval (0 : ℂ) (linePolynomial p e y) = 0 := by
    by_contra hn
    obtain ⟨δ, hδ, hδK⟩ := markedGraph_inward_step p e y hy hn
    have htest := ((hrep _).1 hδK).dotProduct_mulVec_nonneg u
    have heq : L (y - δ • e) = L y + (-δ) • L e := by simp [sub_eq_add_neg]
    rw [← glueQ_eq, heq, glueQ_add, glueQ_smul, hnull, zero_add, neg_mul] at htest
    exact (not_lt_of_ge htest) (neg_neg_of_pos (mul_pos hδ (he u hu0)))
  have habC : ((b + s * a : ℝ) : ℂ) = 0 := (hgraph s).symm.trans hroot
  have hab : b + s * a = 0 := by exact_mod_cast habC
  have hs : s = -b / a := (eq_div_iff ha).2 (by linarith only [hab])
  rw [← hs]
  refine ⟨hy, u, ?_, ?_⟩
  · change (L y).mulVec u = 0
    have hh : dotProduct (star u) ((L y).mulVec u) = 0 :=
      (glueQ_eq (L y) u).symm.trans hnull
    first
    | exact (hpsd.dotProduct_mulVec_zero_iff u).1 hh
    | exact hpsd.dotProduct_mulVec_zero_iff.1 hh
    | exact (hpsd.mulVec_eq_zero_iff u).2 hh
    | exact?
  · change A.mulVec u ≠ 0
    intro hz
    have hp : 0 < glueQ A u := hAu.symm ▸ mul_pos hru (hB u hu0)
    rw [glueQ_eq, hz] at hp
    simpa using hp
```
