```lean
open Filter Topology MeasureTheory

theorem laurent_tsum_mul_of_convolution
    {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (U : ℤ → R) (hU : ∀ i j, U i * U j = U (i + j))
    (a b c : ℤ → ℂ)
    (ha : Summable fun i => ‖a i • U i‖)
    (hb : Summable fun i => ‖b i • U i‖)
    (hc : ∀ k, HasSum (fun i => a i * b (k - i)) (c k)) :
    (∑' i, a i • U i) * (∑' j, b j • U j) = ∑' k, c k • U k := by
  let Q : ℤ × ℤ → R := fun p => (a p.1 • U p.1) * (b p.2 • U p.2)
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun p => (p.2 + p.1, p.1)
      left_inv := by rintro ⟨k, i⟩; simp
      right_inv := by rintro ⟨i, j⟩; simp }
  have hQ : Summable Q :=
    Summable.of_norm_bounded (ha.mul_norm hb) (fun _ => le_rfl)
  have heQ : Summable (Q ∘ e) := e.summable_iff.mpr hQ
  calc
    (∑' i, a i • U i) * (∑' j, b j • U j) = ∑' p, Q p :=
      tsum_mul_tsum_of_summable_norm ha hb
    _ = ∑' p, (Q ∘ e) p := (e.tsum_eq Q).symm
    _ = ∑' k, ∑' i, (Q ∘ e) (k, i) := heQ.tsum_prod
    _ = ∑' k, c k • U k := by
      apply tsum_congr
      intro k
      let L : ℂ →L[ℂ] R := (ContinuousLinearMap.id ℂ ℂ).smulRight (U k)
      calc
        (∑' i, (Q ∘ e) (k, i)) = ∑' i, L (a i * b (k - i)) := by
          apply tsum_congr
          intro i
          change (a i • U i) * (b (k - i) • U (k - i)) =
            (a i * b (k - i)) • U k
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, hU,
            show i + (k - i) = k by omega]
        _ = L (∑' i, a i * b (k - i)) := (L.map_tsum (hc k).summable).symm
        _ = c k • U k := by rw [(hc k).tsum_eq]; rfl

noncomputable def weightedHaarCLM {p : ℝ} [Fact (0 < p)]
    (w : C(AddCircle p, ℂ)) : C(AddCircle p, ℂ) →L[ℂ] ℂ := by
  let μ : Measure (AddCircle p) := AddCircle.haarAddCircle
  have hint (f : C(AddCircle p, ℂ)) : Integrable (fun x => f x * w x) μ :=
    (f.continuous.mul w.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : C(AddCircle p, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f x * w x ∂μ
      map_add' := by
        intro f g
        change (∫ x, (f x + g x) * w x ∂μ) = _
        simp only [add_mul, integral_add (hint f) (hint g)]
      map_smul' := by
        intro c f
        change (∫ x, (c * f x) * w x ∂μ) = c * ∫ x, f x * w x ∂μ
        simp only [mul_assoc, integral_const_mul] }
  refine L.mkContinuous ‖w‖ (fun f => ?_)
  change ‖∫ x, f x * w x ∂μ‖ ≤ ‖w‖ * ‖f‖
  have hb : ∀ᵐ x ∂μ, ‖f x * w x‖ ≤ ‖w‖ * ‖f‖ := by
    apply Filter.Eventually.of_forall
    intro x
    rw [norm_mul, mul_comm ‖w‖]
    exact mul_le_mul (f.norm_coe_le_norm x) (w.norm_coe_le_norm x)
      (norm_nonneg _) (norm_nonneg _)
  simpa [μ] using norm_integral_le_of_norm_le_const hb

theorem fourierCoeff_product_hasSum {p : ℝ} [Fact (0 < p)]
    (f g : C(AddCircle p, ℂ)) (hf : Summable (fourierCoeff (⇑f))) (k : ℤ) :
    HasSum (fun i => fourierCoeff (⇑f) i * fourierCoeff (⇑g) (k - i))
      (fourierCoeff (fun x => f x * g x) k) := by
  let L := weightedHaarCLM (fourier (-k) * g)
  have heval (h : C(AddCircle p, ℂ)) :
      L h = ∫ x, h x * (fourier (-k) x * g x) ∂AddCircle.haarAddCircle := rfl
  have hterm (i : ℤ) :
      L (fourierCoeff (⇑f) i • fourier i) =
        fourierCoeff (⇑f) i * fourierCoeff (⇑g) (k - i) := by
    rw [map_smul, heval]
    congr 1
    change (∫ x, fourier i x * (fourier (-k) x * g x) ∂AddCircle.haarAddCircle) =
      ∫ x, fourier (-(k - i)) x * g x ∂AddCircle.haarAddCircle
    simp only [show -(k - i) = i + -k by omega, fourier_add, mul_assoc]
  have hresult : L f = fourierCoeff (fun x => f x * g x) k := by
    rw [heval]
    change _ = ∫ x, fourier (-k) x * (f x * g x) ∂AddCircle.haarAddCircle
    simp only [mul_left_comm (f _) (fourier (-k) _)]
  simpa only [hterm, hresult] using (hasSum_fourier_series_of_summable hf).mapL L

theorem finite_laurent_spectral_value
    {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (t : Rˣ) (z : ℂ) (hz : z ∈ spectrum ℂ (t : R)) (hz0 : z ≠ 0)
    (s : Finset ℤ) (a : ℤ → ℂ) :
    (∑ i ∈ s, a i * z ^ i) ∈ spectrum ℂ (∑ i ∈ s, a i • ((t ^ i : Rˣ) : R)) := by
  classical
  let m := ∑ i ∈ s, i.natAbs
  let d (i : ℤ) := (i + (m : ℤ)).toNat
  have hd (i : ℤ) (hi : i ∈ s) : i + (m : ℤ) = (d i : ℤ) := by
    have hb : i.natAbs ≤ m :=
      Finset.single_le_sum (fun j (_ : j ∈ s) => Nat.zero_le j.natAbs) hi
    dsimp [d]
    omega
  have hR (i : ℤ) (hi : i ∈ s) :
      ((t ^ i : Rˣ) : R) * (t : R) ^ m = (t : R) ^ (d i) := by
    have h := congrArg (fun u : Rˣ => (u : R)) (zpow_add t i (m : ℤ)).symm
    rw [hd i hi] at h
    simpa using h
  have hZ (i : ℤ) (hi : i ∈ s) : z ^ i * z ^ m = z ^ (d i) := by
    have h := (zpow_add₀ hz0 i (m : ℤ)).symm
    rw [hd i hi] at h
    simpa using h
  let v := ∑ i ∈ s, a i * z ^ i
  let q : Polynomial ℂ := Polynomial.C v * Polynomial.X ^ m -
    ∑ i ∈ s, Polynomial.C (a i) * Polynomial.X ^ (d i)
  have hroot : Polynomial.eval z q = 0 := by
    change (Polynomial.evalRingHom z) q = 0
    simp only [q, map_sub, map_mul, map_pow, map_sum]
    change Polynomial.eval z (Polynomial.C v) * (Polynomial.eval z Polynomial.X) ^ m -
      (∑ i ∈ s, Polynomial.eval z (Polynomial.C (a i)) *
        (Polynomial.eval z Polynomial.X) ^ (d i)) = 0
    simp only [Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero]
    change (∑ i ∈ s, a i * z ^ i) * z ^ m = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_assoc, hZ i hi]
  have hfactor : (Polynomial.aeval (t : R)) q =
      (algebraMap ℂ R v - ∑ i ∈ s, a i • ((t ^ i : Rˣ) : R)) * (t : R) ^ m := by
    simp only [q, map_sub, map_mul, map_pow, map_sum, Polynomial.aeval_C,
      Polynomial.aeval_X, sub_mul, Finset.sum_mul, Algebra.smul_def, mul_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hR i hi]
  have hn : (0 : ℂ) ∈ spectrum ℂ ((Polynomial.aeval (t : R)) q) := by
    rw [spectrum.map_polynomial_aeval]
    exact ⟨z, hz, hroot⟩
  have hnon := spectrum.mem_iff.mp hn
  rw [map_zero, zero_sub, hfactor] at hnon
  apply spectrum.mem_iff.mpr
  intro hu
  exact hnon ((hu.mul (t.isUnit.pow m)).neg)

theorem fourier_character_zpow {p : ℝ} (x : AddCircle p) (n : ℤ) :
    fourier n x = (fourier 1 x) ^ n := by
  have hz : fourier 1 x ≠ 0 := by
    have h : ‖fourier 1 x‖ = 1 := by rw [fourier_one, Circle.norm_coe]
    intro he
    simp [he] at h
  induction n using Int.induction_on with
  | zero => rw [fourier_zero, zpow_zero]
  | succ k ih => rw [fourier_add, ih, zpow_add₀ hz, zpow_one]
  | pred k ih =>
    apply mul_right_cancel₀ hz
    rw [← fourier_add, sub_add_cancel, ih, zpow_sub₀ hz, zpow_one, div_mul_cancel₀ _ hz]

theorem spectral_plateau_laurent_norm
    {p : ℝ} [Fact (0 < p)]
    {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] [NormOneClass R]
    (t : Rˣ) (f : C(AddCircle p, ℂ)) (x : AddCircle p)
    (hx : fourier 1 x ∈ spectrum ℂ (t : R))
    (hf : Summable (fourierCoeff (⇑f)))
    (hT : Summable fun i => fourierCoeff (⇑f) i • ((t ^ i : Rˣ) : R)) :
    ‖f x‖ ≤ ‖∑' i, fourierCoeff (⇑f) i • ((t ^ i : Rˣ) : R)‖ := by
  have hz : fourier 1 x ≠ 0 := by
    have h : ‖fourier 1 x‖ = 1 := by rw [fourier_one, Circle.norm_coe]
    intro he
    simp [he] at h
  have hv : Tendsto (fun s : Finset ℤ => ∑ i ∈ s, fourierCoeff (⇑f) i * fourier i x)
      atTop (𝓝 (f x)) :=
    (hasSum_fourier_series_of_summable hf).hasSum_apply x
  have hR : Tendsto (fun s : Finset ℤ => ∑ i ∈ s, fourierCoeff (⇑f) i • ((t ^ i : Rˣ) : R))
      atTop (𝓝 (∑' i, fourierCoeff (⇑f) i • ((t ^ i : Rˣ) : R))) := hT.hasSum
  apply le_of_tendsto_of_tendsto' hv.norm hR.norm
  intro s
  apply spectrum.norm_le_norm_of_mem
  have he : (∑ i ∈ s, fourierCoeff (⇑f) i * fourier i x) =
      ∑ i ∈ s, fourierCoeff (⇑f) i * (fourier 1 x) ^ i :=
    Finset.sum_congr rfl (fun i _ =>
      congrArg (fun z : ℂ => fourierCoeff (⇑f) i * z) (fourier_character_zpow x i))
  rw [he]
  exact finite_laurent_spectral_value t _ hx hz s _

theorem invariant_of_disjoint_weighted_fourier_plateaus
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] {p : ℝ} [Fact (0 < p)]
    (t : (H →L[ℂ] H)ˣ) (f g : C(AddCircle p, ℂ)) (x y : AddCircle p)
    (hx : fourier 1 x ∈ spectrum ℂ (t : H →L[ℂ] H))
    (hy : fourier 1 y ∈ spectrum ℂ (t : H →L[ℂ] H))
    (hfx : f x ≠ 0) (hgy : g y ≠ 0) (hdis : ∀ z, f z * g z = 0)
    (hf : Summable fun i : ℤ =>
      ‖fourierCoeff (⇑f) i‖ * max 1 ‖((t ^ i : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖)
    (hg : Summable fun i : ℤ =>
      ‖fourierCoeff (⇑g) i‖ * max 1 ‖((t ^ i : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ v ∈ M, (t : H →L[ℂ] H) v ∈ M := by
  let U (i : ℤ) : H →L[ℂ] H := ↑(t ^ i)
  let A (h : C(AddCircle p, ℂ)) : H →L[ℂ] H := ∑' i, fourierCoeff (⇑h) i • U i
  have hU (i j : ℤ) : U i * U j = U (i + j) := by simp [U, zpow_add]
  have hs (c : ℤ → ℂ) (hc : Summable fun i => ‖c i‖ * max 1 ‖U i‖) :
      Summable c ∧ Summable (fun i => ‖c i • U i‖) := by
    constructor
    · apply Summable.of_norm_bounded hc
      intro i
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (le_max_left 1 ‖U i‖) (norm_nonneg (c i))
    · apply Summable.of_norm_bounded hc
      intro i
      rw [norm_norm, norm_smul]
      exact mul_le_mul_of_nonneg_left (le_max_right 1 ‖U i‖) (norm_nonneg (c i))
  obtain ⟨haf, hF⟩ := hs (fourierCoeff (⇑f)) hf
  obtain ⟨hag, hG⟩ := hs (fourierCoeff (⇑g)) hg
  have hFn : A f ≠ 0 := by
    intro he
    have hb : ‖f x‖ ≤ ‖A f‖ := spectral_plateau_laurent_norm t f x hx haf hF.of_norm
    rw [he, norm_zero] at hb
    exact (norm_pos_iff.mpr hfx).not_ge hb
  have hGn : A g ≠ 0 := by
    intro he
    have hb : ‖g y‖ ≤ ‖A g‖ := spectral_plateau_laurent_norm t g y hy hag hG.of_norm
    rw [he, norm_zero] at hb
    exact (norm_pos_iff.mpr hgy).not_ge hb
  have hc (k : ℤ) : HasSum
      (fun i => fourierCoeff (⇑f) i * fourierCoeff (⇑g) (k - i)) 0 := by
    simpa [hdis, fourierCoeff] using fourierCoeff_product_hasSum f g haf k
  have hFG : A f * A g = 0 := by
    simpa only [zero_smul, tsum_zero] using
      laurent_tsum_mul_of_convolution U hU _ _ (fun _ => 0) hF hG hc
  have h1 : U 1 = (t : H →L[ℂ] H) := by simp [U]
  have ht (i : ℤ) : U i * (t : H →L[ℂ] H) = (t : H →L[ℂ] H) * U i := by
    calc
      _ = U (i + 1) := by simpa only [h1] using hU i 1
      _ = U (1 + i) := congrArg U (add_comm i 1)
      _ = _ := by simpa only [h1] using (hU 1 i).symm
  have hcomm : A f * (t : H →L[ℂ] H) = (t : H →L[ℂ] H) * A f := by
    calc
      _ = ∑' i, (fourierCoeff (⇑f) i • U i) * (t : H →L[ℂ] H) :=
        (hF.of_norm.tsum_mul_right _).symm
      _ = ∑' i, (t : H →L[ℂ] H) * (fourierCoeff (⇑f) i • U i) := by
        apply tsum_congr
        intro i
        rw [smul_mul_assoc, mul_smul_comm, ht]
      _ = _ := hF.of_norm.tsum_mul_left _
  refine ⟨LinearMap.ker (A f).toLinearMap, (A f).isClosed_ker, ?_, ?_, ?_⟩
  · intro h
    apply hGn
    ext v
    have hv : A g v ∈ LinearMap.ker (A f).toLinearMap := DFunLike.congr_fun hFG v
    rw [h] at hv
    simpa using hv
  · intro h
    apply hFn
    ext v
    have hv : v ∈ LinearMap.ker (A f).toLinearMap := by rw [h]; trivial
    exact hv
  · intro v hv
    change A f v = 0 at hv
    change A f ((t : H →L[ℂ] H) v) = 0
    calc
      _ = (t : H →L[ℂ] H) (A f v) := DFunLike.congr_fun hcomm v
      _ = 0 := by rw [hv, map_zero]
```
