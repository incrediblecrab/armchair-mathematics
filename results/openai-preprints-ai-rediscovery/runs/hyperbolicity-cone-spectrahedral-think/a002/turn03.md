```lean
open Matrix

theorem rational_graph_dvd_psd_det {ι : Type} {N : ℕ}
    (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (a b : MvPolynomial ι ℝ) (hab : IsRelPrime a b)
    (ha : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x a ≠ 0)
    (M : Matrix (Fin N) (Fin N) (Polynomial (MvPolynomial ι ℝ)))
    (hM : M.IsSymm)
    (hK : ∀ x ∈ Set.univ.pi s, ∀ z : ℝ,
      (M.map (Polynomial.eval₂RingHom (MvPolynomial.eval x) z)).PosSemidef ↔
        -(MvPolynomial.eval x b) / MvPolynomial.eval x a ≤ z) :
    Polynomial.C a * Polynomial.X + Polynomial.C b ∣ M.det := by
  classical
  apply rational_graph_dvd s hs a b M.det hab ha
  intro x hx
  let z₀ := -(MvPolynomial.eval x b) / MvPolynomial.eval x a
  let F (z : ℝ) := M.map (Polynomial.eval₂RingHom (MvPolynomial.eval x) z)
  have hmap : M.det.eval₂ (MvPolynomial.eval x) z₀ = (F z₀).det := by
    exact (Polynomial.eval₂RingHom (MvPolynomial.eval x) z₀).map_det M
  change M.det.eval₂ (MvPolynomial.eval x) z₀ = 0
  rw [hmap]
  by_contra hd
  have h₀ : (F z₀).PosSemidef := (hK x hx z₀).2 le_rfl
  have hu : IsUnit (F z₀) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hd
  have hstrict (v : Fin N → ℝ) (hv : v ≠ 0) :
      0 < dotProduct (star v) ((F z₀).mulVec v) := by
    first
    | have hp : (F z₀).PosDef := by
        first
        | exact h₀.posDef_of_isUnit hu
        | exact h₀.posDef_iff_isUnit.mpr hu
        | exact h₀.posDef_iff_det_ne_zero.mpr hd
        | exact h₀.posDef_of_det_ne_zero hd
        | exact h₀.posDef_iff_det_pos.mpr (lt_of_le_of_ne h₀.det_nonneg hd.symm)
        | exact?
      first
      | exact hp.dotProduct_mulVec_pos hv
      | exact hp.dotProduct_mulVec_pos v hv
      | exact hp.2 v hv
      | exact (Matrix.posDef_iff_dotProduct_mulVec.mp hp).2 v hv
      | exact?
    | have hn : 0 ≤ dotProduct (star v) ((F z₀).mulVec v) := by
        first | exact h₀.dotProduct_mulVec_nonneg v | exact h₀.2 v | exact?
      refine lt_of_le_of_ne hn (fun he => hv ?_)
      have hz : (F z₀).mulVec v = 0 := by
        first
        | exact (h₀.dotProduct_mulVec_zero_iff v).mp he.symm
        | exact h₀.dotProduct_mulVec_zero_iff.mp he.symm
        | exact?
      have hi : Function.Injective (F z₀).mulVec := by
        first
        | exact Matrix.mulVec_injective_iff_isUnit.mpr hu
        | exact (Matrix.mulVec_injective_iff_isUnit _).mpr hu
        | exact?
      exact hi (by simpa using hz)
  let q (z : ℝ) (v : Fin N → ℝ) : ℝ :=
    ∑ i, ∑ j, v i * F z i j * v j
  have hq (z : ℝ) (v : Fin N → ℝ) :
      q z v = dotProduct (star v) ((F z).mulVec v) := by
    simp [q, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hc (i j : Fin N) : Continuous (fun z : ℝ => F z i j) := by
    change Continuous (fun z : ℝ => (M i j).eval₂ (MvPolynomial.eval x) z)
    simpa only [Polynomial.eval_map] using
      ((M i j).map (MvPolynomial.eval x)).continuous
  let S := Metric.sphere (0 : Fin N → ℝ) 1
  have hcompact : IsCompact S := isCompact_sphere _ _
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hcompact
  let bad : Set (ℝ × S) := {y | q y.1 y.2 ≤ 0}
  have hcont : Continuous (fun y : ℝ × S => q y.1 y.2) := by
    have hc' (i : Fin N) : Continuous (fun y : ℝ × S => (y.2 : Fin N → ℝ) i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have hsum (g : Fin N → ℝ × S → ℝ) (hg : ∀ i, Continuous (g i))
        (t : Finset (Fin N)) : Continuous (fun y : ℝ × S => ∑ i ∈ t, g i y) := by
      induction t using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty] using
          (continuous_const : Continuous (fun _ : ℝ × S => (0 : ℝ)))
      | @insert i t hi ih =>
        simp only [Finset.sum_insert hi]
        first
        | exact continuous_add.comp ((hg i).prodMk ih)
        | exact continuous_add.comp ((hg i).prod_mk ih)
        | exact (hg i).add ih
        | simpa only [Pi.add_def] using (hg i).add ih
        | convert (hg i).add ih using 1 <;> ext y <;> rfl
    let term (i j : Fin N) (y : ℝ × S) : ℝ :=
      (y.2 : Fin N → ℝ) i * F y.1 i j * (y.2 : Fin N → ℝ) j
    have ht (i j : Fin N) : Continuous (term i j) :=
      ((hc' i).mul ((hc i j).comp continuous_fst)).mul (hc' j)
    exact hsum (fun i y => ∑ j, term i j y)
      (fun i => hsum (term i) (ht i) Finset.univ) Finset.univ
  have hclosed : IsClosed (Prod.fst '' bad) := by
    have hproj : IsClosedMap (Prod.fst : ℝ × S → ℝ) := by
      first | exact isClosedMap_fst | exact isClosedMap_fst_of_compactSpace | exact?
    exact hproj bad (isClosed_le hcont continuous_const)
  have hout₀ : z₀ ∉ Prod.fst '' bad := by
    rintro ⟨⟨z, v⟩, hle, heq⟩
    change z = z₀ at heq
    subst z
    have hn := v.property
    change dist (v : Fin N → ℝ) 0 = 1 at hn
    have hv : (v : Fin N → ℝ) ≠ 0 := by
      intro h
      simpa [h] using hn
    have hp : 0 < q z₀ v := by
      rw [hq]
      exact hstrict v hv
    exact (not_lt_of_ge (show q z₀ v ≤ 0 from hle)) hp
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl z₀ hout₀
  let z₁ := z₀ - δ / 2
  have hz₁ : z₁ ∈ Metric.ball z₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [z₁]
    constructor <;> linarith
  have hout₁ : z₁ ∉ Prod.fst '' bad := hball hz₁
  have hnn (v : Fin N → ℝ) : 0 ≤ dotProduct (star v) ((F z₁).mulVec v) := by
    rw [← hq]
    by_contra! hneg
    have hv : v ≠ 0 := by
      rintro rfl
      simpa [q] using hneg
    let r : ℝ := ‖v‖⁻¹
    have hr : 0 ≤ r := inv_nonneg.mpr (norm_nonneg v)
    have hnorm : r • v ∈ S := by
      change dist (r • v) 0 = 1
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
    apply hout₁
    refine ⟨(z₁, ⟨r • v, hnorm⟩), ?_, rfl⟩
    change q z₁ (r • v) ≤ 0
    have hscale : q z₁ (r • v) = r ^ 2 * q z₁ v := by
      simp only [q, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hscale]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le
  have hherm : (F z₁).IsHermitian := by
    change (F z₁).conjTranspose = F z₁
    apply Matrix.ext
    intro i j
    have hij : M j i = M i j := congrFun (congrFun hM i) j
    change star ((Polynomial.eval₂RingHom (MvPolynomial.eval x) z₁) (M j i)) =
      (Polynomial.eval₂RingHom (MvPolynomial.eval x) z₁) (M i j)
    simp only [star_trivial, hij]
  have hpsd : (F z₁).PosSemidef := by
    first
    | exact ⟨hherm, hnn⟩
    | exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm hnn
    | exact Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, hnn⟩
    | exact?
  have hle : z₀ ≤ z₁ := (hK x hx z₁).1 hpsd
  dsimp only [z₁] at hle
  linarith
```
