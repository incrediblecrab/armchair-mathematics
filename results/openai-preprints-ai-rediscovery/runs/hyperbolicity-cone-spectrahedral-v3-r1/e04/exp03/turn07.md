```lean
open Matrix
open scoped BigOperators MatrixOrder

noncomputable def graphBase {I n : Type} [Fintype I] (A : I → Matrix n n ℝ) :
    Matrix n n (MvPolynomial I ℝ) :=
  fun j k => ∑ i, MvPolynomial.X i * MvPolynomial.C (A i j k)

noncomputable abbrev graphConst {I n : Type} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℝ) : Matrix n n (MvPolynomial I ℝ) :=
  (MvPolynomial.C : ℝ →+* MvPolynomial I ℝ).mapMatrix Z

noncomputable def graphAt {I n : Type} [Fintype I] (A : I → Matrix n n ℝ)
    (x : I → ℝ) : Matrix n n ℝ := ∑ i, x i • A i

theorem graph_det_spec {I n : Type} [Fintype I] [Fintype n] [DecidableEq n]
    (A : I → Matrix n n ℝ) (Z : Matrix n n ℝ) (a b : MvPolynomial I ℝ) (x : I → ℝ) :
    MvPolynomial.eval x (a • graphBase A - b • graphConst Z).det =
      (MvPolynomial.eval x a • graphAt A x - MvPolynomial.eval x b • Z).det := by
  rw [RingHom.map_det]
  congr 1
  ext j k
  change MvPolynomial.eval x (a * (∑ i, MvPolynomial.X i * MvPolynomial.C (A i j k)) -
    b * MvPolynomial.C (Z j k)) =
      MvPolynomial.eval x a * graphAt A x j k - MvPolynomial.eval x b * Z j k
  simp [graphAt, Matrix.sum_apply]

theorem graph_smul_mv {R n : Type} [CommRing R] [Fintype n]
    (c : R) (A : Matrix n n R) (v : n → R) :
    (c • A).mulVec v = c • A.mulVec v := by
  funext j
  change (∑ k, (c * A j k) * v k) = c * ∑ k, A j k * v k
  simp only [Finset.mul_sum, mul_assoc]

theorem graph_kernel_detect {R n : Type} [CommRing R] [IsDomain R]
    [Fintype n] [DecidableEq n] (a b c : R) (B Z : Matrix n n R)
    (ha : a ≠ 0) (hd : (a • B - b • Z).det = 0)
    (hi : (B + c • Z).det ≠ 0) :
    ∃ v : n → R, (a • B - b • Z).mulVec v = 0 ∧ Z.mulVec v ≠ 0 := by
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  refine ⟨v, he, ?_⟩
  intro hz
  have hb : B.mulVec v = 0 := by
    rw [Matrix.sub_mulVec, graph_smul_mv, graph_smul_mv, hz, smul_zero, sub_zero] at he
    funext j
    exact (mul_eq_zero.mp (congrFun he j)).resolve_left ha
  apply hi
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  exact ⟨v, hv, by rw [Matrix.add_mulVec, graph_smul_mv, hz, hb, smul_zero, add_zero]⟩

theorem graph_patch_kernel {I n : Type} [Fintype I] [Fintype n] [DecidableEq n]
    (A : I → Matrix n n ℝ) (Z : Matrix n n ℝ) (a b : MvPolynomial I ℝ)
    (s : I → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (ha : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x a ≠ 0)
    (hd : ∀ x ∈ Set.univ.pi s,
      (graphAt A x - (MvPolynomial.eval x b / MvPolynomial.eval x a) • Z).det = 0)
    (x₀ : I → ℝ) (c : ℝ) (hi : (graphAt A x₀ + c • Z).det ≠ 0) :
    ∃ v : n → MvPolynomial I ℝ, (a • graphBase A - b • graphConst Z).mulVec v = 0 ∧
      (graphConst Z).mulVec v ≠ 0 := by
  classical
  apply graph_kernel_detect a b (MvPolynomial.C c)
  · intro h
    let x := fun i => (hs i).nonempty.choose
    exact ha x (fun i _ => (hs i).nonempty.choose_spec) (by simp [h])
  · apply MvPolynomial.funext_set s hs
    intro x hx
    rw [graph_det_spec, map_zero]
    have hr : MvPolynomial.eval x a * (MvPolynomial.eval x b / MvPolynomial.eval x a) =
        MvPolynomial.eval x b := by field_simp [ha x hx]
    have he : MvPolynomial.eval x a • graphAt A x - MvPolynomial.eval x b • Z =
        MvPolynomial.eval x a •
          (graphAt A x - (MvPolynomial.eval x b / MvPolynomial.eval x a) • Z) := by
      rw [smul_sub, smul_smul, hr]
    rw [he, Matrix.det_smul, hd x hx, mul_zero]
  · intro h
    apply hi
    have he := graph_det_spec A Z 1 (-MvPolynomial.C c) x₀
    simp only [one_smul, neg_smul, sub_neg_eq_add, map_one, map_neg, MvPolynomial.eval_C] at he
    rw [← he, h, map_zero]

theorem graph_deriv_mulVec {R n : Type} [CommRing R] [Algebra ℝ R] [Fintype n]
    (D : Derivation ℝ R R) (K : Matrix n n R) (v : n → R) :
    (fun j => D (K.mulVec v j)) =
      (K.map D).mulVec v + K.mulVec (fun j => D (v j)) := by
  funext j
  change D (∑ k, K j k * v k) =
    (∑ k, D (K j k) * v k) + ∑ k, K j k * D (v k)
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem graph_deriv_null {R n : Type} [CommRing R] [Algebra ℝ R] [Fintype n]
    (D : Derivation ℝ R R) (K : Matrix n n R) (v : n → R)
    (hs : K.IsSymm) (hv : K.mulVec v = 0) :
    v ⬝ᵥ (K.map D).mulVec v = 0 := by
  have h := graph_deriv_mulVec D K v
  have he : (K.map D).mulVec v + K.mulVec (fun j => D (v j)) = 0 := by
    funext j
    have hj := congrFun h.symm j
    simpa only [hv, Pi.zero_apply, map_zero] using hj
  have hl : v ᵥ* K = 0 := by rw [← hs, Matrix.vecMul_transpose, hv]
  have hg := congrArg (fun w => v ⬝ᵥ w) he
  simpa only [dotProduct_add, Matrix.dotProduct_mulVec v K, hl, zero_dotProduct,
    add_zero, dotProduct_zero] using hg

theorem graph_scalar_pair {R n : Type} [CommRing R] [Fintype n]
    (a : R) (B : Matrix n n R) (v w : n → R) :
    w ⬝ᵥ (a • B).mulVec v = a * (w ⬝ᵥ B.mulVec v) := by
  rw [graph_smul_mv, dotProduct_smul, smul_eq_mul]

theorem graph_rayleigh_identity {R n : Type} [CommRing R] [Algebra ℝ R] [Fintype n]
    (D : Derivation ℝ R R) (a b : R) (B Z E : Matrix n n R) (v : n → R)
    (hB : ∀ j k, D (B j k) = E j k) (hZ : ∀ j k, D (Z j k) = 0)
    (hs : (a • B - b • Z).IsSymm) (hv : (a • B - b • Z).mulVec v = 0) :
    (a * D b - b * D a) * (v ⬝ᵥ Z.mulVec v) = a^2 * (v ⬝ᵥ E.mulVec v) := by
  have hd : (a • B - b • Z).map D = D a • B + a • E - D b • Z := by
    ext j k
    change D (a * B j k - b * Z j k) =
      D a * B j k + a * E j k - D b * Z j k
    rw [map_sub, Derivation.leibniz, Derivation.leibniz, hB, hZ]
    simp only [smul_eq_mul]
    ring
  have h₁ := graph_deriv_null D _ v hs hv
  rw [hd, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
    graph_scalar_pair, graph_scalar_pair, graph_scalar_pair] at h₁
  have h₂ := congrArg (fun w => v ⬝ᵥ w) hv
  simp only [Matrix.sub_mulVec, dotProduct_sub, graph_scalar_pair, dotProduct_zero] at h₂
  linear_combination -(a * h₁) + D a * h₂

theorem graph_psd_gram_lift {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
    (f : ℝ →+* R) (A : Matrix n n ℝ) (hA : A.PosSemidef) :
    ∃ T : Matrix n n R, f.mapMatrix A = T.transpose * T := by
  obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr hA)
  change A = T.conjTranspose * T at hT
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hT
  refine ⟨f.mapMatrix T, ?_⟩
  rw [hT, map_mul]
  rfl

theorem graph_gram_dot {R n : Type} [CommRing R] [Fintype n]
    (T : Matrix n n R) (v w : n → R) :
    w ⬝ᵥ (T.transpose * T).mulVec v = T.mulVec w ⬝ᵥ T.mulVec v := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem graph_poly_sq_faithful {I n : Type} [Fintype n] (g : n → MvPolynomial I ℝ)
    (h : g ⬝ᵥ g = 0) : g = 0 := by
  classical
  change ∑ j, g j * g j = 0 at h
  funext j
  apply MvPolynomial.funext
  intro x
  change MvPolynomial.eval x (g j) = MvPolynomial.eval x 0
  rw [map_zero]
  have hh := congrArg (MvPolynomial.eval x) h
  simp only [map_sum, map_mul, map_zero] at hh
  have hle : MvPolynomial.eval x (g j) * MvPolynomial.eval x (g j) ≤
      ∑ k, MvPolynomial.eval x (g k) * MvPolynomial.eval x (g k) :=
    Finset.single_le_sum (fun k _ => mul_self_nonneg (MvPolynomial.eval x (g k)))
      (Finset.mem_univ j)
  rw [hh] at hle
  exact (mul_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))).elim id id

theorem graph_common_weight {I n : Type} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℝ) (hz : Z.PosSemidef) (v : n → MvPolynomial I ℝ)
    (hn : ((MvPolynomial.C : ℝ →+* MvPolynomial I ℝ).mapMatrix Z).mulVec v ≠ 0) :
    ∃ g : n → MvPolynomial I ℝ, g ⬝ᵥ g ≠ 0 ∧
      g ⬝ᵥ g = v ⬝ᵥ ((MvPolynomial.C : ℝ →+* MvPolynomial I ℝ).mapMatrix Z).mulVec v := by
  obtain ⟨T, hT⟩ := graph_psd_gram_lift (MvPolynomial.C : ℝ →+* MvPolynomial I ℝ) Z hz
  refine ⟨T.mulVec v, ?_, by rw [hT, graph_gram_dot]⟩
  intro h
  apply hn
  rw [hT, ← Matrix.mulVec_mulVec, graph_poly_sq_faithful _ h, Matrix.mulVec_zero]

theorem graph_partial_base {I n : Type} [Fintype I] (A : I → Matrix n n ℝ) (i : I) (j k : n) :
    MvPolynomial.pderiv i (graphBase A j k) = MvPolynomial.C (A i j k) := by
  classical
  unfold graphBase
  rw [map_sum, Finset.sum_eq_single i]
  · simp [Derivation.leibniz, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_C]
  · intro l _ hl
    simp [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
      Pi.single_apply, hl, Ne.symm hl]
  · simp

theorem graph_mix {R I : Type} [CommRing R] [Fintype I] (d z w : R) (u l e : I → R)
    (h : ∀ i, l i * w = d * e i) :
    ((∑ i, u i * l i) + z*d) * w = d * ((∑ i, u i * e i) + z*w) := by
  rw [add_mul, Finset.sum_mul, mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, h]
    ring
  · ring

theorem graph_patch_common_supportSOS {I n : Type} [Fintype I] [Fintype n] [DecidableEq n]
    (A : I → Matrix n n ℝ) (Z : Matrix n n ℝ) (a b : MvPolynomial I ℝ)
    (hA : ∀ i, (A i).IsSymm) (hZ : Z.IsSymm) (hz : Z.PosSemidef)
    (s : I → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (ha : ∀ x ∈ Set.univ.pi s, MvPolynomial.eval x a ≠ 0)
    (hd : ∀ x ∈ Set.univ.pi s,
      (graphAt A x - (MvPolynomial.eval x b / MvPolynomial.eval x a) • Z).det = 0)
    (x₀ : I → ℝ) (c : ℝ) (hi : (graphAt A x₀ + c • Z).det ≠ 0) :
    ∃ g : n → MvPolynomial I ℝ, g ⬝ᵥ g ≠ 0 ∧
      ∀ (u : I → ℝ) (z : ℝ), (graphAt A u + z • Z).PosSemidef →
        ∃ f : n → MvPolynomial I ℝ,
          ((∑ i, MvPolynomial.C (u i) * (a * MvPolynomial.pderiv i b -
            b * MvPolynomial.pderiv i a)) + MvPolynomial.C z * a^2) * (g ⬝ᵥ g) = f ⬝ᵥ f := by
  classical
  obtain ⟨v, hv, hn⟩ := graph_patch_kernel A Z a b s hs ha hd x₀ c hi
  obtain ⟨g, hg, hw⟩ := graph_common_weight Z hz v hn
  have hB : (graphBase A).IsSymm := by
    change (graphBase A).transpose = graphBase A
    ext j k
    change (∑ i, MvPolynomial.X i * MvPolynomial.C (A i k j)) =
      ∑ i, MvPolynomial.X i * MvPolynomial.C (A i j k)
    apply Finset.sum_congr rfl
    intro i _
    rw [show A i k j = A i j k from congrFun (congrFun (hA i) j) k]
  have hC : (graphConst (I := I) Z).IsSymm := by
    change (graphConst (I := I) Z).transpose = graphConst Z
    ext j k
    change MvPolynomial.C (σ := I) (Z k j) = MvPolynomial.C (Z j k)
    rw [show Z k j = Z j k from congrFun (congrFun hZ j) k]
  have hp (i : I) : (a * MvPolynomial.pderiv i b - b * MvPolynomial.pderiv i a) *
      (g ⬝ᵥ g) = a^2 * (v ⬝ᵥ (graphConst (A i)).mulVec v) := by
    rw [hw]
    exact graph_rayleigh_identity (MvPolynomial.pderiv i) a b (graphBase A) (graphConst Z)
      (graphConst (A i)) v (graph_partial_base A i) (fun _ _ => MvPolynomial.pderiv_C)
      ((hB.smul a).sub (hC.smul b)) hv
  refine ⟨g, hg, ?_⟩
  intro u z hQ
  obtain ⟨T, hT⟩ := graph_psd_gram_lift (MvPolynomial.C : ℝ →+* MvPolynomial I ℝ)
    (graphAt A u + z • Z) hQ
  have hm : graphConst (I := I) (graphAt A u + z • Z) =
      (∑ i, MvPolynomial.C (u i) • graphConst (I := I) (A i)) +
        MvPolynomial.C z • graphConst Z := by
    ext j k
    simp [graphConst, graphAt, RingHom.mapMatrix_apply, Matrix.sum_apply]
  have hq : v ⬝ᵥ (graphConst (graphAt A u + z • Z)).mulVec v =
      (∑ i, MvPolynomial.C (u i) * (v ⬝ᵥ (graphConst (A i)).mulVec v)) +
        MvPolynomial.C z * (v ⬝ᵥ (graphConst Z).mulVec v) := by
    rw [hm, Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
    simp only [graph_scalar_pair]
  refine ⟨fun j => a * T.mulVec v j, ?_⟩
  calc
    _ = a^2 * ((∑ i, MvPolynomial.C (u i) * (v ⬝ᵥ (graphConst (A i)).mulVec v)) +
          MvPolynomial.C z * (g ⬝ᵥ g)) :=
      graph_mix _ _ _ _ _ _ hp
    _ = a^2 * (v ⬝ᵥ (graphConst (graphAt A u + z • Z)).mulVec v) := by rw [hq, hw]
    _ = _ := by
      change a^2 * (v ⬝ᵥ ((MvPolynomial.C : ℝ →+* MvPolynomial I ℝ).mapMatrix
        (graphAt A u + z • Z)).mulVec v) = _
      rw [hT, graph_gram_dot]
      change a^2 * (∑ j, T.mulVec v j * T.mulVec v j) =
        ∑ j, (a * T.mulVec v j) * (a * T.mulVec v j)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
```
