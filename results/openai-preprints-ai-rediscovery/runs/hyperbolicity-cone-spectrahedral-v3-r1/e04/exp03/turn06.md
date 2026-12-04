```lean
open Matrix
open scoped BigOperators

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

noncomputable def graphDir {I : Type} [Fintype I] (u : I → ℝ) :
    Derivation ℝ (MvPolynomial I ℝ) (MvPolynomial I ℝ) :=
  ∑ i, MvPolynomial.C (u i) • MvPolynomial.pderiv i

theorem graphDir_X {I : Type} [Fintype I] (u : I → ℝ) (i : I) :
    graphDir u (MvPolynomial.X i) = MvPolynomial.C (u i) := by
  classical
  simp [graphDir, MvPolynomial.pderiv_X, Pi.single_apply]

theorem graphDir_C {I : Type} [Fintype I] (u : I → ℝ) (r : ℝ) :
    graphDir u (MvPolynomial.C r) = 0 := by
  classical
  simp [graphDir, MvPolynomial.pderiv_C]

theorem graphDir_base {I n : Type} [Fintype I] (u : I → ℝ) (A : I → Matrix n n ℝ)
    (j k : n) :
    graphDir u (graphBase A j k) = MvPolynomial.C (graphAt A u j k) := by
  simp only [graphBase, graphAt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    Derivation.leibniz, graphDir_C, graphDir_X, smul_zero, zero_add, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]
```
