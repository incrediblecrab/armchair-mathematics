```lean
open CircleCascade in
theorem EulerGlobalSol.det_eq_of_material_variation
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {x : ℝ → X} {J : ℝ → X →L[ℝ] X}
    (hcont : ∀ w, ContinuousOn (fun s => J s w) (Icc a b))
    (hvar : ∀ t ∈ Ioo a b, ∀ w : X, HasDerivAt (fun s => J s w)
      (fderiv ℝ (v · t) (x t) (J t w)) t) :
    LinearMap.det (J b).toLinearMap = LinearMap.det (J a).toLinearMap := by
  classical
  let e : OrthonormalBasis (Fin 3) ℝ X := EuclideanSpace.basisFun _ _
  let B := e.toBasis
  let q (i : Fin 3) : X →L[ℝ] ℝ :=
    ⟨B.coord i, (B.coord i).continuous_of_finiteDimensional⟩
  let A (t : ℝ) := fderiv ℝ (v · t) (x t)
  let N (t : ℝ) := LinearMap.toMatrix B B (A t).toLinearMap
  let M (t : ℝ) := LinearMap.toMatrix B B (J t).toLinearMap
  have entry (s : ℝ) (i j : Fin 3) : M s i j = q i (J s (B j)) := by
    simp only [M, LinearMap.toMatrix_apply] <;> rfl
  have mc (i j : Fin 3) : ContinuousOn (fun s => M s i j) (Icc a b) := by
    simp only [entry]
    exact (q i).continuous.comp_continuousOn (hcont (B j))
  have md (t : ℝ) (ht : t ∈ Ioo a b) (i j : Fin 3) :
      HasDerivAt (fun s => M s i j) ((N t * M t) i j) t := by
    have hm : (N t * M t) i j = q i (A t (J t (B j))) := by
      simp only [N, M, ← LinearMap.toMatrix_comp, LinearMap.toMatrix_apply] <;> rfl
    simp only [hm, entry]
    exact (q i).hasFDerivAt.comp_hasDerivAt t (hvar t ht (B j))
  let minor (s : ℝ) (i j : Fin 3) :=
    M s 1 i * M s 2 j - M s 1 j * M s 2 i
  let D (s : ℝ) :=
    M s 0 0 * minor s 1 2 - M s 0 1 * minor s 0 2 + M s 0 2 * minor s 0 1
  have det_eq (s : ℝ) : LinearMap.det (J s).toLinearMap = D s := by
    calc
      _ = (M s).det := by symm; apply LinearMap.det_toMatrix
      _ = D s := by rw [Matrix.det_fin_three] <;> dsimp only [D, minor] <;> ring
  have cm (i j : Fin 3) : ContinuousOn (fun s => minor s i j) (Icc a b) :=
    ((mc 1 i).mul (mc 2 j)).sub ((mc 1 j).mul (mc 2 i))
  have cD : ContinuousOn D (Icc a b) :=
    (((mc 0 0).mul (cm 1 2)).sub ((mc 0 1).mul (cm 0 2))).add
      ((mc 0 2).mul (cm 0 1))
  have hD (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt D 0 t := by
    have htr := hs.incompressible (x t) t (ha.trans ht.1.le)
    change LinearMap.trace ℝ X (A t).toLinearMap = 0 at htr
    have hmat : LinearMap.trace ℝ X (A t).toLinearMap = (N t).trace := by
      apply LinearMap.trace_eq_matrix_trace
    rw [hmat] at htr
    change (∑ i : Fin 3, N t i i) = 0 at htr
    have h22 : N t 2 2 = -(N t 0 0 + N t 1 1) := by
      first
      | rw [Fin.sum_univ_three] at htr
      | simp [Fin.sum_univ_succ] at htr
      linarith only [htr]
    have d := md t ht
    have dm (i j : Fin 3) :=
      ((d 1 i).mul (d 2 j)).sub ((d 1 j).mul (d 2 i))
    have dD := (((d 0 0).mul (dm 1 2)).sub ((d 0 1).mul (dm 0 2))).add
      ((d 0 2).mul (dm 0 1))
    convert dD using 1 <;> first
      | rfl
      | simp [Matrix.mul_apply, Fin.sum_univ_three, h22] <;> ring
      | simp [Matrix.mul_apply, Fin.sum_univ_succ, h22] <;> ring
  obtain ⟨s, hs', hsl⟩ := exists_deriv_eq_slope D hab cD
    (fun s hs' => (hD s hs').differentiableAt.differentiableWithinAt)
  rw [(hD s hs').deriv] at hsl
  have he := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hsl
  rw [det_eq b, det_eq a]
  linarith only [he]
```
