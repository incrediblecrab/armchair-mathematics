```lean
open ContDiff Set InnerProductSpace
open scoped Laplacian RealInnerProductSpace BigOperators

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

private theorem energy_diff_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : V₃ → F) (hg : ContDiff ℝ ∞ g) : Differentiable ℝ (fderiv ℝ g) := by
  have h₂ : ContDiff ℝ (1 + 1) g := hg.of_le (by norm_num)
  have h₁ : ContDiff ℝ 1 (fderiv ℝ g) := by
    first
    | exact hg.fderiv_right (by norm_num)
    | exact (contDiff_succ_iff_fderiv.mp h₂).2.2
    | exact (contDiff_succ_iff_fderiv.mp h₂).2
    | have h := (contDiff_succ_iff_fderiv (by simp)).mp h₂
      tauto
    | exact ((contDiff_infty_iff_fderiv.mp hg).2).of_le (by norm_num)
    | exact?
  exact h₁.differentiable (by norm_num)

private theorem energy_diag_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : V₃ → F) (hg : ContDiff ℝ ∞ g) (x e : V₃) :
    iteratedFDeriv ℝ 2 g x (fun _ => e) =
      fderiv ℝ (fun y => fderiv ℝ g y e) x e := by
  let L : (V₃ →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F e
  have hL : HasFDerivAt (fun y => fderiv ℝ g y e)
      (L.comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    L.hasFDerivAt.comp x (energy_diff_fderiv g hg x).hasFDerivAt
  rw [hL.fderiv]
  change iteratedFDeriv ℝ 2 g x (fun _ => e) = fderiv ℝ (fderiv ℝ g) x e e
  first | rw [iteratedFDeriv_two_apply] | rfl | exact?

theorem relative_energy_hessian_diagonal
    (d : V₃ → V₃) (hd : ContDiff ℝ ∞ d) (x e : V₃) :
    iteratedFDeriv ℝ 2 (fun y => ⟪d y, d y⟫_ℝ) x (fun _ => e) =
      2 * ⟪iteratedFDeriv ℝ 2 d x (fun _ => e), d x⟫_ℝ +
        2 * ‖fderiv ℝ d x e‖ ^ 2 := by
  let k : V₃ → ℝ := fun y => ⟪d y, d y⟫_ℝ
  let A : V₃ → V₃ := fun y => fderiv ℝ d y e
  have hk : ContDiff ℝ ∞ k := hd.inner ℝ hd
  have hd' := hd.differentiable (by norm_num)
  have hA : DifferentiableAt ℝ A x :=
    (energy_diff_fderiv d hd x).clm_apply differentiableAt_const
  have hfirst (y : V₃) :
      fderiv ℝ k y e = ⟪A y, d y⟫_ℝ + ⟪A y, d y⟫_ℝ := by
    change fderiv ℝ (fun z => ⟪d z, d z⟫_ℝ) y e = _
    rw [((hd' y).hasFDerivAt.inner ℝ (hd' y).hasFDerivAt).fderiv]
    change ⟪d y, A y⟫_ℝ + ⟪A y, d y⟫_ℝ = _
    rw [real_inner_comm (d y) (A y)]
  have hi := hA.hasFDerivAt.inner ℝ (hd' x).hasFDerivAt
  have hdouble : HasFDerivAt
      (fun y => ⟪A y, d y⟫_ℝ + ⟪A y, d y⟫_ℝ) _ x := hi.add hi
  change iteratedFDeriv ℝ 2 k x (fun _ => e) = _
  rw [energy_diag_eq k hk, energy_diag_eq d hd, funext hfirst, hdouble.fderiv]
  change (⟪A x, A x⟫_ℝ + ⟪fderiv ℝ A x e, d x⟫_ℝ) +
      (⟪A x, A x⟫_ℝ + ⟪fderiv ℝ A x e, d x⟫_ℝ) =
    2 * ⟪fderiv ℝ A x e, d x⟫_ℝ + 2 * ‖A x‖ ^ 2
  rw [real_inner_self_eq_norm_sq]
  ring

set_option maxHeartbeats 4000000 in
theorem laplacian_relative_energy_density
    (d : V₃ → V₃) (hd : ContDiff ℝ ∞ d)
    (b : OrthonormalBasis (Fin 3) ℝ V₃) (x : V₃) :
    Δ (fun y => ⟪d y, d y⟫_ℝ) x =
      2 * ⟪Δ d x, d x⟫_ℝ + 2 * ∑ i, ‖fderiv ℝ d x (b i)‖ ^ 2 := by
  classical
  have tuple_eq (e : V₃) : (![e, e] : Fin 2 → V₃) = (fun _ => e) := by
    funext j
    fin_cases j <;> rfl
  have lap {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [CompleteSpace F] (g : V₃ → F) (hg : ContDiff ℝ ∞ g) :
      Δ g x = ∑ i, iteratedFDeriv ℝ 2 g x (fun _ => b i) := by
    have hg₂ : ContDiff ℝ 2 g := hg.of_le (by norm_num)
    have hx₂ : ContDiffAt ℝ 2 g x := hg₂.contDiffAt
    first
    | rw [laplacian_eq_iteratedFDeriv_orthonormalBasis b]
    | rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
    | rw [laplacian_eq_iteratedFDeriv_orthonormalBasis b g]
    | rw [laplacian_eq_sum_orthonormalBasis b]
    | rw [laplacian_eq_sum_orthonormalBasis g b]
    | rw [laplacian_eq_sum b]
    | rw [laplacian_eq_sum g b]
    | rw [b.laplacian_eq_sum]
    | have h : Δ g = ∑ i, (fun y => iteratedFDeriv ℝ 2 g y ![b i, b i]) := by exact?
      simpa only [Finset.sum_apply, tuple_eq] using congrFun h x
    | have h : Δ g = fun y => ∑ i, iteratedFDeriv ℝ 2 g y ![b i, b i] := by exact?
      simpa only [tuple_eq] using congrFun h x
    | have h : Δ g = ∑ i, (fun y => iteratedFDeriv ℝ 2 g y (fun _ => b i)) := by exact?
      simpa only [Finset.sum_apply] using congrFun h x
    | have h : Δ g = fun y => ∑ i, iteratedFDeriv ℝ 2 g y (fun _ => b i) := by exact?
      exact congrFun h x
    | have h : Δ g x = ∑ i, fderiv ℝ (fun y => fderiv ℝ g y (b i)) x (b i) := by
        exact?
      simpa only [energy_diag_eq g hg] using h
    | have h : Δ g x = ∑ i, fderiv ℝ (fderiv ℝ g) x (b i) (b i) := by exact?
      simpa only [iteratedFDeriv_two_apply] using h
    | unfold laplacian
      first
      | simp [canonicalCovariantTensor_eq_sum b, tuple_eq]
      | exact?
    all_goals simp only [Finset.sum_apply, tuple_eq]
    all_goals apply Finset.sum_congr rfl
    all_goals intro i _
    all_goals first | rfl | (congr 1; funext j; fin_cases j <;> rfl)
  let k : V₃ → ℝ := fun y => ⟪d y, d y⟫_ℝ
  have hk : ContDiff ℝ ∞ k := hd.inner ℝ hd
  have hsum (s : Finset (Fin 3)) :
      ∑ i ∈ s, iteratedFDeriv ℝ 2 k x (fun _ => b i) =
        2 * ⟪∑ i ∈ s, iteratedFDeriv ℝ 2 d x (fun _ => b i), d x⟫_ℝ +
          2 * ∑ i ∈ s, ‖fderiv ℝ d x (b i)‖ ^ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, inner_add_left]
      have h := relative_energy_hessian_diagonal d hd x (b i)
      change iteratedFDeriv ℝ 2 k x (fun _ => b i) = _ at h
      rw [h, ih]
      ring
  change Δ k x = _
  rw [lap k hk, lap d hd]
  exact hsum Finset.univ
```
