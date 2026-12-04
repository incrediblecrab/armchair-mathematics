```lean
open ContDiff Set InnerProductSpace
open scoped RealInnerProductSpace Laplacian

section

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

theorem NSGlobalSol.skew_acceleration_transport
    {nu : ℝ} {u₀ : V₃ → V₃} {f v : V₃ → ℝ → V₃} {p : V₃ → ℝ → ℝ}
    (sol : NSGlobalSol nu u₀ f v p) (x : V₃) {t : ℝ} (ht : 0 ≤ t)
    (a b : V₃) :
    let U := fun y => v y t
    let L := fderiv ℝ U x
    let A := fun y => derivWithin (v y) (Ici 0) t - nu • Δ U y - f y t
    let W := fun y => ⟪b, fderiv ℝ U y a⟫_ℝ - ⟪a, fderiv ℝ U y b⟫_ℝ
    fderiv ℝ (fun y => ⟪b, A y⟫_ℝ) x a -
        fderiv ℝ (fun y => ⟪a, A y⟫_ℝ) x b + fderiv ℝ W x (U x) =
      ⟪a, L (L b)⟫_ℝ - ⟪b, L (L a)⟫_ℝ := by
  classical
  let U : V₃ → V₃ := fun y => v y t
  let q : V₃ → ℝ := fun y => p y t
  let L := fderiv ℝ U x
  let S := fderiv ℝ (fderiv ℝ U) x
  let H := fderiv ℝ (fderiv ℝ q) x
  let B (c : V₃) : V₃ →L[ℝ] ℝ := InnerProductSpace.toDual ℝ V₃ c
  let A := fun y => derivWithin (v y) (Ici 0) t - nu • Δ U y - f y t
  let W := fun y => B b (fderiv ℝ U y a) - B a (fderiv ℝ U y b)
  change fderiv ℝ (fun y => B b (A y)) x a -
      fderiv ℝ (fun y => B a (A y)) x b + fderiv ℝ W x (U x) =
    B a (L (L b)) - B b (L (L a))

  have hm : MapsTo (fun y : V₃ => (y, t)) univ (univ ×ˢ Ici 0) :=
    fun y _ => ⟨mem_univ y, ht⟩
  have hi : ContDiffOn ℝ ∞ (fun y : V₃ => (y, t)) univ := by fun_prop
  have hU : ContDiff ℝ ∞ U := contDiffOn_univ.mp (sol.velocity_smooth.comp hi hm)
  have hq : ContDiff ℝ ∞ q := contDiffOn_univ.mp (sol.pressure_smooth.comp hi hm)

  have diffD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : V₃ → F} (hg : ContDiff ℝ ∞ g) :
      DifferentiableAt ℝ (fderiv ℝ g) x := by
    have h₁ : ContDiff ℝ 1 (fderiv ℝ g) := by
      first
      | exact hg.fderiv_right (by decide)
      | exact hg.contDiff_fderiv (by decide)
      | fun_prop (disch := norm_num)
    exact h₁.differentiable (by decide) x

  have symmD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : V₃ → F} (hg : ContDiff ℝ ∞ g) (c d : V₃) :
      fderiv ℝ (fderiv ℝ g) x c d = fderiv ℝ (fderiv ℝ g) x d c := by
    have h₂ : ContDiffAt ℝ 2 g x := (hg.of_le (by decide)).contDiffAt
    have hs : IsSymmSndFDerivAt ℝ g x := by
      apply h₂.isSymmSndFDerivAt
      first
      | solve_by_elim
      | solve | simp
      | solve | simp [minSmoothness]
      | unfold minSmoothness
        split_ifs <;> first | assumption | infer_instance | decide | norm_num
    exact hs c d

  have hL : HasFDerivAt U L x := (hU.differentiable (by decide) x).hasFDerivAt
  have hS : HasFDerivAt (fderiv ℝ U) S x := (diffD hU).hasFDerivAt
  have hH : HasFDerivAt (fderiv ℝ q) H x := (diffD hq).hasFDerivAt
  have hcst (c : V₃) :
      HasFDerivAt (fun _ : V₃ => c) (0 : V₃ →L[ℝ] V₃) x :=
    hasFDerivAt_const _ _

  have hA (y : V₃) : A y = -gradient q y - fderiv ℝ U y (U y) := by
    have he := sol.equation y t ht
    change derivWithin (v y) (Ici 0) t + fderiv ℝ U y (U y) =
      nu • Δ U y - gradient q y + f y t at he
    calc
      A y = (derivWithin (v y) (Ici 0) t + fderiv ℝ U y (U y)) -
          nu • Δ U y - f y t - fderiv ℝ U y (U y) := by dsimp only [A]; abel
      _ = _ := by rw [he]; abel

  have hgrad (c y : V₃) : B c (gradient q y) = fderiv ℝ q y c := by
    change ⟪c, gradient q y⟫_ℝ = _
    rw [real_inner_comm]
    exact congrArg (fun l : V₃ →L[ℝ] ℝ => l c)
      ((InnerProductSpace.toDual ℝ V₃).apply_symm_apply (fderiv ℝ q y))

  have hwork (c d : V₃) :
      fderiv ℝ (fun y => B c (A y)) x d =
        -H d c - B c (L (L d) + S d (U x)) := by
    have heq : (fun y => B c (A y)) =
        fun y => -(fderiv ℝ q y c) - B c (fderiv ℝ U y (U y)) := by
      funext y
      rw [hA, map_sub, map_neg, hgrad]
    have hp := hH.clm_apply (hcst c)
    have hv := (B c).hasFDerivAt.comp x (hS.clm_apply hL)
    have e := congrArg (fun D : V₃ →L[ℝ] ℝ => D d) (hp.neg.sub hv).fderiv
    rw [heq]
    change fderiv ℝ (fun y => -(fderiv ℝ q y c) - B c (fderiv ℝ U y (U y))) x d =
      -(fderiv ℝ q x (0 : V₃) + H d c) - B c (L (L d) + S d (U x)) at e
    simpa only [map_zero, zero_add] using e

  have htransport (d : V₃) :
      fderiv ℝ W x d = B b (S d a) - B a (S d b) := by
    have ha := (B b).hasFDerivAt.comp x (hS.clm_apply (hcst a))
    have hb := (B a).hasFDerivAt.comp x (hS.clm_apply (hcst b))
    have e := congrArg (fun D : V₃ →L[ℝ] ℝ => D d) (ha.sub hb).fderiv
    change fderiv ℝ W x d =
      B b (L (0 : V₃) + S d a) - B a (L (0 : V₃) + S d b) at e
    simpa only [map_zero, zero_add] using e

  have hqab : H a b = H b a := symmD hq a b
  have hUa : S (U x) a = S a (U x) := symmD hU (U x) a
  have hUb : S (U x) b = S b (U x) := symmD hU (U x) b
  rw [hwork b a, hwork a b, htransport, hqab, hUa, hUb]
  simp only [map_add]
  ring

end
```
