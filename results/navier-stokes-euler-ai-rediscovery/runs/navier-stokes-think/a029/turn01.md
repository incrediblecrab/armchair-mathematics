```lean
open ContDiff Set Filter InnerProductSpace
open scoped Laplacian RealInnerProductSpace

private abbrev MatV := EuclideanSpace ℝ (Fin 3)

private theorem mat_interior {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : MatV × ℝ → B} (h : ContDiffOn ℝ ∞ F (univ ×ˢ Ici 0))
    {s : ℝ} (hs : 0 < s) (y : MatV) : ContDiffAt ℝ ∞ F (y, s) := by
  apply h.contDiffAt
  exact prod_mem_nhds (by simp) (Ici_mem_nhds hs)

private theorem mat_spatial {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : MatV × ℝ → B) {y : MatV} {s : ℝ}
    (h : DifferentiableAt ℝ F (y, s)) (d : MatV) :
    fderiv ℝ (fun w => F (w, s)) y d = fderiv ℝ F (y, s) (d, 0) := by
  have hi : HasFDerivAt (fun w : MatV => w) (ContinuousLinearMap.id ℝ MatV) y :=
    hasFDerivAt_id _
  have hc : HasFDerivAt (fun _ : MatV => s) (0 : MatV →L[ℝ] ℝ) y :=
    hasFDerivAt_const _ _
  have hj : HasFDerivAt (fun w : MatV => (w, s))
      ((ContinuousLinearMap.id ℝ MatV).prod (0 : MatV →L[ℝ] ℝ)) y := by
    first | exact hi.prodMk hc | exact hi.prod hc
  exact congrArg (fun L : MatV →L[ℝ] B => L d) (h.hasFDerivAt.comp y hj).fderiv

private theorem mat_diffD {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : MatV × ℝ → B} {z : MatV × ℝ} (h : ContDiffAt ℝ ∞ F z) :
    DifferentiableAt ℝ (fderiv ℝ F) z := by
  have h' : ContDiffAt ℝ 1 (fderiv ℝ F) z := by
    first
    | exact h.fderiv_right (by norm_num)
    | exact h.fderiv (by norm_num)
    | fun_prop (disch := norm_num)
  exact h'.differentiableAt (by norm_num)

private theorem mat_symm {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] {F : MatV × ℝ → B} {z : MatV × ℝ}
    (h : ContDiffAt ℝ ∞ F z) (k l : MatV × ℝ) :
    fderiv ℝ (fderiv ℝ F) z k l = fderiv ℝ (fderiv ℝ F) z l k := by
  have hh : IsSymmSndFDerivAt ℝ F z := by
    first
    | exact h.isSymmSndFDerivAt (by norm_num)
    | exact h.isSymmSndFDerivAt
    | exact?
  first | exact hh k l | exact hh.eq k l

private theorem mat_prod {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {a : ℝ → A} {b : ℝ → B} {da : A} {db : B} {s : ℝ}
    (ha : HasDerivAt a da s) (hb : HasDerivAt b db s) :
    HasDerivAt (fun r => (a r, b r)) (da, db) s := by
  first | exact ha.prodMk hb | exact ha.prod hb

private theorem mat_chain {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : A → B} {L : A →L[ℝ] B} {z : A} {c : ℝ → A} {d : A} {s : ℝ}
    (h : HasFDerivAt F L z) (hc : HasDerivAt c d s) (hb : c s = z) :
    HasDerivAt (fun r => F (c r)) (L d) s := by
  subst z
  exact h.comp_hasDerivAt s hc

private theorem mat_apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {L : ℝ → A →L[ℝ] B} {L' : A →L[ℝ] B} {w : ℝ → A} {w' : A} {s : ℝ}
    (hL : HasDerivAt L L' s) (hw : HasDerivAt w w' s) :
    HasDerivAt (fun r => L r (w r)) (L' (w s) + L s w') s := by
  first
  | simpa only [add_comm] using hL.clm_apply hw
  | simpa [add_comm] using (hL.hasFDerivAt.clm_apply hw.hasFDerivAt).hasDerivAt

private noncomputable abbrev matTest (e : MatV) : MatV →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ MatV e

private theorem matTest_gradient (g : MatV → ℝ) (e y : MatV) :
    matTest e (gradient g y) = fderiv ℝ g y e := by
  change ⟪e, gradient g y⟫_ℝ = _
  rw [real_inner_comm]
  change (InnerProductSpace.toDual ℝ MatV
    ((InnerProductSpace.toDual ℝ MatV).symm (fderiv ℝ g y))) e = _
  simp

/-- The derivative of an oriented vorticity component along a material trajectory.
Only the viscous term, the force, and the square of the velocity gradient enter. -/
theorem NSGlobalSol.material_vorticity_pair {ν : ℝ} {u₀ : MatV → MatV}
    {f v : MatV → ℝ → MatV} {p : MatV → ℝ → ℝ}
    (h : NSGlobalSol ν u₀ f v p) {t : ℝ} (ht : 0 < t)
    (X : ℝ → MatV) (hX : HasDerivAt X (v (X t) t) t) (a b : MatV) :
    let L := fderiv ℝ (v · t) (X t)
    let G := fun y => ν • Δ (v · t) y + f y t
    let dG := fun (d e : MatV) =>
      deriv (fun r : ℝ => ⟪e, G (X t + r • d)⟫_ℝ) 0
    HasDerivAt (fun r =>
      ⟪b, fderiv ℝ (v · r) (X r) a⟫_ℝ - ⟪a, fderiv ℝ (v · r) (X r) b⟫_ℝ)
      (dG a b - dG b a + ⟪a, L (L b)⟫_ℝ - ⟪b, L (L a)⟫_ℝ) t := by
  let x := X t
  let z := (x, t)
  let u := v x t
  let F : MatV × ℝ → MatV := ↿v
  let Q : MatV × ℝ → ℝ := ↿p
  let D := fderiv ℝ F
  let J := fderiv ℝ Q
  let H := fderiv ℝ D z
  let K := fderiv ℝ J z
  let L := fderiv ℝ (v · t) x
  let G := fun y => ν • Δ (v · t) y + f y t
  let dg := fun (d e : MatV) => deriv (fun r : ℝ => matTest e (G (x + r • d))) 0
  have regF {s : ℝ} (hs : 0 < s) (y : MatV) : ContDiffAt ℝ ∞ F (y, s) :=
    mat_interior (F := F) h.velocity_smooth hs y
  have regQ (y : MatV) : ContDiffAt ℝ ∞ Q (y, t) :=
    mat_interior (F := Q) h.pressure_smooth ht y
  have space {s : ℝ} (hs : 0 < s) (y d : MatV) :
      fderiv ℝ (v · s) y d = D (y, s) (d, 0) :=
    mat_spatial F ((regF hs y).differentiableAt (by norm_num)) d
  have time (y : MatV) : derivWithin (v y) (Ici 0) t = D (y, t) (0, 1) := by
    have hc : HasDerivAt (fun r : ℝ => (y, r)) (0, 1) t :=
      mat_prod (hasDerivAt_const _ _) (hasDerivAt_id _)
    have hv : HasDerivAt (v y) (D (y, t) (0, 1)) t :=
      mat_chain ((regF ht y).differentiableAt (by norm_num)).hasFDerivAt hc rfl
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
    exact hv.deriv
  have split (e y : MatV) :
      matTest e (G y) = matTest e (D (y, t) (v y t, 1)) + J (y, t) (e, 0) := by
    have hm : G y = D (y, t) (v y t, 1) + gradient (p · t) y := by
      calc
        G y = (ν • Δ (v · t) y - gradient (p · t) y + f y t) +
            gradient (p · t) y := by dsimp only [G]; abel
        _ = _ := by
          rw [← h.equation y t ht.le, time y, space ht y (v y t), ← map_add]
          change D (y, t) (0 + v y t, (1 : ℝ) + 0) + _ = _
          simp only [zero_add, add_zero]
    rw [hm, map_add, matTest_gradient]
    exact congrArg (fun w => matTest e (D (y, t) (v y t, 1)) + w)
      (mat_spatial Q ((regQ y).differentiableAt (by norm_num)) e)
  have hF : HasFDerivAt F (D z) z :=
    ((regF ht x).differentiableAt (by norm_num)).hasFDerivAt
  have hD : HasFDerivAt D H z := (mat_diffD (regF ht x)).hasFDerivAt
  have hJ : HasFDerivAt J K z := (mat_diffD (regQ x)).hasFDerivAt
  have line_calc (d e : MatV) :
      dg d e = matTest e (H (d, 0) (u, 1)) + matTest e (L (L d)) +
        K (d, 0) (e, 0) := by
    let l := fun r : ℝ => x + r • d
    have h0 : l 0 = x := by simp [l]
    have hl : HasDerivAt l d 0 := by
      have hd : HasDerivAt (fun r : ℝ => r • d) d 0 := by
        first
        | simpa using (hasDerivAt_id (0 : ℝ)).smul_const d
        | simpa using (hasDerivAt_id (0 : ℝ)).smul (hasDerivAt_const (0 : ℝ) d)
      simpa [l] using (hasDerivAt_const (0 : ℝ) x).add hd
    have hc : HasDerivAt (fun r => (l r, t)) (d, 0) 0 :=
      mat_prod hl (hasDerivAt_const _ _)
    have hb : (l 0, t) = z := by simp [h0, z]
    have hv : HasDerivAt (fun r => v (l r) t) (L d) 0 := by
      rw [show L d = D z (d, 0) from space ht x d]
      exact mat_chain hF hc hb
    have hdv : HasDerivAt (fun r => (v (l r) t, (1 : ℝ))) (L d, 0) 0 :=
      mat_prod hv (hasDerivAt_const _ _)
    have hM := mat_apply (mat_chain hD hc hb) hdv
    have hP := mat_apply (mat_chain hJ hc hb)
      (show HasDerivAt (fun _ : ℝ => (e, (0 : ℝ))) 0 (0 : ℝ) from hasDerivAt_const _ _)
    have hsum := ((matTest e).hasFDerivAt.comp_hasDerivAt 0 hM).add hP
    have heq : (fun r : ℝ => matTest e (G (l r))) =
        fun r : ℝ => matTest e (D (l r, t) (v (l r) t, 1)) + J (l r, t) (e, 0) :=
      funext fun r => split e (l r)
    have hdg : dg d e =
        matTest e (H (d, 0) (v (l 0) t, 1) + D (l 0, t) (L d, 0)) +
          (K (d, 0) (e, 0) + J (l 0, t) 0) := by
      change deriv (fun r : ℝ => matTest e (G (l r))) 0 = _
      rw [heq]
      exact hsum.deriv
    simpa only [h0, map_add, map_zero, add_zero,
      show L (L d) = D (x, t) (L d, 0) from space ht x (L d)] using hdg
  have hpath : HasDerivAt (fun r => (X r, r)) (u, 1) t :=
    mat_prod hX (hasDerivAt_id _)
  have obs (d e : MatV) :
      HasDerivAt (fun r => matTest e (fderiv ℝ (v · r) (X r) d))
        (matTest e (H (u, 1) (d, 0))) t := by
    have hd := mat_apply (mat_chain hD hpath rfl)
      (show HasDerivAt (fun _ : ℝ => (d, (0 : ℝ))) 0 t from hasDerivAt_const _ _)
    have hh : HasDerivAt (fun r => matTest e (D (X r, r) (d, 0)))
        (matTest e (H (u, 1) (d, 0))) t := by
      simpa only [map_zero, add_zero] using (matTest e).hasFDerivAt.comp_hasDerivAt t hd
    apply hh.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with r hr
    rw [space hr (X r) d]
  have hsH (d : MatV) : H (u, 1) (d, 0) = H (d, 0) (u, 1) :=
    mat_symm (regF ht x) _ _
  have hsK : K (a, 0) (b, 0) = K (b, 0) (a, 0) := mat_symm (regQ x) _ _
  have rate : dg a b - dg b a + matTest a (L (L b)) - matTest b (L (L a)) =
      matTest b (H (u, 1) (a, 0)) - matTest a (H (u, 1) (b, 0)) := by
    rw [line_calc a b, line_calc b a, hsH a, hsH b, hsK]
    ring
  change HasDerivAt _ (dg a b - dg b a + matTest a (L (L b)) - matTest b (L (L a))) t
  rw [rate]
  exact (obs a b).sub (obs b a)
```
