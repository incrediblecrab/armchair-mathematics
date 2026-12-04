```lean
namespace EulerJacobi

open Filter

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Z := X × ℝ

theorem material_line_pressure_jacobi
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x q : ℝ → X} {t : ℝ} (ht : 0 < t)
    (hx : HasDerivAt x (v (x t) t) t)
    (hq : HasDerivAt q (fderiv ℝ (v · t) (x t) (q t)) t) :
    HasDerivAt (fun s => fderiv ℝ (v · s) (x s) (q s))
      (-(fderiv ℝ (gradient (p · t)) (x t) (q t))) t := by
  let V : Z → X := fun z => v z.1 z.2
  let A := fderiv ℝ V
  let B : Z → Z := fun z => (V z, 1)
  let I : X →L[ℝ] Z := (ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)
  have sm (y : X) (s : ℝ) (h : 0 < s) : ContDiffAt ℝ ∞ V (y, s) := by
    have hn : univ ×ˢ Ici (0 : ℝ) ∈ nhds (y, s) :=
      prod_mem_nhds (by simp) (Ici_mem_nhds h)
    exact (hs.v_smooth _ (mem_of_mem_nhds hn)).contDiffAt hn
  have dV (y : X) (s : ℝ) (h : 0 < s) :
      HasFDerivAt V (A (y, s)) (y, s) :=
    ((sm y s h).differentiableAt (by simp)).hasFDerivAt
  have emb (y : X) (s : ℝ) : HasFDerivAt (fun k : X => (k, s)) I y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
  have space (y : X) (s : ℝ) (h : 0 < s) :
      fderiv ℝ (v · s) y = (A (y, s)).comp I := by
    let k : X → Z := fun j => (j, s)
    have hk : HasFDerivAt k I y := emb y s
    have hV : HasFDerivAt V (A (y, s)) (k y) := dV y s h
    have hc : HasFDerivAt (V ∘ k) ((A (y, s)).comp I) y := hV.comp y hk
    exact hc.fderiv
  have euler (y : X) : A (y, t) (B (y, t)) = -gradient (p · t) y := by
    have time : HasDerivAt (v y ·) (A (y, t) (0, 1)) t :=
      (dV y t ht).comp_hasDerivAt t ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
    have he := hs.equation y t ht.le
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht), time.deriv, space y t ht] at he
    calc
      A (y, t) (B (y, t)) = A (y, t) ((0, 1) + (v y t, 0)) := by simp [B, V]
      _ = A (y, t) (0, 1) + A (y, t) (v y t, 0) := map_add _ _ _
      _ = _ := he
  let z : Z := (x t, t)
  let w : Z := (q t, 0)
  let dw : X := A z w
  have h₂ : ContDiffAt ℝ 2 V z :=
    (sm (x t) t ht).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have h₁ : ContDiffAt ℝ 1 A z := by
    change ContDiffAt ℝ 1 (fderiv ℝ V) z
    first
    | exact h₂.fderiv_right (by norm_num)
    | exact h₂.fderiv_right (by decide)
    | exact?
  have dA : DifferentiableAt ℝ A z :=
    h₁.differentiableAt (by first | exact one_ne_zero | exact le_rfl | decide)
  have symm₂ : IsSymmSndFDerivAt ℝ V z := by
    first
    | exact h₂.isSymmSndFDerivAt (by norm_num)
    | exact h₂.isSymmSndFDerivAt (by decide)
    | exact h₂.isSymmSndFDerivAt
    | exact?
  have swap : fderiv ℝ A z (B z) w = fderiv ℝ A z w (B z) := symm₂ _ _
  have dB : HasFDerivAt B ((A z).prod (0 : Z →L[ℝ] ℝ)) z :=
    (dV (x t) t ht).prodMk (hasFDerivAt_const (1 : ℝ) z)
  have pressure : fderiv ℝ (gradient (p · t)) (x t) (q t) =
      -(fderiv ℝ A z w (B z) + A z (dw, 0)) := by
    have hg : gradient (p · t) = fun y => -(A (y, t) (B (y, t))) := by
      funext y
      rw [euler, neg_neg]
    have dK := (dA.hasFDerivAt.clm_apply dB).comp (x t) (emb (x t) t)
    have he := DFunLike.congr_fun dK.neg.fderiv (q t)
    rw [hg]
    first
    | exact he
    | rw [add_comm]; exact he
  have hz : HasDerivAt (fun s => (x s, s)) (B z) t :=
    hx.prodMk (hasDerivAt_id t)
  have hq' : HasDerivAt q dw t := by
    rw [space (x t) t ht] at hq
    exact hq
  have hw : HasDerivAt (fun s => (q s, (0 : ℝ))) (dw, 0) t :=
    hq'.prodMk (hasDerivAt_const t (0 : ℝ))
  have da : HasDerivAt (fun s => A (x s, s)) (fderiv ℝ A z (B z)) t := by
    let k : ℝ → Z := fun s => (x s, s)
    have hk : HasDerivAt k (B z) t := hz
    have hA : HasFDerivAt A (fderiv ℝ A z) (k t) := dA.hasFDerivAt
    have hc : HasDerivAt (A ∘ k) (fderiv ℝ A z (B z)) t :=
      hA.comp_hasDerivAt t hk
    exact hc
  have path : HasDerivAt (fun s => A (x s, s) (q s, 0))
      (fderiv ℝ A z (B z) w + A z (dw, 0)) t := by
    first
    | exact da.clm_apply hw
    | rw [add_comm]; exact da.clm_apply hw
    | simpa [add_comm] using (da.hasFDerivAt.clm_apply hw.hasFDerivAt).hasDerivAt
  have agree : (fun s => fderiv ℝ (v · s) (x s) (q s)) =ᶠ[nhds t]
      (fun s => A (x s, s) (q s, 0)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs'
    exact DFunLike.congr_fun (space (x s) s hs') (q s)
  rw [pressure, neg_neg, ← swap]
  exact path.congr_of_eventuallyEq agree

end EulerJacobi
```
