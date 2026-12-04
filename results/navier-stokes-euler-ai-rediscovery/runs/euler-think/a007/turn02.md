```lean
open CircleCascade Filter in
theorem material_variation_of_local_flow
    {v : X → ℝ → X} {Φ : X × ℝ → X} {U : Set (X × ℝ)}
    {y : X} {t : ℝ} (hU : IsOpen U) (hyt : (y, t) ∈ U)
    (hΦ : ContDiffOn ℝ 2 Φ U)
    (hv : DifferentiableAt ℝ (v · t) (Φ (y, t)))
    (hode : ∀ᶠ z in nhds y,
      HasDerivAt (fun s => Φ (z, s)) (v (Φ (z, t)) t) t) (w : X) :
    HasDerivAt (fun s => fderiv ℝ (fun z => Φ (z, s)) y w)
      (fderiv ℝ (v · t) (Φ (y, t)) (fderiv ℝ (fun z => Φ (z, t)) y w)) t := by
  let D := fderiv ℝ Φ
  let S := (ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)
  have hi (z : X) (s : ℝ) : HasFDerivAt (fun z' : X => (z', s)) S z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const s z)
  have hk (z : X) (s : ℝ) : HasDerivAt (fun s' : ℝ => (z, s')) (0, 1) s :=
    (hasDerivAt_const s z).prodMk (hasDerivAt_id s)
  have hyN : ∀ᶠ z : X in nhds y, (z, t) ∈ U :=
    (hi y t).continuousAt.tendsto (hU.mem_nhds hyt)
  have htN : ∀ᶠ s : ℝ in nhds t, (y, s) ∈ U :=
    (hk y t).continuousAt.tendsto (hU.mem_nhds hyt)
  have hd (q : X × ℝ) (hq : q ∈ U) : DifferentiableAt ℝ Φ q :=
    (hΦ.differentiableOn (by norm_num) q hq).differentiableAt (hU.mem_nhds hq)
  have hspace (z : X) (s : ℝ) (hz : (z, s) ∈ U) (d : X) :
      fderiv ℝ (fun z' => Φ (z', s)) z d = D (z, s) (d, 0) :=
    DFunLike.congr_fun (((hd (z, s) hz).hasFDerivAt.comp z (hi z s)).fderiv) d
  have hc : ContDiffAt ℝ 2 Φ (y, t) := (hΦ _ hyt).contDiffAt (hU.mem_nhds hyt)
  have hcD : ContDiffAt ℝ 1 D (y, t) := by
    dsimp only [D]
    first
    | exact hc.fderiv_right (by norm_num)
    | exact hc.fderiv (by norm_num)
    | exact?
  have hD : HasFDerivAt D (fderiv ℝ D (y, t)) (y, t) :=
    (hcD.differentiableAt (by norm_num)).hasFDerivAt
  let ev (d : X × ℝ) : ((X × ℝ) →L[ℝ] X) →L[ℝ] X :=
    ContinuousLinearMap.apply ℝ X d
  have hev (d : X × ℝ) : HasFDerivAt (fun q => D q d)
      ((ev d).comp (fderiv ℝ D (y, t))) (y, t) :=
    (ev d).hasFDerivAt.comp (y, t) hD
  have eqn : (fun z : X => D (z, t) (0, 1)) =ᶠ[nhds y]
      (fun z => v (Φ (z, t)) t) := by
    filter_upwards [hyN, hode] with z hz ho
    exact (((hd (z, t) hz).hasFDerivAt.comp_hasDerivAt t (hk z t))).unique ho
  have hleft := (hev (0, 1)).comp y (hi y t)
  have hright := hv.hasFDerivAt.comp y
    ((hd (y, t) hyt).hasFDerivAt.comp y (hi y t))
  have hmatch : fderiv ℝ D (y, t) (w, 0) (0, 1) =
      fderiv ℝ (v · t) (Φ (y, t)) (fderiv ℝ (fun z => Φ (z, t)) y w) := by
    rw [hspace y t hyt w]
    exact DFunLike.congr_fun ((hleft.congr_of_eventuallyEq eqn.symm).unique hright) w
  have hsym : IsSymmSndFDerivAt ℝ Φ (y, t) := by
    first
    | exact hc.isSymmSndFDerivAt (by norm_num)
    | exact hc.isSymmSndFDerivAt
    | exact?
  have hswap : fderiv ℝ D (y, t) (0, 1) (w, 0) =
      fderiv ℝ D (y, t) (w, 0) (0, 1) := hsym _ _
  have hpath : HasDerivAt (fun s => D (y, s) (w, 0))
      (fderiv ℝ D (y, t) (0, 1) (w, 0)) t :=
    (hev (w, 0)).comp_hasDerivAt t (hk y t)
  rw [hswap, hmatch] at hpath
  apply hpath.congr_of_eventuallyEq
  filter_upwards [htN] with s hs
  exact hspace y s hs w
```
