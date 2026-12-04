```lean
namespace CutoffFlow

open CircleCascade Filter

private theorem detAlong
    {v : X → ℝ → X} {x : ℝ → X} {J : ℝ → X →L[ℝ] X}
    {a b : ℝ} (hab : a < b)
    (hdiv : ∀ t ∈ Ioo a b, divR (v · t) (x t) = 0)
    (hc : ∀ w, ContinuousOn (fun s => J s w) (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∀ w : X, HasDerivAt (fun s => J s w)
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
    exact (q i).continuous.comp_continuousOn (hc (B j))
  have md (t : ℝ) (ht : t ∈ Ioo a b) (i j : Fin 3) :
      HasDerivAt (fun s => M s i j) ((N t * M t) i j) t := by
    have hm : (N t * M t) i j = q i (A t (J t (B j))) := by
      simp only [N, M, ← LinearMap.toMatrix_comp, LinearMap.toMatrix_apply] <;> rfl
    simp only [hm, entry]
    exact (q i).hasFDerivAt.comp_hasDerivAt t (hd t ht (B j))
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
  have dD (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt D 0 t := by
    have htr := hdiv t ht
    change LinearMap.trace ℝ X (A t).toLinearMap = 0 at htr
    have hmat : LinearMap.trace ℝ X (A t).toLinearMap = (N t).trace := by
      apply LinearMap.trace_eq_matrix_trace
    rw [hmat] at htr
    change (∑ i : Fin 3, N t i i) = 0 at htr
    rw [Fin.sum_univ_three] at htr
    have h22 : N t 2 2 = -(N t 0 0 + N t 1 1) := by linarith only [htr]
    have d := md t ht
    have dm (i j : Fin 3) :=
      ((d 1 i).mul (d 2 j)).sub ((d 1 j).mul (d 2 i))
    have h := (((d 0 0).mul (dm 1 2)).sub ((d 0 1).mul (dm 0 2))).add
      ((d 0 2).mul (dm 0 1))
    convert h using 1 <;> first
      | rfl
      | simp [Matrix.mul_apply, Fin.sum_univ_three, h22] <;> ring
  obtain ⟨s, hs, hsl⟩ := exists_deriv_eq_slope D hab cD
    (fun s hs => (dD s hs).differentiableAt.differentiableWithinAt)
  rw [(dD s hs).deriv] at hsl
  have he := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hsl
  rw [det_eq b, det_eq a]
  linarith only [he]

private theorem variation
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
  have hcD : ContDiffAt ℝ 1 D (y, t) := hc.fderiv_right (by norm_num)
  have hD := (hcD.differentiableAt (by norm_num)).hasFDerivAt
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
  have hsym : IsSymmSndFDerivAt ℝ Φ (y, t) := hc.isSymmSndFDerivAt (by norm_num)
  have hswap : fderiv ℝ D (y, t) (0, 1) (w, 0) =
      fderiv ℝ D (y, t) (w, 0) (0, 1) := hsym _ _
  have hpath : HasDerivAt (fun s => D (y, s) (w, 0))
      (fderiv ℝ D (y, t) (0, 1) (w, 0)) t :=
    (hev (w, 0)).comp_hasDerivAt t (hk y t)
  rw [hswap, hmatch] at hpath
  apply hpath.congr_of_eventuallyEq
  filter_upwards [htN] with s hs
  exact hspace y s hs w

theorem unit_jacobian_before_exit
    {v : X → ℝ → X} {Φ : X × ℝ → X} {Ω : Set X} {T : ℝ}
    (hΩ : IsOpen Ω) (hT : 0 ≤ T)
    (hΦ : ContDiffOn ℝ 2 Φ (univ ×ˢ Icc 0 T))
    (hinit : ∀ z, Φ (z, 0) = z)
    (hv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, DifferentiableAt ℝ (v · t) x)
    (hdiv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, divR (v · t) x = 0)
    (hode : ∀ t ∈ Ioo 0 T, ∀ z, Φ (z, t) ∈ Ω →
      HasDerivAt (fun s => Φ (z, s)) (v (Φ (z, t)) t) t)
    {y : X} (hstay : ∀ t ∈ Ioo 0 T, Φ (y, t) ∈ Ω) :
    LinearMap.det (fderiv ℝ (fun z => Φ (z, T)) y).toLinearMap = 1 := by
  let J (s : ℝ) := fderiv ℝ (fun z => Φ (z, s)) y
  have hJ0 : J 0 = ContinuousLinearMap.id ℝ X := by
    change fderiv ℝ (fun z => Φ (z, 0)) y = _
    rw [show (fun z => Φ (z, 0)) = id from funext hinit]
    exact (hasFDerivAt_id y).fderiv
  have hd0 : LinearMap.det (J 0).toLinearMap = 1 := by
    rw [hJ0]
    change LinearMap.det (LinearMap.id : X →ₗ[ℝ] X) = 1
    simp
  change LinearMap.det (J T).toLinearMap = 1
  rcases hT.eq_or_lt with he | hpos
  · rw [← he]
    exact hd0
  have hi (z : X) (s : ℝ) : HasFDerivAt (fun z' : X => (z', s))
      ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const s z)
  refine (detAlong (v := v) (x := fun s => Φ (y, s)) (J := J) hpos
    (fun t ht => hdiv t ht _ (hstay t ht)) ?_ ?_).trans hd0
  · intro w
    let ρ (r : ℝ) := T * ((1 - Real.cos r) / 2)
    let σ (s : ℝ) := Real.arccos (1 - 2 * s / T)
    have hrange (r : ℝ) : ρ r ∈ Icc 0 T := by
      constructor
      · exact mul_nonneg hpos.le (by linarith only [Real.cos_le_one r])
      · calc
          T * ((1 - Real.cos r) / 2) ≤ T * 1 :=
            mul_le_mul_of_nonneg_left (by linarith only [Real.neg_one_le_cos r]) hpos.le
          _ = T := mul_one T
    have hrs (s : ℝ) (hs : s ∈ Icc 0 T) : ρ (σ s) = s := by
      have hu : 2 * s / T ≤ 2 := (div_le_iff₀ hpos).2 (by linarith only [hs.2])
      have hl : 0 ≤ 2 * s / T := div_nonneg (mul_nonneg (by norm_num) hs.1) hpos.le
      dsimp only [ρ, σ]
      rw [Real.cos_arccos (by linarith only [hu] : -1 ≤ 1 - 2 * s / T)
        (by linarith only [hl] : 1 - 2 * s / T ≤ 1)]
      field_simp [hpos.ne'] <;> ring
    let Γ : X × ℝ → X := fun q => Φ (q.1, ρ q.2)
    have hπ : ContDiff ℝ 2 (fun q : X × ℝ => (q.1, ρ q.2)) := by
      dsimp [ρ]
      fun_prop
    have hΓ : ContDiff ℝ 2 Γ := by
      apply contDiffOn_univ.mp
      exact hΦ.comp hπ.contDiffOn (fun q _ => ⟨mem_univ _, hrange q.2⟩)
    have hDG : Continuous (fderiv ℝ Γ) := by
      apply continuous_iff_continuousAt.2
      intro q
      have hc : ContDiffAt ℝ 2 Γ q := hΓ.contDiffAt
      have hc' : ContDiffAt ℝ 1 (fderiv ℝ Γ) q := hc.fderiv_right (by norm_num)
      exact hc'.continuousAt
    have hspace (r : ℝ) : J (ρ r) w = fderiv ℝ Γ (y, r) (w, 0) := by
      have hc : ContDiffAt ℝ 2 Γ (y, r) := hΓ.contDiffAt
      have dg : HasFDerivAt Γ (fderiv ℝ Γ (y, r)) (y, r) :=
        (hc.differentiableAt (by norm_num)).hasFDerivAt
      have hcomp := (dg.comp y (hi y r)).fderiv
      have hw := DFunLike.congr_fun hcomp w
      exact hw
    have hσ : Continuous σ := by dsimp [σ]; fun_prop
    have hpair : Continuous (fun s : ℝ => (y, σ s)) := continuous_const.prodMk hσ
    have hc : Continuous (fun s : ℝ => fderiv ℝ Γ (y, σ s) (w, 0)) :=
      (ContinuousLinearMap.apply ℝ X (w, (0 : ℝ))).continuous.comp (hDG.comp hpair)
    apply hc.continuousOn.congr
    intro s hs
    first
    | simpa only [hrs s hs] using hspace (σ s)
    | simpa only [hrs s hs] using (hspace (σ s)).symm
  · intro t ht w
    let U : Set (X × ℝ) := univ ×ˢ Ioo 0 T
    have hopen : IsOpen U := isOpen_univ.prod isOpen_Ioo
    have hyt : (y, t) ∈ U := ⟨mem_univ _, ht⟩
    have hcU : ContDiffOn ℝ 2 Φ U :=
      hΦ.mono (fun q hq => ⟨mem_univ _, hq.2.1.le, hq.2.2.le⟩)
    have hd : DifferentiableAt ℝ Φ (y, t) :=
      (hcU.differentiableOn (by norm_num) _ hyt).differentiableAt (hopen.mem_nhds hyt)
    have hct : ContinuousAt (fun z : X => Φ (z, t)) y :=
      (hd.hasFDerivAt.comp y (hi y t)).continuousAt
    apply variation (v := v) hopen hyt hcU (hv t ht _ (hstay t ht)) ?_ w
    filter_upwards [hct.tendsto (hΩ.mem_nhds (hstay t ht))] with z hz
    exact hode t ht z hz

end CutoffFlow
```
