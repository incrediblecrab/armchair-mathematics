```lean
open CircleCascade (X)

set_option maxHeartbeats 800000 in
theorem EulerGlobalSol.ballistic_error_deriv
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) (y w : X) {t : ℝ} (ht : 0 < t) :
    let r (s : ℝ) := y + s • w
    HasDerivAt (fun s => w - v (r s) s)
      (gradient (p · t) (r t) - fderiv ℝ (v · t) (r t) (w - v (r t) t)) t := by
  let r (s : ℝ) := y + s • w
  let V : X × ℝ → X := fun z => v z.1 z.2
  let D := fderiv ℝ V (r t, t)
  let A := fderiv ℝ (v · t) (r t)
  let G := gradient (p · t) (r t)
  change HasDerivAt (fun s => w - v (r s) s) (G - A (w - v (r t) t)) t
  have hn : univ ×ˢ Ici (0 : ℝ) ∈ nhds (r t, t) :=
    prod_mem_nhds (by simp) (Ici_mem_nhds ht)
  have hd : DifferentiableAt ℝ V (r t, t) :=
    (hs.v_smooth.differentiableOn (by simp) _ (mem_of_mem_nhds hn)).differentiableAt hn
  have chain (k : ℝ → X × ℝ) (z : X × ℝ) (hk : k t = (r t, t))
      (hz : HasDerivAt k z t) : HasDerivAt (V ∘ k) (D z) t := by
    have hdk : HasFDerivAt V D (k t) := by rw [hk]; exact hd.hasFDerivAt
    exact hdk.comp_hasDerivAt t hz
  have hu : HasDerivAt (fun s : ℝ => s • w) ((1 : ℝ) • w) t :=
    (hasDerivAt_id t).smul_const w
  rw [one_smul] at hu
  have dr : HasDerivAt (fun s : ℝ => y + s • w) ((0 : X) + w) t :=
    (hasDerivAt_const t y).add hu
  rw [zero_add] at dr
  have hv : HasDerivAt (fun s => v (r s) s) (D (w, 1)) t :=
    chain (fun s => (r s, s)) _ rfl (dr.prodMk (hasDerivAt_id t))
  have htime : HasDerivAt (v (r t) ·) (D (0, 1)) t :=
    chain (fun s => (r t, s)) _ rfl
      ((hasDerivAt_const t (r t)).prodMk (hasDerivAt_id t))
  have hmap : HasFDerivAt (fun z : X => (z, t))
      ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)) (r t) :=
    (hasFDerivAt_id (r t)).prodMk (hasFDerivAt_const t (r t))
  have hspace := (hd.hasFDerivAt.comp (r t) hmap).fderiv
  have hA (z : X) : A z = D (z, 0) := DFunLike.congr_fun hspace z
  have hsplit : D (w, 1) = D (0, 1) + A w := by
    rw [hA, ← map_add]
    simp
  have he := hs.equation (r t) t ht.le
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht), htime.deriv] at he
  change D (0, 1) + A (v (r t) t) = -G at he
  have hg : G = -(D (0, 1) + A (v (r t) t)) := by rw [he, neg_neg]
  have hneg : -D (w, 1) = G - A (w - v (r t) t) := by
    rw [hg, hsplit, map_sub]
    abel
  have herr : HasDerivAt (fun s => w - v (r s) s) ((0 : X) - D (w, 1)) t :=
    (hasDerivAt_const t w).sub hv
  rw [zero_sub, hneg] at herr
  exact herr

private theorem ballistic_pair_deriv {q e : ℝ → X} {t : ℝ} {G : X} {A : X →L[ℝ] X}
    (hq : HasDerivAt q (ContinuousLinearMap.adjoint A (q t)) t)
    (he : HasDerivAt e (G - A (e t)) t) :
    HasDerivAt (fun s => Inner.inner ℝ (q s) (e s)) (Inner.inner ℝ (q t) G) t := by
  have hcancel (x z : ℝ) : z + (x - z) = x := by ring
  simpa only [ContinuousLinearMap.adjoint_inner_left, inner_sub_right, sub_add_cancel,
    hcancel] using HasDerivAt.inner ℝ hq he

private theorem ballistic_scalar_ftc {F J : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn F (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt F (J t) t)
    (hi : IntervalIntegrable J volume 0 T) :
    (∫ t in 0..T, J t) = F T - F 0 := by
  first
  | exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hc hd hi
  | exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le hc
      (fun t ht => (hd t ht).hasDerivWithinAt) hi

set_option maxHeartbeats 800000 in
theorem EulerGlobalSol.crossing_rays_pressure_impulse
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) (a b : X) {T : ℝ} (hT : 0 < T)
    (hcross : a + T • u₀ a = b + T • u₀ b)
    (qa qb : ℝ → X)
    (ca : ContinuousOn qa (Icc 0 T)) (cb : ContinuousOn qb (Icc 0 T))
    (haT : qa T = u₀ a - u₀ b) (hbT : qb T = u₀ a - u₀ b) :
    let ray (y : X) (t : ℝ) := y + t • u₀ y
    let A (y : X) (t : ℝ) := fderiv ℝ (v · t) (ray y t)
    let G (y : X) (t : ℝ) := gradient (p · t) (ray y t)
    let J (t : ℝ) := Inner.inner ℝ (qa t) (G a t) - Inner.inner ℝ (qb t) (G b t)
    (∀ t ∈ Ioo 0 T, HasDerivAt qa (ContinuousLinearMap.adjoint (A a t) (qa t)) t) →
    (∀ t ∈ Ioo 0 T, HasDerivAt qb (ContinuousLinearMap.adjoint (A b t) (qb t)) t) →
    IntervalIntegrable J volume 0 T →
    (∫ t in 0..T, J t) = ‖u₀ a - u₀ b‖ ^ 2 := by
  intro ray A G J dqa dqb hi
  let err (y : X) (t : ℝ) := u₀ y - v (ray y t) t
  let F (t : ℝ) := Inner.inner ℝ (qa t) (err a t) - Inner.inner ℝ (qb t) (err b t)
  have ce (y : X) : ContinuousOn (err y) (Icc 0 T) := by
    have cr : Continuous (ray y) := by dsimp [ray]; fun_prop
    have cv : ContinuousOn (fun t => v (ray y t) t) (Icc 0 T) :=
      hs.v_smooth.continuousOn.comp (cr.continuousOn.prodMk continuousOn_id)
        (fun t ht => ⟨mem_univ _, ht.1⟩)
    exact continuousOn_const.sub cv
  have de (y : X) {t : ℝ} (ht : 0 < t) :
      HasDerivAt (err y) (G y t - A y t (err y t)) t :=
    hs.ballistic_error_deriv y (u₀ y) ht
  have cF : ContinuousOn F (Icc 0 T) := (ca.inner (ce a)).sub (cb.inner (ce b))
  have dF (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt F (J t) t :=
    (ballistic_pair_deriv (dqa t ht) (de a ht.1)).sub
      (ballistic_pair_deriv (dqb t ht) (de b ht.1))
  have hFTC := ballistic_scalar_ftc hT cF dF hi
  have hzero : F 0 = 0 := by simp [F, err, ray, hs.init]
  have hx : ray a T = ray b T := hcross
  have hend : err a T - err b T = u₀ a - u₀ b := by
    dsimp only [err]
    rw [hx]
    abel
  rw [hFTC, hzero, sub_zero]
  change Inner.inner ℝ (qa T) (err a T) - Inner.inner ℝ (qb T) (err b T) = _
  rw [haT, hbT, ← inner_sub_right, hend, real_inner_self_eq_norm_sq]
```
