```lean
open CircleCascade (X)

set_option maxHeartbeats 2000000 in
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
  dsimp only
  intro dqa dqb hi
  let ray (y : X) (t : ℝ) := y + t • u₀ y
  let A (y : X) (t : ℝ) := fderiv ℝ (v · t) (ray y t)
  let G (y : X) (t : ℝ) := gradient (p · t) (ray y t)
  let J (t : ℝ) := Inner.inner ℝ (qa t) (G a t) - Inner.inner ℝ (qb t) (G b t)
  let err (y : X) (t : ℝ) := u₀ y - v (ray y t) t
  let F (t : ℝ) := Inner.inner ℝ (qa t) (err a t) - Inner.inner ℝ (qb t) (err b t)
  have ce (y : X) : ContinuousOn (err y) (Icc 0 T) := by
    have cr : Continuous (ray y) := by dsimp [ray]; fun_prop
    have cv : ContinuousOn (fun t => v (ray y t) t) (Icc 0 T) :=
      hs.v_smooth.continuousOn.comp (cr.continuousOn.prodMk continuousOn_id)
        (fun t ht => ⟨mem_univ _, ht.1⟩)
    exact continuousOn_const.sub cv
  have de (y : X) {t : ℝ} (ht : 0 < t) :
      HasDerivAt (err y) (G y t - A y t (err y t)) t := by
    let V : X × ℝ → X := fun z => v z.1 z.2
    have hn : univ ×ˢ Ici (0 : ℝ) ∈ nhds (ray y t, t) :=
      prod_mem_nhds (by simp) (Ici_mem_nhds ht)
    have hd : DifferentiableAt ℝ V (ray y t, t) :=
      (hs.v_smooth.differentiableOn (by simp) _ (mem_of_mem_nhds hn)).differentiableAt hn
    let D := fderiv ℝ V (ray y t, t)
    have chain (k : ℝ → X × ℝ) (w : X × ℝ) (hk : k t = (ray y t, t))
        (hw : HasDerivAt k w t) : HasDerivAt (V ∘ k) (D w) t := by
      have hdk : HasFDerivAt V D (k t) := by rw [hk]; exact hd.hasFDerivAt
      exact hdk.comp_hasDerivAt t hw
    have dr : HasDerivAt (ray y) (u₀ y) t := by
      have hu : HasDerivAt (fun s : ℝ => s • u₀ y) ((1 : ℝ) • u₀ y) t :=
        (hasDerivAt_id t).smul_const (u₀ y)
      rw [one_smul] at hu
      have hr : HasDerivAt (fun s : ℝ => y + s • u₀ y) ((0 : X) + u₀ y) t :=
        (hasDerivAt_const t y).add hu
      rw [zero_add] at hr
      exact hr
    have hv : HasDerivAt (fun s => v (ray y s) s) (D (u₀ y, 1)) t :=
      chain (fun s => (ray y s, s)) _ rfl (dr.prodMk (hasDerivAt_id t))
    have htime : HasDerivAt (v (ray y t) ·) (D (0, 1)) t :=
      chain (fun s => (ray y t, s)) _ rfl
        ((hasDerivAt_const t (ray y t)).prodMk (hasDerivAt_id t))
    have hmap : HasFDerivAt (fun z : X => (z, t))
        ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)) (ray y t) :=
      (hasFDerivAt_id (ray y t)).prodMk (hasFDerivAt_const t (ray y t))
    have hspace := (hd.hasFDerivAt.comp (ray y t) hmap).fderiv
    have hA (w : X) : A y t w = D (w, 0) := DFunLike.congr_fun hspace w
    have split : D (u₀ y, 1) = D (0, 1) + A y t (u₀ y) := by
      rw [hA, ← map_add]
      simp
    have he := hs.equation (ray y t) t ht.le
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht), htime.deriv] at he
    change D (0, 1) + A y t (v (ray y t) t) = -G y t at he
    have hg : G y t = -(D (0, 1) + A y t (v (ray y t) t)) := by rw [he, neg_neg]
    have hneg : -D (u₀ y, 1) = G y t - A y t (err y t) := by
      rw [hg, split]
      simp only [err, map_sub]
      abel
    have herr : HasDerivAt (fun s => u₀ y - v (ray y s) s)
        ((0 : X) - D (u₀ y, 1)) t :=
      (hasDerivAt_const t (u₀ y)).sub hv
    rw [zero_sub, hneg] at herr
    exact herr
  have paired (y : X) (q : ℝ → X) {t : ℝ} (ht : 0 < t)
      (hq : HasDerivAt q (ContinuousLinearMap.adjoint (A y t) (q t)) t) :
      HasDerivAt (fun s => Inner.inner ℝ (q s) (err y s))
        (Inner.inner ℝ (q t) (G y t)) t := by
    convert HasDerivAt.inner ℝ hq (de y ht) using 1 <;>
      first | rfl | (simp only [ContinuousLinearMap.adjoint_inner_left, inner_sub_right]; ring)
  have cF : ContinuousOn F (Icc 0 T) := (ca.inner (ce a)).sub (cb.inner (ce b))
  have dF (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt F (J t) t :=
    (paired a qa ht.1 (dqa t ht)).sub (paired b qb ht.1 (dqb t ht))
  have hI : IntervalIntegrable J volume 0 T := hi
  have hFTC : (∫ t in 0..T, J t) = F T - F 0 := by
    first
    | exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le cF dF hI
    | exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le cF
        (fun t ht => (dF t ht).hasDerivWithinAt) hI
    | exact?
  have hzero : F 0 = 0 := by simp [F, err, ray, hs.init]
  have hx : ray a T = ray b T := hcross
  have hend : err a T - err b T = u₀ a - u₀ b := by
    dsimp only [err]
    rw [hx]
    abel
  change (∫ t in 0..T, J t) = ‖u₀ a - u₀ b‖ ^ 2
  rw [hFTC, hzero, sub_zero]
  change Inner.inner ℝ (qa T) (err a T) - Inner.inner ℝ (qb T) (err b T) = _
  rw [haT, hbT, ← inner_sub_right, hend, real_inner_self_eq_norm_sq]
```
