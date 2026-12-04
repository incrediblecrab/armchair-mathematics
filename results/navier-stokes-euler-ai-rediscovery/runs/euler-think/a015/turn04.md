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

private theorem ballistic_error_continuousOn
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) (y w : X) (T : ℝ) :
    ContinuousOn (fun s : ℝ => w - v (y + s • w) s) (Icc 0 T) := by
  let r (s : ℝ) := y + s • w
  let k (s : ℝ) := (r s, s)
  have cw : Continuous (fun s : ℝ => s • w) :=
    continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => w))
  have cr : Continuous r := (continuous_const : Continuous (fun _ : ℝ => y)).add cw
  have ck : ContinuousOn k (Icc 0 T) := cr.continuousOn.prodMk continuousOn_id
  have mk : MapsTo k (Icc 0 T) (univ ×ˢ Ici 0) := fun s h => ⟨mem_univ _, h.1⟩
  have cv : ContinuousOn (fun s => v (r s) s) (Icc 0 T) :=
    hs.v_smooth.continuousOn.comp ck mk
  exact (continuousOn_const : ContinuousOn (fun _ : ℝ => w) (Icc 0 T)).sub cv

set_option maxHeartbeats 4000000 in
private theorem ballistic_impulse_ftc {T : ℝ} (hT : 0 < T)
    (qa qb ea eb Ga Gb : ℝ → X) (Aa Ab : ℝ → (X →L[ℝ] X)) (d : X)
    (ca : ContinuousOn qa (Icc 0 T)) (cb : ContinuousOn qb (Icc 0 T))
    (cea : ContinuousOn ea (Icc 0 T)) (ceb : ContinuousOn eb (Icc 0 T))
    (dqa : ∀ t ∈ Ioo 0 T, HasDerivAt qa (ContinuousLinearMap.adjoint (Aa t) (qa t)) t)
    (dqb : ∀ t ∈ Ioo 0 T, HasDerivAt qb (ContinuousLinearMap.adjoint (Ab t) (qb t)) t)
    (dea : ∀ t ∈ Ioo 0 T, HasDerivAt ea (Ga t - Aa t (ea t)) t)
    (deb : ∀ t ∈ Ioo 0 T, HasDerivAt eb (Gb t - Ab t (eb t)) t)
    (hi : IntervalIntegrable
      (fun t => Inner.inner ℝ (qa t) (Ga t) - Inner.inner ℝ (qb t) (Gb t)) volume 0 T)
    (ea0 : ea 0 = 0) (eb0 : eb 0 = 0) (qaT : qa T = d) (qbT : qb T = d)
    (eT : ea T - eb T = d) :
    (∫ t in 0..T, Inner.inner ℝ (qa t) (Ga t) - Inner.inner ℝ (qb t) (Gb t)) =
      ‖d‖ ^ 2 := by
  let F (t : ℝ) := Inner.inner ℝ (qa t) (ea t) - Inner.inner ℝ (qb t) (eb t)
  let J (t : ℝ) := Inner.inner ℝ (qa t) (Ga t) - Inner.inner ℝ (qb t) (Gb t)
  have cla : ContinuousOn (fun t => Inner.inner ℝ (qa t) (ea t)) (Icc 0 T) := ca.inner cea
  have clb : ContinuousOn (fun t => Inner.inner ℝ (qb t) (eb t)) (Icc 0 T) := cb.inner ceb
  have cf : ContinuousOn F (Icc 0 T) := cla.sub clb
  have df (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt F (J t) t := by
    have da := ballistic_pair_deriv (q := qa) (e := ea) (t := t) (A := Aa t) (G := Ga t)
      (dqa t ht) (dea t ht)
    have db := ballistic_pair_deriv (q := qb) (e := eb) (t := t) (A := Ab t) (G := Gb t)
      (dqb t ht) (deb t ht)
    exact da.sub db
  change (∫ t in 0..T, J t) = ‖d‖ ^ 2
  calc
    (∫ t in 0..T, J t) = F T - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le cf df hi
    _ = Inner.inner ℝ d (ea T - eb T) := by
      simp only [F, qaT, qbT, ea0, eb0, inner_zero_right, sub_zero, inner_sub_right]
    _ = ‖d‖ ^ 2 := by rw [eT, real_inner_self_eq_norm_sq]

set_option maxHeartbeats 4000000 in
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
  let e (y : X) (s : ℝ) := u₀ y - v (ray y s) s
  have ce (y : X) : ContinuousOn (e y) (Icc 0 T) :=
    ballistic_error_continuousOn hs y (u₀ y) T
  have de (y : X) (s : ℝ) (ht : s ∈ Ioo 0 T) :
      HasDerivAt (e y) (G y s - A y s (e y s)) s :=
    hs.ballistic_error_deriv y (u₀ y) ht.1
  have e0 (y : X) : e y 0 = 0 := by
    change u₀ y - v (y + (0 : ℝ) • u₀ y) 0 = 0
    rw [zero_smul, add_zero, hs.init, sub_self]
  have eT : e a T - e b T = u₀ a - u₀ b := by
    change (u₀ a - v (a + T • u₀ a) T) - (u₀ b - v (b + T • u₀ b) T) = _
    rw [hcross]
    abel
  exact ballistic_impulse_ftc hT qa qb (e a) (e b) (G a) (G b) (A a) (A b)
    (u₀ a - u₀ b) ca cb (ce a) (ce b) dqa dqb (de a) (de b) hi
    (e0 a) (e0 b) haT hbT eT
```
