```lean
open Set
open scoped RealInnerProductSpace

theorem galerkin_critical_form {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (z transport stretch : V) {W G S Z X Y : ℝ}
    (hW : 0 ≤ W) (hG : 0 ≤ G) (hS : 0 ≤ S)
    (ht : ‖transport‖ ≤ W * ‖z‖) (hs : ‖stretch‖ ≤ G * Z)
    (hemb : Z ≤ S * ‖z‖) (hint : ‖z‖^2 ≤ X * Y) :
    |⟪z, transport + stretch⟫_ℝ| ≤ (W + S*G) * (X*Y) := by
  calc
    _ ≤ ‖z‖ * ‖transport + stretch‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖z‖ * (‖transport‖ + ‖stretch‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ ‖z‖ * (W * ‖z‖ + G * (S * ‖z‖)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add ht (hs.trans (mul_le_mul_of_nonneg_left hemb hG))) (norm_nonneg _)
    _ = (W + S*G) * ‖z‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hint (add_nonneg hW (mul_nonneg hS hG))

private theorem galerkin_min_metrics {r s M : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hdiff : |s-r| ≤ M) (hclose : M ≤ min r s) :
    min r s ≤ Real.sqrt (r*s) ∧ s+r ≤ 3 * min r s := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hr.le hs.le) hr.le
  · rcases le_total r s with h | h
    · rw [min_eq_left h] at hclose ⊢
      linarith only [hclose, (abs_le.mp hdiff).2]
    · rw [min_eq_right h] at hclose ⊢
      linarith only [hclose, (abs_le.mp hdiff).1]

set_option maxHeartbeats 1600000 in
theorem galerkin_signed_pair {r s M W T F B : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hW : 0 ≤ W)
    (hdiff : |s-r| ≤ M) (hclose : M ≤ min r s)
    (ht : |T| ≤ min r s * W) (hf : |F| ≤ M*W) (hb : |B| ≤ M*W) :
    |(s*(T+F) + r*(-T+B)) / (2*Real.sqrt (r*s))| ≤ 2*M*W := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hdiff
  obtain ⟨hgm, hsum⟩ := galerkin_min_metrics hr hs hdiff hclose
  have hpos : 0 < 2*Real.sqrt (r*s) :=
    mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos hr hs))
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    |s*(T+F) + r*(-T+B)| = |(s-r)*T + s*F + r*B| := congrArg abs (by ring)
    _ ≤ |(s-r)*T + s*F| + |r*B| := abs_add_le _ _
    _ ≤ (|(s-r)*T| + |s*F|) + |r*B| := add_le_add_right (abs_add_le _ _) _
    _ = |s-r| * |T| + s * |F| + r * |B| := by
      simp only [abs_mul, abs_of_pos hs, abs_of_pos hr]
    _ ≤ M*(min r s * W) + s*(M*W) + r*(M*W) :=
      add_le_add (add_le_add (mul_le_mul hdiff ht (abs_nonneg _) hM)
        (mul_le_mul_of_nonneg_left hf hs.le)) (mul_le_mul_of_nonneg_left hb hr.le)
    _ = (min r s + (s+r)) * (M*W) := by ring
    _ ≤ (min r s + 3 * min r s) * (M*W) :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hsum) (mul_nonneg hM hW)
    _ = (2*M*W)*(2 * min r s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hgm (show (0:ℝ) ≤ 2 by norm_num))
      (mul_nonneg (mul_nonneg (by norm_num) hM) hW)

theorem galerkin_first_exit {E F : ℝ → ℝ} {T θ : ℝ}
    (hE : Continuous E) (hF : ContinuousOn F (Icc 0 T))
    (hd : ∀ x ∈ Ioo 0 T, E x ≤ θ →
      DifferentiableAt ℝ F x ∧ deriv F x ≤ 0)
    (hmargin : ∀ x ∈ Icc 0 T, F x ≤ F 0 → E x < θ) :
    ∀ t ∈ Icc 0 T, F t ≤ F 0 ∧ E t < θ := by
  intro t ht
  have compare (s : ℝ) (hs : s ∈ Icc 0 t) (h : ∀ x ∈ Ioo 0 s, E x ≤ θ) :
      F s ≤ F 0 := by
    have hc : ContinuousOn F (Icc 0 s) :=
      hF.mono fun _ hx => ⟨hx.1, hx.2.trans (hs.2.trans ht.2)⟩
    have hxder (x : ℝ) (hx : x ∈ interior (Icc 0 s)) :
        DifferentiableAt ℝ F x ∧ deriv F x ≤ 0 := by
      rw [interior_Icc] at hx
      exact hd x ⟨hx.1, hx.2.trans_le (hs.2.trans ht.2)⟩ (h x hx)
    have hanti : AntitoneOn F (Icc 0 s) := antitoneOn_of_deriv_nonpos
      (convex_Icc 0 s) hc (fun x hx => (hxder x hx).1.differentiableWithinAt)
      (fun x hx => (hxder x hx).2)
    exact hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
  have safe : ∀ s ∈ Icc 0 t, E s < θ := by
    by_contra! bad
    obtain ⟨s, hs, hbad⟩ := bad
    let D := Icc 0 t ∩ {x | θ ≤ E x}
    have hD : IsCompact D := isCompact_Icc.inter_right (isClosed_le continuous_const hE)
    obtain ⟨c, hc, hmin⟩ := hD.exists_isMinOn (f := id) ⟨s, hs, hbad⟩ continuous_id.continuousOn
    have before (x : ℝ) (hx : x ∈ Ioo 0 c) : E x ≤ θ := by
      by_contra! h
      have hxD : x ∈ D := ⟨⟨hx.1.le, hx.2.le.trans hc.1.2⟩, h.le⟩
      have hcx : c ≤ x := hmin hxD
      exact hx.2.not_ge hcx
    exact (hmargin c ⟨hc.1.1, hc.1.2.trans ht.2⟩ (compare c hc.1 before)).not_ge hc.2
  exact ⟨compare t ⟨ht.1, le_rfl⟩ (fun x hx => (safe x ⟨hx.1.le, hx.2.le⟩).le),
    safe t ⟨ht.1, le_rfl⟩⟩

theorem galerkin_weighted_certificate {E m G σ R : ℝ → ℝ} {T θ ν : ℝ}
    (hE : Continuous E) (hm : ContinuousOn m (Icc 0 T)) (hG : ContinuousOn G (Icc 0 T))
    (hmpos : ∀ t ∈ Icc 0 T, 0 < m t)
    (hd : ∀ t ∈ Ioo 0 T, E t ≤ θ → DifferentiableAt ℝ E t ∧
      deriv E t ≤ 2*σ t*E t + 2*(R t)^2/ν)
    (hmd : ∀ t ∈ Ioo 0 T, HasDerivAt m (-(2*σ t)*m t) t)
    (hGd : ∀ t ∈ Ioo 0 T, HasDerivAt G (m t*(2*(R t)^2/ν)) t)
    (hmargin : ∀ t ∈ Icc 0 T, m 0 * E 0 + (G t-G 0) < m t * θ) :
    ∀ t ∈ Icc 0 T, m t * E t ≤ m 0 * E 0 + (G t-G 0) ∧ E t < θ := by
  let F : ℝ → ℝ := m * E - G
  have hF : ContinuousOn F (Icc 0 T) := (hm.mul hE.continuousOn).sub hG
  have hFd (x : ℝ) (hx : x ∈ Ioo 0 T) (h : E x ≤ θ) :
      DifferentiableAt ℝ F x ∧ deriv F x ≤ 0 := by
    obtain ⟨he, hrate⟩ := hd x hx h
    have hp := (((hmd x hx).mul he.hasDerivAt).sub (hGd x hx))
    refine ⟨hp.differentiableAt, ?_⟩
    change deriv (m * E - G) x ≤ 0
    rw [hp.deriv]
    linarith only [mul_le_mul_of_nonneg_left hrate (hmpos x ⟨hx.1.le, hx.2.le⟩).le]
  have hsafe (x : ℝ) (hx : x ∈ Icc 0 T) (hf : F x ≤ F 0) : E x < θ := by
    change m x * E x - G x ≤ m 0 * E 0 - G 0 at hf
    by_contra! hn
    linarith only [hf, hmargin x hx, mul_le_mul_of_nonneg_left hn (hmpos x hx).le]
  intro t ht
  obtain ⟨h, hs⟩ := galerkin_first_exit hE hF hFd hsafe t ht
  change m t * E t - G t ≤ m 0 * E 0 - G 0 at h
  exact ⟨by linarith only [h], hs⟩
```
