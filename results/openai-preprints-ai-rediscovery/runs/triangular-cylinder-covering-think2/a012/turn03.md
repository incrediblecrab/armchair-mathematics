```lean
theorem strictDeficit_inscribed_finite_model
    {K D : Set Space} (hK : IsConvexBody K) (hD : K ⊆ closure (K ∩ D))
    {p : Space} {R t : ℝ} (hR : 0 < R) (hp : Metric.closedBall p R ⊆ K)
    (ht : 0 < t) (ht' : t < 1) :
    ∃ V : Finset Space, (V : Set Space) ⊆ K ∩ D ∧
      IsConvexBody (convexHull ℝ (V : Set Space)) ∧
      convexHull ℝ (V : Set Space) ⊆ K ∧
      (fun x : Space => (1-t) • p + t • x) '' K ⊆ convexHull ℝ (V : Set Space) := by
  classical
  let r := (1-t)*R
  have h₁ : 0 < 1-t := sub_pos.mpr ht'
  have hr : 0 < r := mul_pos h₁ hR
  let U (a : ↥(K ∩ D)) := Metric.ball (a : Space) r
  have hcov : K ⊆ ⋃ a, U a := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := Metric.mem_closure_iff.mp (hD hx) r hr
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, Metric.mem_ball.mpr hxa⟩
  obtain ⟨s, hs⟩ := hK.1.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcov
  let V : Finset Space := s.image Subtype.val
  have hV : (V : Set Space) ⊆ K ∩ D := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    exact a.property
  have hnet (x : Space) (hx : x ∈ K) : ∃ w ∈ V, dist x w < r := by
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hs hx)
    obtain ⟨has, hxa⟩ := Set.mem_iUnion.mp ha
    exact ⟨a.val, Finset.mem_image.mpr ⟨a, has, rfl⟩, Metric.mem_ball.mp hxa⟩
  let C := convexHull ℝ (V : Set Space)
  have hCc : IsCompact C := by
    dsimp only [C]
    first
    | exact V.finite_toSet.isCompact_convexHull
    | exact V.finite_toSet.isCompact_convexHull ℝ
    | exact?
  have hCv : Convex ℝ C := convex_convexHull ℝ _
  have hVC : (V : Set Space) ⊆ C := subset_convexHull ℝ _
  have hin (x : Space) (hx : Metric.closedBall x r ⊆ K) : x ∈ C := by
    obtain ⟨w₀, hw₀, _⟩ := hnet x (hx (Metric.mem_closedBall_self hr.le))
    have hne : C.Nonempty := ⟨w₀, hVC hw₀⟩
    have hf : Continuous (fun y : Space => ‖x-y‖) :=
      (continuous_const.sub continuous_id).norm
    obtain ⟨y, hy, hmin⟩ := hCc.exists_isMinOn hne hf.continuousOn
    by_contra hbad
    let d := ‖x-y‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hbad (he ▸ hy)))
    let q := x + (r/d) • (x-y)
    have hqx : dist q x = r := by
      calc
        _ = ‖(r/d) • (x-y)‖ := by simp [q, dist_eq_norm]
        _ = (r/d) * d := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hd)]
        _ = r := div_mul_cancel₀ _ hd.ne'
    obtain ⟨w, hw, hqw⟩ := hnet q (hx (Metric.mem_closedBall.mpr hqx.le))
    let a := d/(d+r)
    have hdr := add_pos hd hr
    have ha : 0 < a := div_pos hd hdr
    have ha' : a ≤ 1 := (div_le_one hdr).mpr (by linarith)
    have had : a * (d+r) = d := div_mul_cancel₀ _ hdr.ne'
    have hcoef : a * (r/d) = 1-a := by
      dsimp only [a]
      field_simp [hd.ne', hdr.ne'] <;> ring
    have hid : (1-a) • y + a • q = x := by
      dsimp only [q]
      rw [smul_add, smul_smul, hcoef]
      module
    let z := (1-a) • y + a • w
    have hz : z ∈ C := hCv hy (hVC hw) (sub_nonneg.mpr ha') ha.le (by ring)
    have hzy : d ≤ ‖x-z‖ := by
      first
      | exact hmin hz
      | exact hmin.le_of_mem hz
      | exact hmin z hz
    have hsmall : ‖x-z‖ < d := by
      calc
        ‖x-z‖ = ‖((1-a) • y + a • q) - z‖ := by rw [hid]
        _ = ‖a • (q-w)‖ := by dsimp only [z]; congr 1; module
        _ = a * dist q w := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, dist_eq_norm]
        _ < a*r := mul_lt_mul_of_pos_left hqw ha
        _ < d := by nlinarith only [had, mul_pos ha hd]
    exact (not_lt_of_ge hzy) hsmall
  have hball : Metric.ball p (t*R) ⊆ C := by
    intro x hx
    apply hin
    intro y hy
    apply hp
    apply Metric.mem_closedBall.mpr
    have hxy := Metric.mem_closedBall.mp hy
    have hxp := Metric.mem_ball.mp hx
    dsimp only [r] at hxy
    linarith only [dist_triangle y x p, hxy, hxp]
  refine ⟨V, hV, ⟨hCc, hCv, ⟨p, interior_maximal hball Metric.isOpen_ball
    (Metric.mem_ball_self (mul_pos ht hR))⟩⟩,
    convexHull_min (fun x hx => (hV hx).1) hK.2.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  let z := (1-t) • p + t • x
  apply hin z
  intro y hy
  have hyb : ‖y-z‖ ≤ (1-t)*R := by
    simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hy
  have hnorm : ‖(1-t)⁻¹ • (y-z)‖ ≤ R := by
    calc
      _ = (1-t)⁻¹ * ‖y-z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h₁)]
      _ ≤ (1-t)⁻¹ * ((1-t)*R) := mul_le_mul_of_nonneg_left hyb (inv_pos.mpr h₁).le
      _ = R := by rw [← mul_assoc, inv_mul_cancel₀ h₁.ne', one_mul]
  have hk : p + (1-t)⁻¹ • (y-z) ∈ K :=
    hp (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hnorm))
  have he := hK.2.1 hk hx h₁.le ht.le (show 1-t+t=1 by ring)
  rwa [smul_add, smul_smul, mul_inv_cancel₀ h₁.ne', one_smul,
    show p ∈ K → True from fun _ => trivial] at he <;>
    first
    | assumption
    | simpa only [z, add_sub_right_comm, add_sub_cancel_right] using he
    | have hid : (1-t) • p + (y-z) + t • x = y := by dsimp [z]; abel
      rwa [hid] at he
```
