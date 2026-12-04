```lean
open scoped BigOperators Topology
open Complex Metric Set Filter

theorem cluster_local_logDeriv {f g : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hg : AnalyticAt ℂ g a) (hg0 : g a ≠ 0)
    (he : f =ᶠ[𝓝 a] (fun w => (w - a)^n * g w)) :
    ∀ᶠ w in 𝓝 a, w ≠ a →
      deriv f w / f w = (n : ℂ) / (w - a) + deriv g w / g w := by
  obtain ⟨U, hU, ho, ha⟩ := _root_.mem_nhds_iff.mp he
  filter_upwards [ho.mem_nhds ha, hg.eventually_analyticAt,
    hg.continuousAt.eventually_ne hg0] with w hw haw hn
  intro hwa
  have E : f =ᶠ[𝓝 w] (fun z => (z - a)^n * g z) :=
    Filter.mem_of_superset (ho.mem_nhds hw) hU
  have H := ((((hasDerivAt_id w).sub_const a).pow n).mul
    haw.differentiableAt.hasDerivAt).congr_of_eventuallyEq E
  have hwa' := sub_ne_zero.mpr hwa
  have hv : f w = (w - a)^n * g w := hU hw
  rw [H.deriv, hv]
  cases n <;> simp [id_eq, pow_succ] <;> field_simp [hwa', hn]

theorem cluster_remove_principal (D : Set ℂ) (T : Finset ℂ) (m F : ℂ → ℂ)
    (d : ℂ → ℂ → ℂ)
    (hF : ∀ a ∈ D, a ∉ T → DifferentiableAt ℂ F a)
    (hd : ∀ a ∈ T, DifferentiableAt ℂ (d a) a)
    (he : ∀ a ∈ T, ∀ᶠ w in 𝓝 a, w ≠ a →
      F w = m a / (w - a) + d a w) :
    ∃ L : ℂ → ℂ, (∀ a ∈ D, DifferentiableAt ℂ L a) ∧
      ∀ w ∉ T, F w = L w + ∑ b ∈ T, m b / (w - b) := by
  classical
  let B (U : Finset ℂ) (w : ℂ) := ∑ b ∈ U, m b / (w - b)
  have avoid (U : Finset ℂ) {a : ℂ} (ha : a ∉ U) : ∀ᶠ w in 𝓝 a, w ∉ U :=
    U.finite_toSet.isClosed.isOpen_compl.mem_nhds ha
  have hB (U : Finset ℂ) {a : ℂ} (ha : a ∉ U) : DifferentiableAt ℂ (B U) a := by
    induction U using Finset.induction_on with
    | empty => simp only [B, Finset.sum_empty]; fun_prop
    | @insert b U hb ih =>
      have hn : a - b ≠ 0 := sub_ne_zero.mpr (by
        rintro rfl
        exact ha (Finset.mem_insert_self _ _))
      have hU : a ∉ U := fun h => ha (Finset.mem_insert_of_mem h)
      have hterm : DifferentiableAt ℂ (fun w : ℂ => m b / (w - b)) a := by
        fun_prop (disch := exact hn)
      have hfun : B (insert b U) = (fun w : ℂ => m b / (w - b)) + B U := by
        funext w
        simp only [B, Finset.sum_insert hb, Pi.add_apply]
      rw [hfun]
      exact hterm.add (ih hU)
  let L (w : ℂ) := if w ∈ T then d w w - B (T.erase w) w else F w - B T w
  refine ⟨L, ?_, ?_⟩
  · intro a haD
    by_cases ha : a ∈ T
    · have hne : a ∉ T.erase a := by simp
      have eqL : L =ᶠ[𝓝 a] (fun w => d a w - B (T.erase a) w) := by
        filter_upwards [avoid _ hne, he a ha] with w hw hwF
        by_cases hwa : w = a
        · subst w
          simp only [L, if_pos ha]
        · have hn : w ∉ T := fun h => hw (Finset.mem_erase.mpr ⟨hwa, h⟩)
          have hbs := Finset.sum_erase_add T (fun b => m b / (w - b)) ha
          change B (T.erase a) w + m a / (w - a) = B T w at hbs
          simp only [L, if_neg hn, hwF hwa, ← hbs]
          ring
      exact ((((hd a ha).sub (hB _ hne)).hasDerivAt).congr_of_eventuallyEq eqL).differentiableAt
    · have eqL : L =ᶠ[𝓝 a] (fun w => F w - B T w) := by
        filter_upwards [avoid _ ha] with w hw
        simp only [L, if_neg hw]
      exact ((((hF a haD ha).sub (hB _ ha)).hasDerivAt).congr_of_eventuallyEq eqL).differentiableAt
  · intro w hw
    simp [L, hw, B]

theorem cluster_kernel_cont {c a : ℂ} {R : ℝ} (ha : a ∈ ball c R)
    (m : ℂ) {p : ℂ → ℂ} (hp : ∀ w ∈ closedBall c R, DifferentiableAt ℂ p w) :
    ContinuousOn (fun w => m * ((w - a)⁻¹ * p w)) (sphere c R) := by
  intro w hw
  have hn : w - a ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    exact (not_lt_of_ge (mem_sphere.mp hw).ge) (mem_ball.mp ha)
  have hdiff : DifferentiableAt ℂ (fun z : ℂ => z - a) w :=
    differentiableAt_id.sub_const _
  have hw' := mem_closedBall.mpr (mem_sphere.mp hw).le
  exact (continuousAt_const.mul ((hdiff.continuousAt.inv₀ hn).mul
    (hp w hw').continuousAt)).continuousWithinAt

theorem cluster_circle_principal (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (T : Finset ℂ) (hT : ∀ a ∈ T, a ∈ ball c R)
    (m p : ℂ → ℂ) (hp : ∀ w ∈ closedBall c R, DifferentiableAt ℂ p w) :
    circleIntegral (fun w => ∑ a ∈ T, m a * ((w - a)⁻¹ * p w)) c R =
      (2 * (Real.pi : ℂ) * I) * ∑ a ∈ T, m a * p a := by
  classical
  let K (a w : ℂ) := m a * ((w - a)⁻¹ * p w)
  have hk (a : ℂ) (ha : a ∈ ball c R) : ContinuousOn (K a) (sphere c R) :=
    cluster_kernel_cont ha (m a) hp
  have hi (a : ℂ) (ha : a ∈ ball c R) :
      circleIntegral (K a) c R = (2 * (Real.pi : ℂ) * I) * (m a * p a) := by
    have H := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (f := p) (s := (∅ : Set ℂ)) Set.countable_empty ha
      (fun z hz => (hp z hz).continuousAt.continuousWithinAt)
      (fun z hz => hp z (ball_subset_closedBall hz.1))
    simp only [smul_eq_mul] at H
    dsimp only [K]
    rw [circleIntegral.integral_const_mul, H]
    ring
  change circleIntegral (fun w => ∑ a ∈ T, K a w) c R = _
  induction T using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert a T ha ih =>
    have hTa := hT a (Finset.mem_insert_self _ _)
    have ht (j : ℂ) (hj : j ∈ T) := hT j (Finset.mem_insert_of_mem hj)
    have hsum : ContinuousOn (fun w => ∑ j ∈ T, K j w) (sphere c R) :=
      continuousOn_finsetSum _ (fun j hj => hk j (ht j hj))
    simp only [Finset.sum_insert ha]
    rw [circleIntegral.integral_add ((hk a hTa).circleIntegrable hR)
      (hsum.circleIntegrable hR), hi a hTa, ih ht, mul_add]

theorem cluster_circle_logDeriv {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (f : ℂ → ℂ) (hf : ∀ w ∈ closedBall c R, AnalyticAt ℂ f w)
    (T : Finset ℂ) (hT : ∀ a ∈ T, a ∈ ball c R)
    (hno : ∀ w ∈ closedBall c R, w ∉ T → f w ≠ 0)
    (n : ℂ → ℕ) (g : ℂ → ℂ → ℂ)
    (hg : ∀ a ∈ T, AnalyticAt ℂ (g a) a)
    (hg0 : ∀ a ∈ T, g a a ≠ 0)
    (hfac : ∀ a ∈ T, f =ᶠ[𝓝 a] (fun w => (w - a)^(n a) * g a w))
    (p : ℂ → ℂ) (hp : ∀ w ∈ closedBall c R, DifferentiableAt ℂ p w) :
    circleIntegral (fun w => (deriv f w / f w) * p w) c R =
      (2 * (Real.pi : ℂ) * I) * ∑ a ∈ T, (n a : ℂ) * p a := by
  classical
  let F (w : ℂ) := deriv f w / f w
  let d (a w : ℂ) := deriv (g a) w / g a w
  obtain ⟨L, hL, hsplit⟩ := cluster_remove_principal (closedBall c R) T
    (fun a => (n a : ℂ)) F d
    (fun a ha hn => ((hf a ha).deriv.differentiableAt).div
      (hf a ha).differentiableAt (hno a ha hn))
    (fun a ha => ((hg a ha).deriv.differentiableAt).div
      (hg a ha).differentiableAt (hg0 a ha))
    (fun a ha => cluster_local_logDeriv (hg a ha) (hg0 a ha) (hfac a ha))
  let G (w : ℂ) := ∑ a ∈ T, (n a : ℂ) * ((w - a)⁻¹ * p w)
  have hG : ContinuousOn G (sphere c R) :=
    continuousOn_finsetSum _ (fun a ha => cluster_kernel_cont (hT a ha) (n a : ℂ) hp)
  have hLP (w : ℂ) (hw : w ∈ closedBall c R) :
      DifferentiableAt ℂ (fun z => L z * p z) w := (hL w hw).mul (hp w hw)
  have hLPc : ContinuousOn (fun z => L z * p z) (closedBall c R) :=
    fun w hw => (hLP w hw).continuousAt.continuousWithinAt
  have hzero := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
    hR (s := (∅ : Set ℂ)) Set.countable_empty hLPc
    (fun w hw => hLP w (ball_subset_closedBall hw.1))
  have hcongr : circleIntegral (fun w => F w * p w) c R =
      circleIntegral (fun w => L w * p w + G w) c R := by
    apply circleIntegral.integral_congr hR
    intro w hw
    have hn : w ∉ T := fun ht =>
      (not_lt_of_ge (mem_sphere.mp hw).ge) (mem_ball.mp (hT w ht))
    change F w * p w = L w * p w + G w
    rw [hsplit w hn, add_mul, Finset.sum_mul]
    simp only [G, div_eq_mul_inv, mul_assoc]
  change circleIntegral (fun w => F w * p w) c R = _
  rw [hcongr, circleIntegral.integral_add
    ((hLPc.mono (fun w hw => mem_closedBall.mpr (mem_sphere.mp hw).le)).circleIntegrable hR)
    (hG.circleIntegrable hR), hzero, zero_add]
  exact cluster_circle_principal c hR T hT (fun a => (n a : ℂ)) p hp
```
