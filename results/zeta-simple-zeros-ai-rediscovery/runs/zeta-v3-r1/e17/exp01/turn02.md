```lean
namespace GlobalCircle

open Complex Set Metric Filter Topology

noncomputable section

def pairProduct (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) : ℂ :=
  ∏ a ∈ s, (z^2 - a^2)^(m a)

private theorem norm_pairProduct (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    ‖pairProduct s m z‖ = ∏ a ∈ s, ‖z^2 - a^2‖^(m a) := by
  classical
  unfold pairProduct
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.prod_insert ha, norm_mul, norm_pow, ih]

private theorem prod_const_pow (s : Finset ℂ) (m : ℂ → ℕ) (b : ℝ) :
    (∏ a ∈ s, b^(m a)) = b^(∑ a ∈ s, m a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]

private theorem prod_mono (s : Finset ℂ) (f g : ℂ → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    (∏ a ∈ s, f a) ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h₁ (x : ℂ) (hx : x ∈ s) := hf x (Finset.mem_insert_of_mem hx)
    have h₂ (x : ℂ) (hx : x ∈ s) := hfg x (Finset.mem_insert_of_mem hx)
    have h₃ := hfg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul h₃ (ih h₁ h₂) (Finset.prod_nonneg h₁)
      ((hf a (Finset.mem_insert_self a s)).trans h₃)

private theorem norm_half : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by
  norm_num [norm_div]

theorem boundary_lower (s : Finset ℂ) (m : ℂ → ℕ) {R : ℝ}
    (ha : ∀ a ∈ s, ‖a‖ ≤ R) {z : ℂ} (hz : ‖z‖ = 3*R) :
    (8*R^2)^(∑ a ∈ s, m a) ≤ ‖pairProduct s m z‖ := by
  rw [← prod_const_pow s m, norm_pairProduct]
  apply prod_mono
  · intro a _
    positivity
  · intro a has
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have ht := norm_sub_norm_le (z^2) (a^2)
    simp only [norm_pow, hz] at ht
    nlinarith only [ht, mul_self_le_mul_self (norm_nonneg a) (ha a has)]

theorem base_upper (s : Finset ℂ) (m : ℂ → ℕ) {R : ℝ}
    (ha : ∀ a ∈ s, ‖a‖ ≤ R) :
    ‖pairProduct s m (1/2)‖ ≤ (R^2 + 1/4)^(∑ a ∈ s, m a) := by
  rw [← prod_const_pow s m, norm_pairProduct]
  apply prod_mono
  · intro a _
    exact pow_nonneg (norm_nonneg _) _
  · intro a has
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have ht := norm_sub_le ((1/2 : ℂ)^2) (a^2)
    simp only [norm_pow, norm_half] at ht
    nlinarith only [ht, mul_self_le_mul_self (norm_nonneg a) (ha a has)]

set_option maxHeartbeats 1600000 in
private theorem bound_inside_circle {g : ℂ → ℂ} {r C : ℝ} {w : ℂ}
    (hr : 0 < r) (hg : ∀ z, AnalyticAt ℂ g z)
    (hb : ∀ z ∈ sphere (0 : ℂ) r, ‖g z‖ ≤ C)
    (hw : w ∈ ball (0 : ℂ) r) : ‖g w‖ ≤ C := by
  have hdiff : Differentiable ℂ g := fun z => (hg z).differentiableAt
  have hd : DiffContOnCl ℂ g (ball (0 : ℂ) r) :=
    ⟨hdiff.differentiableOn, hdiff.continuous.continuousOn⟩
  have hsub : closure (ball (0 : ℂ) r) ⊆ closedBall 0 r :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hfr : ∀ z ∈ frontier (ball (0 : ℂ) r), ‖g z‖ ≤ C := by
    intro z hz
    apply hb
    rw [frontier, isOpen_ball.interior_eq] at hz
    exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp (hsub hz.1))
      (le_of_not_gt (fun h => hz.2 (mem_ball.mpr h))))
  have hw' : w ∈ closure (ball (0 : ℂ) r) := subset_closure hw
  have hw'' : w ∈ closedBall (0 : ℂ) r := hsub hw'
  have hbd : Bornology.IsBounded (ball (0 : ℂ) r) := isBounded_ball
  have hcp : IsCompact (closure (ball (0 : ℂ) r)) :=
    (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset isClosed_closure hsub
  have hop : IsOpen (ball (0 : ℂ) r) := isOpen_ball
  have hdc : ContinuousOn g (closure (ball (0 : ℂ) r)) := hd.continuousOn
  have hdd : DifferentiableOn ℂ g (ball (0 : ℂ) r) := hdiff.differentiableOn
  have hr' := hr.le
  first
  | exact hd.norm_le_of_forall_mem_frontier_norm_le hbd hfr hw'
  | exact hd.norm_le_of_forall_mem_frontier_norm_le hcp hfr hw'
  | exact hd.norm_le_of_forall_mem_frontier_norm_le hbd hw' hfr
  | exact hd.norm_le_of_forall_mem_frontier_norm_le hcp hw' hfr
  | exact?
  | obtain ⟨v, hv, hl⟩ : ∃ v ∈ sphere (0 : ℂ) r, ‖g w‖ ≤ ‖g v‖ := by exact?
    exact hl.trans (hb v hv)
  | obtain ⟨v, hv, hl⟩ : ∃ v ∈ frontier (ball (0 : ℂ) r), ‖g w‖ ≤ ‖g v‖ := by exact?
    exact hl.trans (hfr v hv)

theorem paired_product_log_bound (s : Finset ℂ) (m : ℂ → ℕ)
    {X G : ℂ → ℂ} {R M : ℝ} (hR : 1 ≤ R)
    (ha : ∀ a ∈ s, ‖a‖ ≤ R) (hG : ∀ z, AnalyticAt ℂ G z)
    (hX : ∀ z, X z = pairProduct s m z * G z) (hbase : X (1/2) = 1)
    (hcirc : ∀ z ∈ sphere (0 : ℂ) (3*R), ‖X z‖ ≤ M) :
    ((∑ a ∈ s, m a : ℕ) : ℝ) * Real.log (8*R^2 / (R^2 + 1/4)) ≤ Real.log M := by
  let n : ℕ := ∑ a ∈ s, m a
  let L : ℝ := 8*R^2
  let U : ℝ := R^2 + 1/4
  have hR' : 0 < R := by linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hcircle (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (3*R)) : ‖G z‖ ≤ M/L^n := by
    apply (le_div_iff₀ (pow_pos hL n)).mpr
    have hn : ‖z‖ = 3*R := by simpa only [mem_sphere, dist_zero_right] using hz
    calc
      ‖G z‖ * L^n ≤ ‖G z‖ * ‖pairProduct s m z‖ :=
        mul_le_mul_of_nonneg_left (boundary_lower s m ha hn) (norm_nonneg _)
      _ = ‖X z‖ := by rw [hX z, norm_mul, mul_comm]
      _ ≤ M := hcirc z hz
  have hw : (1/2 : ℂ) ∈ ball (0 : ℂ) (3*R) := by
    rw [mem_ball, dist_zero_right, norm_half]
    linarith
  have hg := bound_inside_circle (by linarith : 0 < 3*R) hG hcircle hw
  have hprod : 1 ≤ U^n * (M/L^n) := calc
    (1 : ℝ) = ‖X (1/2)‖ := by rw [hbase, norm_one]
    _ = ‖pairProduct s m (1/2)‖ * ‖G (1/2)‖ := by rw [hX (1/2), norm_mul]
    _ ≤ U^n * (M/L^n) :=
      mul_le_mul (base_upper s m ha) hg (norm_nonneg _) (pow_nonneg hU.le _)
  have hm : (L/U)^n ≤ M := by
    rw [div_pow, div_le_iff₀ (pow_pos hU n)]
    have h : 1 ≤ (U^n * M)/L^n := by simpa only [mul_div_assoc] using hprod
    simpa only [one_mul, mul_comm (U^n) M] using (le_div_iff₀ (pow_pos hL n)).mp h
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos (div_pos hL hU) n) hm

theorem pairProduct_punctured (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, pairProduct s m w ≠ 0 := by
  classical
  have avoid (a : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ≠ a := by
    by_cases h : a = z
    · subst a
      exact self_mem_nhdsWithin
    · exact (isOpen_compl_singleton.mem_nhds (show z ∈ ({a} : Set ℂ)ᶜ from h.symm)).filter_mono
        nhdsWithin_le_nhds
  induction s using Finset.induction_on with
  | empty => simp [pairProduct]
  | insert a s ha ih =>
    filter_upwards [avoid a, avoid (-a), ih] with w h₁ h₂ hp
    rw [pairProduct, Finset.prod_insert ha]
    apply mul_ne_zero _ hp
    apply pow_ne_zero
    rw [show w^2 - a^2 = (w-a)*(w+a) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h₁) (fun he => h₂ (by linear_combination he))

theorem global_quotient {X P : ℂ → ℂ}
    (hP : ∀ z, ∀ᶠ w in 𝓝[≠] z, P w ≠ 0)
    (hlocal : ∀ z, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ w in 𝓝 z, X w = P w * g w) :
    ∃ G : ℂ → ℂ, (∀ z, AnalyticAt ℂ G z) ∧ ∀ z, X z = P z * G z := by
  classical
  choose g hg he using hlocal
  let G := fun z : ℂ => g z z
  have hval (z : ℂ) : X z = P z * G z := (he z).self_of_nhds
  refine ⟨G, ?_, hval⟩
  intro z
  apply (hg z).congr
  have hp : ∀ᶠ w in 𝓝[≠] z, g z w = G w := by
    filter_upwards [hP z, (he z).filter_mono nhdsWithin_le_nhds] with w hw hew
    exact mul_left_cancel₀ hw (hew.symm.trans (hval w))
  filter_upwards [eventually_nhdsWithin_iff.mp hp] with w hw
  by_cases h : w = z
  · subst w
    rfl
  · exact hw h

def X (z : ℂ) : ℂ :=
  1 + ((1/2 + z) * (1/2 + z - 1)) * completedRiemannZeta₀ (1/2 + z)

theorem X_base : X (1/2) = 1 := by norm_num [X]

theorem X_analytic (z : ℂ) : AnalyticAt ℂ X z := by
  have hd : Differentiable ℂ completedRiemannZeta₀ := by exact?
  have hs : AnalyticAt ℂ (fun w : ℂ => 1/2+w) z := analyticAt_const.add analyticAt_id
  have hc : AnalyticAt ℂ (fun w : ℂ => completedRiemannZeta₀ (1/2+w)) z := by
    change AnalyticAt ℂ (completedRiemannZeta₀ ∘ (fun w : ℂ => 1/2+w)) z
    apply AnalyticAt.comp
    · exact Complex.analyticAt_iff_eventually_differentiableAt.mpr (Eventually.of_forall hd)
    · exact hs
  exact analyticAt_const.add ((hs.mul (hs.sub analyticAt_const)).mul hc)

theorem X_even (z : ℂ) : X (-z) = X z := by
  have hs (s : ℂ) : completedRiemannZeta₀ (1-s) = completedRiemannZeta₀ s := by exact?
  unfold X
  rw [show 1/2 + -z = 1 - (1/2 + z) by ring, hs]
  ring

end
end GlobalCircle
```
