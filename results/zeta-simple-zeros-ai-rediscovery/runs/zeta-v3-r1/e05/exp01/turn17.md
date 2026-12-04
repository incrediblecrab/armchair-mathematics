```lean
noncomputable def packetBase (a q : ℂ) : ℂ := 1 / 4 + a + q * Complex.I / 2

noncomputable def packetTop (b q : ℂ) (v : ℝ) : ℂ :=
  5 / 4 + b + (q + (v : ℂ)) * Complex.I / 2

noncomputable def packetQuot (a c : ℂ) (v : ℝ) (q : ℂ) : ℂ :=
  Complex.Gamma (packetTop c q v) / Complex.Gamma (packetBase a q)

noncomputable def packetPair (a b c d : ℂ) (v : ℝ) (q : ℂ) : ℂ :=
  packetQuot a c v q * packetQuot b d v (-q)

set_option maxHeartbeats 1200000 in
private theorem packetQuot_reg {a c q : ℂ} {v : ℝ}
    (hz : ∀ j : ℕ, packetBase a q + (j : ℂ) ≠ 0)
    (hw : ∀ j : ℕ, packetTop c q v + (j : ℂ) ≠ 0) :
    DifferentiableAt ℂ (packetQuot a c v) q := by
  have hz' : ∀ j : ℕ, packetBase a q ≠ -(j : ℂ) :=
    fun j hj => hz j (by rw [hj]; simp)
  have hw' : ∀ j : ℕ, packetTop c q v ≠ -(j : ℂ) :=
    fun j hj => hw j (by rw [hj]; simp)
  have h₁ : DifferentiableAt ℂ (fun p : ℂ => packetTop c p v) q := by
    unfold packetTop
    fun_prop
  have h₂ : DifferentiableAt ℂ (packetBase a) q := by
    unfold packetBase
    fun_prop
  have H₁ := (Complex.differentiableAt_Gamma (packetTop c q v) hw').comp q h₁
  have H₂ := (Complex.differentiableAt_Gamma (packetBase a q) hz').comp q h₂
  have H₃ : (Complex.Gamma ∘ packetBase a) q ≠ 0 := Complex.Gamma_ne_zero hz'
  exact H₁.div H₂ H₃

private theorem analytic_iterated_real_chain {f : ℂ → ℂ} {t : ℝ}
    (hf : AnalyticAt ℂ f (t : ℂ)) (j : ℕ) :
    HasDerivAt (fun x : ℝ => iteratedDeriv j f (x : ℂ))
      (iteratedDeriv (j + 1) f (t : ℂ)) t := by
  have h (n : ℕ) : AnalyticAt ℂ (iteratedDeriv n f) (t : ℂ) := by
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  rw [iteratedDeriv_succ]
  exact (h j).differentiableAt.hasDerivAt.comp_ofReal

set_option maxHeartbeats 1200000 in
theorem packetPair_cauchy
    {C T v t : ℝ} {a b c d : ℂ} (hT : 32 ≤ T) (ht : T ≤ t) (ht' : t ≤ 2*T)
    (ha : ‖a‖ ≤ 1/16) (hb : ‖b‖ ≤ 1/16) (hc : ‖c‖ ≤ 1/16) (hd : ‖d‖ ≤ 1/16)
    (H : ∀ (u w q : ℂ), ‖u‖ ≤ 1/16 → ‖w‖ ≤ 1/16 →
      T/2 ≤ |q.re| → ‖q‖ ≤ 3*T → |q.im| ≤ T / (64*(1+|v|)) →
      (∀ j : ℕ, packetBase u q + (j : ℂ) ≠ 0) ∧
      (∀ j : ℕ, packetTop w q v + (j : ℂ) ≠ 0) ∧ ‖packetQuot u w v q‖ ≤ C)
    (N : ℕ) :
    let F := packetPair a b c d v
    HasDerivAt (fun x : ℝ => iteratedDeriv N F (x : ℂ)) (iteratedDeriv (N+1) F (t : ℂ)) t ∧
    ‖iteratedDeriv N F (t : ℂ)‖ ≤
      (N.factorial : ℝ) * (C*C) / (T / (64*(1+|v|))) ^ N := by
  let R := T / (64 * (1 + |v|))
  let F := packetPair a b c d v
  have hpos : 0 < T := by linarith
  have hR : 0 < R := div_pos hpos (by positivity)
  have hsmall : R ≤ T / 64 := by
    dsimp [R]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith only [mul_nonneg hpos.le (abs_nonneg v)]
  have geom {q : ℂ} (hq : q ∈ Metric.closedBall (t : ℂ) R) :
      T/2 ≤ |q.re| ∧ ‖q‖ ≤ 3*T ∧ |q.im| ≤ R := by
    have hx : ‖q - (t : ℂ)‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hq
    have hre := (Complex.abs_re_le_norm (q - (t : ℂ))).trans hx
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    have hl := (abs_le.mp hre).1
    have him := (Complex.abs_im_le_norm (q - (t : ℂ))).trans hx
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at him
    have hn : ‖q‖ ≤ R + t := by
      calc
        ‖q‖ = ‖(q - (t : ℂ)) + (t : ℂ)‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    exact ⟨(show T/2 ≤ q.re by linarith).trans (le_abs_self _), by linarith, him⟩
  have localPair {q : ℂ} (hq : q ∈ Metric.closedBall (t : ℂ) R) :
      DifferentiableAt ℂ F q ∧ ‖F q‖ ≤ C*C := by
    obtain ⟨hr, hn, hi⟩ := geom hq
    obtain ⟨hz₁, hw₁, h₁⟩ := H a c q ha hc hr hn hi
    obtain ⟨hz₂, hw₂, h₂⟩ := H b d (-q) hb hd (by simpa using hr)
      (by simpa using hn) (by simpa using hi)
    have h₁' := packetQuot_reg (a := a) (c := c) (q := q) (v := v) hz₁ hw₁
    have h₂' := packetQuot_reg (a := b) (c := d) (q := -q) (v := v) hz₂ hw₂
    have hneg : DifferentiableAt ℂ (fun p : ℂ => -p) q := differentiableAt_id.neg
    refine ⟨h₁'.mul (h₂'.comp q hneg), ?_⟩
    change ‖packetQuot a c v q * packetQuot b d v (-q)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)
  have hdiff : DifferentiableOn ℂ F (Metric.ball (t : ℂ) R) := fun _ hq =>
    (localPair (Metric.ball_subset_closedBall hq)).1.differentiableWithinAt
  refine ⟨analytic_iterated_real_chain (f := F) (hdiff.analyticAt (Metric.ball_mem_nhds _ hR)) N, ?_⟩
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le N hR
  · exact ⟨hdiff, fun _ hq => (localPair
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hq)).1.continuousAt.continuousWithinAt⟩
  · intro q hq
    exact (localPair (Metric.sphere_subset_closedBall hq)).2
```
