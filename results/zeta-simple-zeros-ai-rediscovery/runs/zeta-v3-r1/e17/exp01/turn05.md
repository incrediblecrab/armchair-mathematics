```lean
namespace GlobalCircle

open Complex Set Metric Filter Topology MeasureTheory

noncomputable section

def pairProduct (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) : ℂ :=
  ∏ a ∈ s, (z^2 - a^2)^(m a)

private theorem analytic_product (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    AnalyticAt ℂ (pairProduct s m) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show pairProduct ∅ m = fun _ => 1 by funext w; simp [pairProduct]]
    exact analyticAt_const
  | insert a s ha ih =>
    have h : AnalyticAt ℂ (fun w : ℂ => (w^2-a^2)^(m a)) z :=
      (((analyticAt_id.pow 2).sub analyticAt_const).pow _)
    rw [show pairProduct (insert a s) m =
      (fun w : ℂ => (w^2-a^2)^(m a)) * pairProduct s m by
        funext w; simp [pairProduct, ha]]
    exact h.mul ih

theorem pairProduct_punctured (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, pairProduct s m w ≠ 0 := by
  classical
  have avoid (a : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ≠ a := by
    by_cases h : a = z
    · subst a
      exact self_mem_nhdsWithin
    · have h' : ∀ᶠ w in 𝓝 z, w ≠ a :=
        isOpen_compl_singleton.mem_nhds (show z ∈ ({a} : Set ℂ)ᶜ from Ne.symm h)
      exact h'.filter_mono nhdsWithin_le_nhds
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

def HasFactor (F : ℂ → ℂ) (z : ℂ) (m : ℕ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ w in 𝓝 z, F w = (w-z)^m * g w

private theorem factor_reflect {F : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (he : ∀ w, F (-w) = F w) (hf : HasFactor F a m) : HasFactor F (-a) m := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hn : AnalyticAt ℂ (fun w : ℂ => -w) (-a) := analyticAt_id.neg
  have hg' : AnalyticAt ℂ g (-(-a)) := by simpa using hg
  have hc : AnalyticAt ℂ (fun w : ℂ => g (-w)) (-a) := hg'.comp hn
  refine ⟨fun w => (-1)^m * g (-w), analyticAt_const.mul hc, ?_⟩
  have ht : Tendsto (fun w : ℂ => -w) (𝓝 (-a)) (𝓝 a) := by
    simpa using hn.continuousAt.tendsto
  filter_upwards [ht.eventually hfg] with w hw
  change F (-w) = (-w-a)^m * g (-w) at hw
  rw [← he w, hw, show -w-a = (-1)*(w- -a) by ring, mul_pow]
  ring

private theorem eq_or_neg_of_sq {x y : ℂ} (h : x^2 = y^2) : x = y ∨ x = -y := by
  have hp : (x-y)*(x+y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hp with he | he
  · exact Or.inl (sub_eq_zero.mp he)
  · exact Or.inr (by linear_combination he)

theorem divide_pairs (s : Finset ℂ) (m : ℂ → ℕ) {F : ℂ → ℂ}
    (hF : ∀ z, AnalyticAt ℂ F z) (he : ∀ z, F (-z) = F z)
    (hpos : ∀ a ∈ s, 0 < a.im) (hfac : ∀ a ∈ s, HasFactor F a (m a)) :
    ∃ G : ℂ → ℂ, (∀ z, AnalyticAt ℂ G z) ∧ ∀ z, F z = pairProduct s m z * G z := by
  classical
  apply global_quotient (pairProduct_punctured s m)
  intro z
  by_cases hex : ∃ a ∈ s, z^2 = a^2
  · obtain ⟨a, ha, hsq⟩ := hex
    have hor := eq_or_neg_of_sq hsq
    have hff : HasFactor F z (m a) := hor.elim
      (fun h => h ▸ hfac a ha) (fun h => h ▸ factor_reflect he (hfac a ha))
    obtain ⟨g, hg, hfg⟩ := hff
    let D : ℂ → ℂ := fun w => (w+z)^(m a) * pairProduct (s.erase a) m w
    have hd : AnalyticAt ℂ D z :=
      (((analyticAt_id.add analyticAt_const).pow _).mul (analytic_product _ _ _))
    have hz : z ≠ 0 := by
      intro h
      have hp := hpos a ha
      rcases hor with e | e <;> rw [h] at e <;>
        have hh := congrArg Complex.im e <;> simp at hh <;> linarith
    have hu : D z ≠ 0 := by
      apply mul_ne_zero (pow_ne_zero _ (fun h => hz (by linear_combination h / 2)))
      apply Finset.prod_ne_zero_iff.mpr
      intro b hb
      obtain ⟨hne, hbs⟩ := Finset.mem_erase.mp hb
      apply pow_ne_zero
      intro h
      have hba := eq_or_neg_of_sq ((sub_eq_zero.mp h).symm.trans hsq)
      rcases hba with e | e
      · exact hne e
      · have hbpos := hpos b hbs
        have hapos := hpos a ha
        rw [e, Complex.neg_im] at hbpos
        linarith
    have hid (w : ℂ) : pairProduct s m w = (w-z)^(m a)*D w := by
      have hp := Finset.mul_prod_erase s (fun b : ℂ => (w^2-b^2)^(m b)) ha
      change (∏ b ∈ s, (w^2-b^2)^(m b)) = _
      rw [← hp, ← hsq, show w^2-z^2 = (w-z)*(w+z) by ring, mul_pow]
      dsimp [D, pairProduct]
      ring
    refine ⟨fun w => g w / D w, hg.div hd hu, ?_⟩
    filter_upwards [hfg, hd.continuousAt.eventually_ne hu] with w hw hn
    rw [hw, hid]
    field_simp [hn]
  · have hn : pairProduct s m z ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro a ha
      exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => hex ⟨a, ha, h⟩))
    have hp := analytic_product s m z
    refine ⟨fun w => F w / pairProduct s m w, (hF z).div hp hn, ?_⟩
    filter_upwards [hp.continuousAt.eventually_ne hn] with w hw
    field_simp [hw]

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

private theorem norm_half : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num [norm_div]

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

private theorem bound_inside_circle {g : ℂ → ℂ} {r C : ℝ} {w : ℂ}
    (hg : ∀ z, AnalyticAt ℂ g z)
    (hb : ∀ z ∈ sphere (0 : ℂ) r, ‖g z‖ ≤ C)
    (hw : w ∈ ball (0 : ℂ) r) : ‖g w‖ ≤ C := by
  have hdiff : Differentiable ℂ g := fun z => (hg z).differentiableAt
  have hd : DiffContOnCl ℂ g (ball (0 : ℂ) r) :=
    ⟨hdiff.differentiableOn, hdiff.continuous.continuousOn⟩
  have hsub : closure (ball (0 : ℂ) r) ⊆ closedBall 0 r :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd _ (subset_closure hw)
  intro z hz
  apply hb
  rw [frontier, isOpen_ball.interior_eq] at hz
  exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp (hsub hz.1))
    (le_of_not_gt (fun h => hz.2 (mem_ball.mpr h))))

theorem paired_product_log_bound (s : Finset ℂ) (m : ℂ → ℕ)
    {X G : ℂ → ℂ} {R M : ℝ} (hR : 1 ≤ R)
    (ha : ∀ a ∈ s, ‖a‖ ≤ R) (hG : ∀ z, AnalyticAt ℂ G z)
    (hX : ∀ z, X z = pairProduct s m z * G z) (hbase : X (1/2) = 1)
    (hcirc : ∀ z ∈ sphere (0 : ℂ) (3*R), ‖X z‖ ≤ M) :
    ((∑ a ∈ s, m a : ℕ) : ℝ) * Real.log (8*R^2 / (R^2 + 1/4)) ≤ Real.log M := by
  let n : ℕ := ∑ a ∈ s, m a
  let L : ℝ := 8*R^2
  let U : ℝ := R^2 + 1/4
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
  have hg := bound_inside_circle hG hcircle hw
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

def X (z : ℂ) : ℂ :=
  1 + ((1/2 + z) * (1/2 + z - 1)) * completedRiemannZeta₀ (1/2 + z)

theorem X_base : X (1/2) = 1 := by norm_num [X]

theorem X_analytic (z : ℂ) : AnalyticAt ℂ X z := by
  have hs : AnalyticAt ℂ (fun w : ℂ => 1/2+w) z := analyticAt_const.add analyticAt_id
  have hc : AnalyticAt ℂ (fun w : ℂ => completedRiemannZeta₀ (1/2+w)) z := by
    change AnalyticAt ℂ (completedRiemannZeta₀ ∘ (fun w : ℂ => 1/2+w)) z
    apply AnalyticAt.comp
    · exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (Eventually.of_forall differentiable_completedZeta₀)
    · exact hs
  exact analyticAt_const.add ((hs.mul (hs.sub analyticAt_const)).mul hc)

theorem X_even (z : ℂ) : X (-z) = X z := by
  unfold X
  rw [show 1/2 + -z = 1 - (1/2 + z) by ring, completedRiemannZeta₀_one_sub]
  ring

private theorem analytic_hasFactor {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) :
    HasFactor f ρ (analyticOrderAt f ρ).toNat := by
  by_cases ht : analyticOrderAt f ρ = ⊤
  · exact ⟨f, hf, by simp [ht]⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℕ∞) = analyticOrderAt f ρ :=
    WithTop.ne_top_iff_exists.mp ht
  obtain ⟨g, hg, _, he⟩ := hf.analyticOrderAt_eq_natCast.mp hk.symm
  exact ⟨g, hg, by simpa only [← hk, ENat.toNat_natCast, smul_eq_mul] using he⟩

private theorem factor_shift_mul {F f U : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (hf : HasFactor f (1/2+a) m) (hu : AnalyticAt ℂ U a)
    (he : ∀ᶠ w in 𝓝 a, F w = U w * f (1/2+w)) : HasFactor F a m := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hs : AnalyticAt ℂ (fun w : ℂ => 1/2+w) a := analyticAt_const.add analyticAt_id
  have hc : AnalyticAt ℂ (fun w : ℂ => g (1/2+w)) a := hg.comp hs
  refine ⟨_, hu.mul hc, ?_⟩
  filter_upwards [he, hs.continuousAt.tendsto.eventually hfg] with w hw hw'
  change f (1/2+w) = (1/2+w-(1/2+a))^m*g (1/2+w) at hw'
  rw [hw, hw', show 1/2+w-(1/2+a) = w-a by ring]
  change _ = _ * (U w * g (1/2+w))
  ring

private theorem gammaR_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gammaℝ s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hev : ∀ᶠ y : ℂ in 𝓝 s, 0 < y.re :=
    Complex.continuous_re.continuousAt.tendsto.eventually (lt_mem_nhds hs)
  filter_upwards [hev] with y hy
  have hy2 : 0 < (y/2).re := by
    first | simpa using half_pos hy | norm_num [Complex.div_re, Complex.normSq_apply] <;> linarith
  have hn (n : ℕ) : y/2 ≠ -(n : ℂ) := by
    intro he
    rw [he] at hy2
    have hneg : (n : ℝ) < 0 := by simpa using hy2
    exact (not_lt_of_ge (Nat.cast_nonneg n)) hneg
  have hgamma : DifferentiableAt ℂ Gamma (y/2) := by
    first | exact differentiableAt_Gamma _ hn | exact differentiableAt_Gamma hn | exact?
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsl : (Real.pi : ℂ) ∈ Complex.slitPlane := Or.inl Real.pi_pos
  unfold Complex.Gammaℝ
  apply DifferentiableAt.mul
  · first
    | fun_prop (disch := assumption)
    | simp only [Complex.cpow_def, if_neg hπ]; fun_prop
  · apply DifferentiableAt.comp y hgamma
    fun_prop

theorem X_eq_strip (w : ℂ) (h₀ : 0 < (1/2+w).re) (h₁ : (1/2+w).re < 1) :
    X w = (((1/2+w) * (1/2+w-1)) * Gammaℝ (1/2+w)) * riemannZeta (1/2+w) := by
  let s : ℂ := 1/2+w
  change 0 < s.re at h₀
  change s.re < 1 at h₁
  change 1 + (s*(s-1))*completedRiemannZeta₀ s =
    ((s*(s-1))*Gammaℝ s)*riemannZeta s
  have hs₀ : s ≠ 0 := by intro he; simp [he] at h₀
  have hs₁ : 1-s ≠ 0 := by intro he; simp [← sub_eq_zero.mp he] at h₁
  rw [riemannZeta_def_of_ne_zero hs₀, completedRiemannZeta_eq]
  field_simp [Gammaℝ_ne_zero_of_re_pos h₀, hs₀, hs₁] <;> ring

theorem X_factor (a : ℂ) (h₀ : 0 < (1/2+a).re) (h₁ : (1/2+a).re < 1) :
    HasFactor X a (zetaZeroOrder (1/2+a)) := by
  have hne : 1/2+a ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at h₁
    exact lt_irrefl _ h₁
  have hev : ∀ᶠ y : ℂ in 𝓝 (1/2+a), y ≠ 1 :=
    isOpen_compl_singleton.mem_nhds (show 1/2+a ∈ ({1} : Set ℂ)ᶜ from hne)
  have hz : AnalyticAt ℂ riemannZeta (1/2+a) :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (hev.mono (fun _ hy => differentiableAt_riemannZeta hy))
  have hs : AnalyticAt ℂ (fun w : ℂ => 1/2+w) a := analyticAt_const.add analyticAt_id
  have hg : AnalyticAt ℂ (fun w : ℂ => Gammaℝ (1/2+w)) a := (gammaR_analytic h₀).comp hs
  apply factor_shift_mul (analytic_hasFactor hz)
    (U := fun w => ((1/2+w)*(1/2+w-1))*Gammaℝ (1/2+w))
    ((hs.mul (hs.sub analyticAt_const)).mul hg)
  have ht : Tendsto (fun w : ℂ => (1/2+w).re) (𝓝 a) (𝓝 (1/2+a).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hs.continuousAt.tendsto
  filter_upwards [ht.eventually (lt_mem_nhds h₀), ht.eventually (gt_mem_nhds h₁)] with w hw₀ hw₁
  exact X_eq_strip w hw₀ hw₁

private theorem count_finset (T : ℝ) :
    ∃ S : Finset ℂ, (∀ ρ ∈ S, ρ ∈ nontrivialZerosUpTo T) ∧
      zeroCount T = ∑ ρ ∈ S, zetaZeroOrder ρ := by
  classical
  let f := (nontrivialZerosUpTo T).indicator zetaZeroOrder
  have hc : zeroCount T = ∑ᶠ z, f z := by simp only [zeroCount, finsum_mem_def, f]
  by_cases hf : (Function.support f).Finite
  · have hs (ρ : ℂ) (hr : ρ ∈ hf.toFinset) : ρ ∈ nontrivialZerosUpTo T := by
      by_contra hn
      exact (show f ρ ≠ 0 from hf.mem_toFinset.mp hr) (by simp [f, hn])
    refine ⟨hf.toFinset, hs, ?_⟩
    rw [hc, finsum_eq_sum_of_support_subset f (s := hf.toFinset) (by simp)]
    exact Finset.sum_congr rfl fun ρ hr => Set.indicator_of_mem (hs ρ hr) _
  · exact ⟨∅, by simp, by simp [hc, finsum_of_not_hasFiniteSupport hf]⟩

private theorem shifted_norm {ρ : ℂ} {T : ℝ} (hρ : ρ ∈ nontrivialZerosUpTo T) :
    ‖ρ-1/2‖ ≤ T+1 := by
  obtain ⟨⟨_, hr₀, hr₁⟩, hi₀, hi₁⟩ := hρ
  have h (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
    calc
      ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ)*I‖ := by rw [Complex.re_add_im]
      _ ≤ _ := (norm_add_le _ _).trans_eq (by simp [Real.norm_eq_abs])
  have hb := h (ρ-1/2)
  have hre : (ρ-1/2).re = ρ.re-1/2 := by norm_num [Complex.sub_re]
  have him : (ρ-1/2).im = ρ.im := by norm_num [Complex.sub_im]
  rw [hre, him, abs_of_pos hi₀] at hb
  have ha : |ρ.re-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

theorem zeroCount_circle {T M : ℝ} (hT : 0 ≤ T)
    (hM : ∀ z ∈ sphere (0 : ℂ) (3*(T+1)), ‖X z‖ ≤ M) :
    (zeroCount T : ℝ) * Real.log (8*(T+1)^2 / ((T+1)^2 + 1/4)) ≤ Real.log M := by
  classical
  obtain ⟨S, hS, hcount⟩ := count_finset T
  let e : ℂ ↪ ℂ := ⟨fun ρ => ρ-1/2, fun x y h => by
    change x-1/2 = y-1/2 at h
    linear_combination h⟩
  let m := fun a : ℂ => zetaZeroOrder (1/2+a)
  have he (ρ : ℂ) : 1/2+e ρ = ρ := by change 1/2+(ρ-1/2) = ρ; ring
  have hs : (∑ a ∈ S.map e, m a) = zeroCount T := by
    rw [hcount, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro ρ _
    change zetaZeroOrder (1/2+e ρ) = zetaZeroOrder ρ
    rw [he]
  have hpos : ∀ a ∈ S.map e, 0 < a.im := by
    intro a ha
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp ha
    change 0 < (ρ-1/2).im
    simpa [Complex.sub_im] using (hS ρ hρ).2.1
  have hfac : ∀ a ∈ S.map e, HasFactor X a (m a) := by
    intro a ha
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp ha
    apply X_factor <;> rw [he]
    · exact (hS ρ hρ).1.2.1
    · exact (hS ρ hρ).1.2.2
  obtain ⟨G, hG, hX⟩ := divide_pairs _ _ X_analytic X_even hpos hfac
  have ha : ∀ a ∈ S.map e, ‖a‖ ≤ T+1 := by
    intro a ha
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp ha
    exact shifted_norm (hS ρ hρ)
  simpa only [hs] using
    paired_product_log_bound _ m (by linarith : 1 ≤ T+1) ha hG hX X_base hM

theorem zeroCount_circle_max {T : ℝ} (hT : 0 ≤ T) :
    ∃ z ∈ sphere (0 : ℂ) (3*(T+1)),
      (∀ w ∈ sphere (0 : ℂ) (3*(T+1)), ‖X w‖ ≤ ‖X z‖) ∧
      (zeroCount T : ℝ) * Real.log (8*(T+1)^2 / ((T+1)^2 + 1/4)) ≤
        Real.log ‖X z‖ := by
  let r : ℝ := 3*(T+1)
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hs : (sphere (0 : ℂ) r).Nonempty := by
    refine ⟨(r : ℂ), mem_sphere.mpr ?_⟩
    simp [Real.norm_eq_abs, abs_of_nonneg hr]
  have hc : Continuous X := (show Differentiable ℂ X from
    fun z => (X_analytic z).differentiableAt).continuous
  obtain ⟨z, hz, hm⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn hs hc.norm.continuousOn
  have hb : ∀ w ∈ sphere (0 : ℂ) r, ‖X w‖ ≤ ‖X z‖ := by
    intro w hw
    first | exact hm hw | exact hm w hw | exact (isMaxOn_iff.mp hm) w hw
  exact ⟨z, hz, hb, zeroCount_circle hT hb⟩

theorem denominator_of_circle_growth (C : ℝ)
    (hg : ∀ᶠ T : ℝ in atTop, ∀ z ∈ sphere (0 : ℂ) (3*(T+1)),
      ‖X z‖ ≤ Real.exp ((3/2)*T*Real.log T + C*T)) :
    ∀ᶠ T : ℝ in atTop, (zeroCount T : ℝ) ≤ (3/4)*T*Real.log T := by
  let L : ℝ := Real.log (15/2)
  have he : Real.exp 2 < 15/2 := by
    have hu : Real.exp 1 < 273/100 := Real.exp_one_lt_d9.trans (by norm_num)
    have hv := mul_self_lt_mul_self (Real.exp_pos 1).le hu
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    linarith only [hv]
  have hL : 2 < L := by simpa only [L, Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) he
  let d : ℝ := (3/4)*L - 3/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hel : ∀ᶠ T : ℝ in atTop, C/d ≤ Real.log T :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (C/d))
  filter_upwards [hg, hel, eventually_ge_atTop (1:ℝ)] with T hb ht hT
  have ht₀ : 0 ≤ T := by linarith
  have hr : 15/2 ≤ 8*(T+1)^2 / ((T+1)^2 + 1/4) := by
    apply (le_div_iff₀ (by positivity : 0 < (T+1)^2 + 1/4)).mpr
    nlinarith only [sq_nonneg (T-1), hT]
  have hl : L ≤ Real.log (8*(T+1)^2 / ((T+1)^2 + 1/4)) :=
    Real.log_le_log (by norm_num) hr
  have h := zeroCount_circle ht₀ hb
  rw [Real.log_exp] at h
  have hcmp : (zeroCount T : ℝ)*L ≤ ((3/4)*T*Real.log T)*L := calc
    _ ≤ _ := (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans h
    _ ≤ (3/2)*T*Real.log T + (Real.log T*d)*T :=
      add_le_add_left (mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp ht) ht₀) _
    _ = _ := by dsimp [d]; ring
  by_contra! hn
  exact (not_lt_of_ge hcmp) (mul_lt_mul_of_pos_right hn (by linarith : 0 < L))

def thetaTail (x : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-Real.pi * ((n:ℝ)+1)^2 * x)

theorem thetaTail_le {x : ℝ} (hx : 1 ≤ x) :
    thetaTail x ≤ Real.exp (-x) * (1-Real.exp (-1))⁻¹ := by
  have hx₀ : 0 ≤ x := by linarith
  have hπ : 1 ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have hpow (n : ℕ) : Real.exp (-(n:ℝ)) = (Real.exp (-1))^n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, show -((k:ℝ)+1) = -(k:ℝ)+(-1) by ring, Real.exp_add, ih, pow_succ]
  have hterm (n : ℕ) : Real.exp (-Real.pi * ((n:ℝ)+1)^2 * x) ≤
      Real.exp (-x) * (Real.exp (-1))^n := by
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have hb : (n:ℝ)+1 ≤ ((n:ℝ)+1)^2 := by nlinarith only [sq_nonneg (n:ℝ), hn]
    have hx' : x+(n:ℝ) ≤ Real.pi*((n:ℝ)+1)^2*x := calc
      _ ≤ ((n:ℝ)+1)*x := by nlinarith only [mul_nonneg hn (sub_nonneg.mpr hx)]
      _ ≤ ((n:ℝ)+1)^2*x := mul_le_mul_of_nonneg_right hb hx₀
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (sq_nonneg _) hπ) hx₀
    rw [← hpow, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hx']
  have hr : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have H := (hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le hr).mul_left (Real.exp (-x))
  exact hasSum_le hterm
    (Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hterm H.summable).hasSum H

theorem mellin_majorant {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    Real.exp (-x) * x^p ≤ Real.exp (p*Real.log (2*p)) * Real.exp (-x/2) := by
  rw [Real.rpow_def_of_pos hx, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₂ : 0 < 2*p := by positivity
  have hl := Real.log_le_sub_one_of_pos (div_pos hx h₂)
  rw [Real.log_div hx.ne' h₂.ne'] at hl
  have hm := mul_le_mul_of_nonneg_left hl hp.le
  rw [show p*(x/(2*p)-1) = x/2-p by field_simp [hp.ne'] <;> ring] at hm
  linarith only [hm, hp]

private theorem exp_half_mass :
    (∫ x : ℝ in Ioi 1, Real.exp (-x/2)) = 2*Real.exp (-1/2) := by
  let g := fun x : ℝ => (-2)*Real.exp (-x/2)
  have hc : Continuous g := by dsimp [g]; fun_prop
  have hd (x : ℝ) : HasDerivAt g (Real.exp (-x/2)) x := by
    have h₁ : HasDerivAt (fun y : ℝ => -y/2) (-(1:ℝ)/2) x :=
      (hasDerivAt_id x).neg.div_const 2
    convert h₁.exp.const_mul (-2:ℝ) using 1 <;> first | rfl | ring
  have h₁ : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have h₂ : Tendsto (fun x : ℝ => -(x/2)) atTop atBot := tendsto_neg_atTop_atBot.comp h₁
  have h₃ : Tendsto (fun x : ℝ => Real.exp (-x/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using Real.tendsto_exp_atBot.comp h₂
  have hlim : Tendsto g atTop (𝓝 0) := by simpa only [mul_zero, g] using h₃.const_mul (-2:ℝ)
  calc
    _ = 0 - g 1 := integral_Ioi_of_hasDerivAt_of_nonneg hc.continuousWithinAt
      (fun x _ => hd x) (fun x _ => (Real.exp_pos _).le) hlim
    _ = _ := by dsimp [g]; ring

theorem theta_mellin_le {p : ℝ} (hp : 0 < p) :
    (∫ x : ℝ in Ioi 1, thetaTail x*x^p) ≤
      ((1-Real.exp (-1))⁻¹ * Real.exp (p*Real.log (2*p))) * (2*Real.exp (-1/2)) := by
  let C : ℝ := (1-Real.exp (-1))⁻¹
  let D : ℝ := C*Real.exp (p*Real.log (2*p))
  have hC : 0 ≤ C := inv_nonneg.mpr (by
    have h : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith)
  have hmaj (x : ℝ) (hx : 1 < x) : thetaTail x*x^p ≤ D*Real.exp (-x/2) := calc
    _ ≤ (Real.exp (-x)*C)*x^p := mul_le_mul_of_nonneg_right (thetaTail_le hx.le)
      (Real.rpow_nonneg (by linarith) _)
    _ = C*(Real.exp (-x)*x^p) := by ring
    _ ≤ C*(Real.exp (p*Real.log (2*p))*Real.exp (-x/2)) :=
      mul_le_mul_of_nonneg_left (mellin_majorant hp (by linarith)) hC
    _ = _ := by dsimp [D]; ring
  have hI : IntegrableOn (fun x : ℝ => Real.exp (-x/2)) (Ioi 1) := by
    by_contra hn
    have he := exp_half_mass
    rw [integral_undef hn] at he
    linarith only [he, Real.exp_pos (-(1:ℝ)/2)]
  have hD : IntegrableOn (fun x : ℝ => D*Real.exp (-x/2)) (Ioi 1) :=
    hI.const_mul D
  by_cases h : IntegrableOn (fun x : ℝ => thetaTail x*x^p) (Ioi 1)
  · calc
      _ ≤ ∫ x : ℝ in Ioi 1, D*Real.exp (-x/2) :=
        setIntegral_mono_on h hD measurableSet_Ioi hmaj
      _ = _ := by rw [integral_const_mul, exp_half_mass]
  · rw [integral_undef h]
    change 0 ≤ (C*Real.exp _)*(2*Real.exp _)
    positivity

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

end
end GlobalCircle
```
