```lean
namespace RepeatedDivision

theorem analytic_jet {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k g) z := by
  induction k with
  | zero => simpa using hg
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem jet_deriv {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (k : ℕ) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k+1) g z) z := by
  rw [iteratedDeriv_succ]
  exact (analytic_jet hg k).differentiableAt.hasDerivAt

theorem linear_factor_jet {g : ℂ → ℂ} (hg : ∀ z, AnalyticAt ℂ g z) (r : ℂ) (k : ℕ) :
    iteratedDeriv (k+1) (fun w : ℂ => (w-r)*g w) =
      fun w => (w-r)*iteratedDeriv (k+1) g w + ((k : ℂ)+1)*iteratedDeriv k g w := by
  have ht (z : ℂ) : HasDerivAt (fun w : ℂ => w-r) 1 z := by
    simpa using (hasDerivAt_id z).sub_const r
  induction k with
  | zero =>
    funext z
    simp only [Nat.zero_add, iteratedDeriv_one, iteratedDeriv_zero]
    exact ((ht z).mul (hg z).differentiableAt.hasDerivAt).deriv.trans (by push_cast; ring)
  | succ k ih =>
    funext z
    have H := (((ht z).mul (jet_deriv (hg z) (k+1))).add
      ((jet_deriv (hg z) k).const_mul ((k : ℂ)+1))).deriv
    rw [iteratedDeriv_succ (n := k+1), ih]
    exact H.trans (by push_cast; ring)

private theorem integrand_cont {g : ℂ → ℂ} (hg : ∀ w, AnalyticAt ℂ g w)
    (r z : ℂ) (k : ℕ) :
    Continuous (fun t : ℝ => (t : ℂ)^k *
      iteratedDeriv (k+1) (fun w : ℂ => (w-r)*g w) (r+(t:ℂ)*(z-r))) := by
  have hf (w : ℂ) : AnalyticAt ℂ (fun x : ℂ => (x-r)*g x) w :=
    (analyticAt_id.sub analyticAt_const).mul (hg w)
  have hj : Continuous (iteratedDeriv (k+1) (fun w : ℂ => (w-r)*g w)) :=
    continuous_iff_continuousAt.mpr fun w => (analytic_jet (hf w) _).continuousAt
  have hp : Continuous (fun t : ℝ => r+(t:ℂ)*(z-r)) := by fun_prop
  exact (Complex.continuous_ofReal.pow k).mul (hj.comp hp)

theorem division_integral {g : ℂ → ℂ} (hg : ∀ w, AnalyticAt ℂ g w)
    (r z : ℂ) (k : ℕ) :
    (∫ t : ℝ in 0..1, (t : ℂ)^k *
      iteratedDeriv (k+1) (fun w : ℂ => (w-r)*g w) (r+(t:ℂ)*(z-r))) =
      iteratedDeriv k g z := by
  have ha (t : ℂ) : HasDerivAt (fun v : ℂ => r+v*(z-r)) (z-r) t := by
    simpa using (((hasDerivAt_id t).mul_const (z-r)).const_add r)
  have hd (t : ℝ) : HasDerivAt
      (fun u : ℝ => (u:ℂ)^(k+1)*iteratedDeriv k g (r+(u:ℂ)*(z-r)))
      ((t:ℂ)^k*iteratedDeriv (k+1) (fun w : ℂ => (w-r)*g w) (r+(t:ℂ)*(z-r))) t := by
    have H := ((hasDerivAt_pow (k+1) (t:ℂ)).mul
      ((jet_deriv (hg _) k).comp (t:ℂ) (ha t))).comp_ofReal
    convert H using 1 <;> first | rfl |
      (rw [linear_factor_jet hg r k]; simp [pow_succ] <;> ring)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => hd t) ((integrand_cont hg r z k).intervalIntegrable 0 1)
  simpa [show r+(z-r)=z by ring] using H

theorem division_bound {g : ℂ → ℂ} (hg : ∀ w, AnalyticAt ℂ g w)
    (r z : ℂ) (k : ℕ) (M : ℝ)
    (hM : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖iteratedDeriv (k+1) (fun w : ℂ => (w-r)*g w) (r+(t:ℂ)*(z-r))‖ ≤ M) :
    ‖iteratedDeriv k g z‖ ≤ M/((k:ℝ)+1) := by
  calc
    _ = ‖∫ t : ℝ in 0..1, (t:ℂ)^k *
        iteratedDeriv (k+1) (fun w : ℂ => (w-r)*g w) (r+(t:ℂ)*(z-r))‖ := by
      rw [division_integral hg r z k]
    _ ≤ _ := intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ) ≤ 1)
    _ ≤ ∫ t : ℝ in 0..1, t^k*M := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((integrand_cont hg r z k).norm.intervalIntegrable 0 1)
        (((continuous_id.pow k).mul continuous_const).intervalIntegrable 0 1)
      intro t ht
      simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        using mul_le_mul_of_nonneg_left (hM t ht) (pow_nonneg ht.1 k)
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_pow]; simp <;> ring

theorem factor_dslope {f : ℂ → ℂ} {r : ℂ} (hr : f r = 0) :
    f = fun z => (z-r)*dslope f r z := by
  funext z
  have h : (z-r) • dslope f r z = f z - f r := sub_smul_dslope f r z
  simpa [smul_eq_mul, hr] using h.symm

noncomputable def withFactors : List ℂ → (ℂ → ℂ) → ℂ → ℂ
  | [], g => g
  | r :: L, g => fun w => (w-r) * withFactors L g w

theorem analytic_withFactors (L : List ℂ) {g : ℂ → ℂ} (hg : ∀ w, AnalyticAt ℂ g w) :
    ∀ w, AnalyticAt ℂ (withFactors L g) w := by
  induction L with
  | nil => exact hg
  | cons r L ih =>
    intro w
    have ht : AnalyticAt ℂ (fun z : ℂ => z-r) w := analyticAt_id.sub analyticAt_const
    exact ht.mul (ih w)

theorem quotient_factorial (L : List ℂ) {g : ℂ → ℂ} (hg : ∀ w, AnalyticAt ℂ g w)
    {S : Set ℂ}
    (hseg : ∀ r ∈ S, ∀ z ∈ S, ∀ t ∈ Set.Icc (0:ℝ) 1, r+(t:ℂ)*(z-r) ∈ S) :
    ∀ M : ℝ, (∀ r ∈ L, r ∈ S) →
      (∀ w ∈ S, ‖iteratedDeriv L.length (withFactors L g) w‖ ≤ M) →
      ∀ z ∈ S, (L.length.factorial : ℝ) * ‖g z‖ ≤ M := by
  induction L with
  | nil =>
    intro M _ hM
    simpa [withFactors] using hM
  | cons r L ih =>
    intro M hL hM z hz
    have hshort (w : ℂ) (hw : w ∈ S) :
        ‖iteratedDeriv L.length (withFactors L g) w‖ ≤ M/((L.length:ℝ)+1) := by
      apply division_bound (analytic_withFactors L hg) r w L.length M
      intro t ht
      exact hM _ (hseg r (hL r (by simp)) w hw t ht)
    have h := ih _ (fun x hx => hL x (List.mem_cons_of_mem _ hx)) hshort z hz
    have h' := (le_div_iff₀ (by positivity : 0 < (L.length:ℝ)+1)).mp h
    calc
      _ = ((L.length.factorial:ℝ)*‖g z‖)*((L.length:ℝ)+1) := by
        simp only [List.length_cons, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        ring
      _ ≤ M := h'

theorem norm_withFactors (L : List ℂ) (g : ℂ → ℂ) (z : ℂ) :
    ‖withFactors L g z‖ = ‖(L.map (fun r => z-r)).prod‖ * ‖g z‖ := by
  induction L with
  | nil => simp [withFactors]
  | cons r L ih => simp [withFactors, norm_mul, ih, mul_assoc]

private theorem order_product {a b : ℂ → ℂ} {w : ℂ}
    (ha : AnalyticAt ℂ a w) (hb : AnalyticAt ℂ b w) :
    analyticOrderAt (fun v => a v*b v) w = analyticOrderAt a w + analyticOrderAt b w := by
  first
  | exact ha.analyticOrderAt_mul hb
  | exact analyticOrderAt_mul ha hb
  | exact ha.analyticOrderAt_smul hb
  | exact?

theorem extract_factors (L : List ℂ) :
    ∀ f : ℂ → ℂ, (∀ w, AnalyticAt ℂ f w) →
      (∀ w ∈ L, (L.count w : ℕ∞) ≤ analyticOrderAt f w) →
      ∃ g : ℂ → ℂ, (∀ w, AnalyticAt ℂ g w) ∧ f = withFactors L g := by
  classical
  induction L with
  | nil =>
    intro f hf _
    exact ⟨f, hf, rfl⟩
  | cons r L ih =>
    intro f hf hcount
    have hfr : f r = 0 := by
      by_contra hn
      have ho : analyticOrderAt f r = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hn)
      have hc := hcount r (by simp)
      rw [ho] at hc
      have hbad : (r::L).count r ≤ 0 := by exact_mod_cast hc
      simpa using hbad
    have hfac := factor_dslope hfr
    have hq (w : ℂ) := (hf w).dslope r
    have hlin (w : ℂ) : AnalyticAt ℂ (fun v : ℂ => v-r) w :=
      analyticAt_id.sub analyticAt_const
    have horder (w : ℂ) : analyticOrderAt f w =
        analyticOrderAt (fun v : ℂ => v-r) w + analyticOrderAt (dslope f r) w :=
      (congrArg (fun F : ℂ → ℂ => analyticOrderAt F w) hfac).trans
        (order_product (hlin w) (hq w))
    have hremaining (w : ℂ) (hw : w ∈ L) :
        (L.count w : ℕ∞) ≤ analyticOrderAt (dslope f r) w := by
      have hc := hcount w (List.mem_cons_of_mem _ hw)
      rw [horder w] at hc
      by_cases he : w = r
      · subst w
        have h1 : analyticOrderAt (fun v : ℂ => v-r) r = ((1:ℕ):ℕ∞) := by
          apply (hlin r).analyticOrderAt_eq_natCast.mpr
          exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, by simp [smul_eq_mul]⟩
        by_cases ht : analyticOrderAt (dslope f r) r = ⊤
        · simp [ht]
        obtain ⟨m, hm⟩ : ∃ m : ℕ, (m:ℕ∞) = analyticOrderAt (dslope f r) r :=
          WithTop.ne_top_iff_exists.mp ht
        rw [h1, ← hm] at hc
        have hn : (r::L).count r ≤ 1+m := by exact_mod_cast hc
        simp only [List.count_cons_self] at hn
        have hn' : L.count r ≤ m := by omega
        rw [← hm]
        exact_mod_cast hn'
      · have h0 : analyticOrderAt (fun v : ℂ => v-r) w = 0 :=
          analyticOrderAt_eq_zero.mpr (Or.inr (sub_ne_zero.mpr he))
        simpa [h0, List.count_cons, he, Ne.symm he] using hc
    obtain ⟨g, hg, he⟩ := ih (dslope f r) hq hremaining
    exact ⟨g, hg, hfac.trans (congrArg (fun G : ℂ → ℂ => fun z => (z-r)*G z) he)⟩

theorem interpolation (L : List ℂ) (f : ℂ → ℂ) (hf : ∀ w, AnalyticAt ℂ f w)
    (hcount : ∀ w ∈ L, (L.count w : ℕ∞) ≤ analyticOrderAt f w)
    {S : Set ℂ} (hseg : ∀ r ∈ S, ∀ z ∈ S, ∀ t ∈ Set.Icc (0:ℝ) 1, r+(t:ℂ)*(z-r) ∈ S)
    (hL : ∀ r ∈ L, r ∈ S) (z : ℂ) (hz : z ∈ S) (M : ℝ)
    (hM : ∀ w ∈ S, ‖iteratedDeriv L.length f w‖ ≤ M) :
    (L.length.factorial : ℝ) * ‖f z‖ ≤ ‖(L.map (fun r => z-r)).prod‖ * M := by
  obtain ⟨g, hg, rfl⟩ := extract_factors L f hf hcount
  have h := quotient_factorial L hg hseg M hL hM z hz
  rw [norm_withFactors]
  calc
    _ = ‖(L.map (fun r => z-r)).prod‖ * ((L.length.factorial:ℝ)*‖g z‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg _)

end RepeatedDivision
```
