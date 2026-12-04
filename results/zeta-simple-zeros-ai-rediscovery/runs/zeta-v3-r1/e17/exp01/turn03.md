```lean
namespace GlobalCircle

open Complex Set Metric Filter Topology

noncomputable section

def pairProduct (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) : ℂ :=
  ∏ a ∈ s, (z^2 - a^2)^(m a)

private theorem analytic_product (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    AnalyticAt ℂ (pairProduct s m) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [pairProduct] using (analyticAt_const (v := (1 : ℂ)) (x := z))
  | insert a s ha ih =>
    have h : AnalyticAt ℂ (fun w : ℂ => (w^2-a^2)^(m a)) z :=
      (((analyticAt_id.pow 2).sub analyticAt_const).pow _)
    simpa [pairProduct, Finset.prod_insert, ha] using h.mul ih

theorem pairProduct_punctured (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, pairProduct s m w ≠ 0 := by
  classical
  have avoid (a : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ≠ a := by
    by_cases h : a = z
    · subst a
      exact self_mem_nhdsWithin
    · exact (isOpen_compl_singleton.mem_nhds
        (show z ∈ ({a} : Set ℂ)ᶜ from Ne.symm h)).filter_mono nhdsWithin_le_nhds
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

#check riemannZeta_def_of_ne_zero
#check completedRiemannZeta_eq
#check Complex.Gammaℝ_ne_zero_of_re_pos
#check Complex.differentiableAt_Gammaℝ
#check differentiableAt_riemannZeta
#check completedHurwitzZetaEven₀
example (s : ℂ) : completedRiemannZeta₀ s = completedRiemannZeta₀ s := by
  conv_lhs => unfold completedRiemannZeta₀
  trace_state
  rfl

end
end GlobalCircle
```
