```lean
open Set

namespace ResponseAudit

theorem conditional_spend_barrier {s b H : ℝ} {D B : ℝ → ℝ}
    (hsb : s ≤ b) (hDc : Continuous D) (hBc : Continuous B)
    (hd : ∀ x ∈ Ioo s b, D x < H →
      ∃ d : ℝ, HasDerivAt (fun y => D y - B y) d x ∧ d ≤ 0)
    (hbudget : ∀ x ∈ Icc s b, D s + (B x - B s) < H) :
    ∀ x ∈ Icc s b, D x < H := by
  have hstart : D s < H := by simpa using hbudget s ⟨le_rfl, hsb⟩
  intro x hx
  by_contra! hbad
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc hx.1 hDc.continuousOn
    (show H ∈ Icc (D s) (D x) from ⟨hstart.le, hbad⟩)
  let K : Set ℝ := Icc s x ∩ (D ⁻¹' ({H} : Set ℝ))
  have hyK : y ∈ K := ⟨hy, hy'⟩
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hDc)
  obtain ⟨m, hmK, hmin⟩ := hK.exists_isMinOn (show K.Nonempty from ⟨y, hyK⟩)
    (continuous_id.continuousOn : ContinuousOn id K)
  have hm : m ∈ Icc s x := hmK.1
  have hmH : D m = H := hmK.2
  have hsm : s < m := lt_of_le_of_ne hm.1 (by
    intro he
    rw [he, hmH] at hstart
    exact (lt_irrefl H) hstart)
  have hder (t : ℝ) (ht : t ∈ Ioo s m) :
      ∃ d : ℝ, HasDerivAt (fun y => D y - B y) d t ∧ d ≤ 0 := by
    apply hd t ⟨ht.1, ht.2.trans_le (hm.2.trans hx.2)⟩
    by_contra! hge
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc ht.1.le hDc.continuousOn
      (show H ∈ Icc (D s) (D t) from ⟨hstart.le, hge⟩)
    have hvK : v ∈ K := ⟨⟨hv.1, hv.2.trans (ht.2.le.trans hm.2)⟩, hv'⟩
    exact (not_le_of_gt (hv.2.trans_lt ht.2)) (hmin hvK)
  have hdiff : DifferentiableOn ℝ (fun y => D y - B y) (Ioo s m) := by
    intro t ht
    obtain ⟨d, hh, _⟩ := hder t ht
    exact hh.differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, hsl⟩ := exists_deriv_eq_slope (fun y => D y - B y) hsm
    (hDc.sub hBc).continuousOn hdiff
  obtain ⟨d, hh, hn⟩ := hder t ht
  rw [hh.deriv] at hsl
  have hquot : (D m - B m - (D s - B s)) / (m - s) ≤ 0 := hsl ▸ hn
  have hnum := (div_le_iff₀ (sub_pos.mpr hsm)).mp hquot
  have hb := hbudget m ⟨hm.1, hm.2.trans hx.2⟩
  linarith only [hnum, hb, hmH]

theorem strong_slab_of_response_budgets
    {b c T H ν M C q I J : ℝ} {D U Z κ η L G : ℝ → ℝ}
    (hbc : b < c) (hcT : c ≤ T) (hν : 0 < ν)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hDc : Continuous D) (hUc : Continuous U) (hZc : Continuous Z)
    (hU : ∀ t ∈ Ioo b T, HasDerivAt U (D t) t)
    (hZ : ∀ t ∈ Ioo b T, HasDerivAt Z ((G t)^2) t)
    (hcost : ∀ l ∈ Icc b T, ∀ r ∈ Icc l T, U r - U l ≤ I ∧ Z r - Z l ≤ J)
    (hcap : C^4 * M * H ≤ (ν/4)^4)
    (hsmall : I/(c-b) + (2*q)*I + (2/ν)*J < H)
    (hform : ∀ t ∈ Ioo b T, κ t ≤ ν/4)
    (hint : ∀ t ∈ Ioo b T, (η t)^4 ≤ C^4 * M * D t)
    (hstrong : ∀ t ∈ Ioo b T, ∃ d, HasDerivAt D d t ∧
      d/2 + ν*(L t)^2 ≤ q*D t + (κ t+η t)*(L t)^2 + G t*L t) :
    ∃ s ∈ Ioo b c, D s ≤ I/(c-b) ∧ ∀ t ∈ Icc s T, D t < H := by
  have hbt : b ≤ T := hbc.le.trans hcT
  obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope U hbc hUc.continuousOn
    (fun x hx => (hU x ⟨hx.1, hx.2.trans_le hcT⟩).differentiableAt.differentiableWithinAt)
  have hsI : D s ≤ I/(c-b) := by
    rw [← (hU s ⟨hs.1, hs.2.trans_le hcT⟩).deriv, hslope]
    exact div_le_div_of_nonneg_right (hcost b ⟨le_rfl, hbt⟩ c ⟨hbc.le, hcT⟩).1
      (sub_nonneg.mpr hbc.le)
  refine ⟨s, hs, hsI, ?_⟩
  let B : ℝ → ℝ := fun t => (2*q)*U t + (2/ν)*Z t
  have hBc : Continuous B := (continuous_const.mul hUc).add (continuous_const.mul hZc)
  have hst : s ≤ T := hs.2.le.trans hcT
  apply conditional_spend_barrier hst hDc hBc
  · intro x hx hlt
    have hxt : x ∈ Ioo b T := ⟨hs.1.trans hx.1, hx.2⟩
    have hfour := (hint x hxt).trans ((mul_le_mul_of_nonneg_left hlt.le
      (mul_nonneg (pow_nonneg hC 4) hM)).trans hcap)
    have hη : η x ≤ ν/4 := by
      by_contra! hbad
      exact (not_lt_of_ge hfour) (pow_lt_pow_left₀ hbad (by positivity) (by decide))
    obtain ⟨d, hd, he⟩ := hstrong x hxt
    have hy : G x*L x - ν/4*(L x)^2 ≤ (G x)^2/ν := (le_div_iff₀ hν).2 (by
      nlinarith only [sq_nonneg (ν*L x - 2*G x)])
    have hBd : HasDerivAt B ((2*q)*D x + (2/ν)*(G x)^2) x := by
      simpa [B] using (((hasDerivAt_const x (2*q)).mul (hU x hxt)).add
        ((hasDerivAt_const x (2/ν)).mul (hZ x hxt)))
    refine ⟨_, hd.sub hBd, ?_⟩
    nlinarith only [he, hy, mul_le_mul_of_nonneg_right (hform x hxt) (sq_nonneg (L x)),
      mul_le_mul_of_nonneg_right hη (sq_nonneg (L x)), mul_nonneg hν.le (sq_nonneg (L x))]
  · intro x hx
    obtain ⟨hu, hz⟩ := hcost s ⟨hs.1.le, hst⟩ x hx
    have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*q by positivity)
    have hz' := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2/ν by positivity)
    dsimp only [B]
    linarith only [hsI, hsmall, hu', hz']

end ResponseAudit
```
