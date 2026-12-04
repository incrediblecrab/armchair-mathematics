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

theorem strong_spend_step {ν κ η D dD L q G : ℝ} (hν : 0 < ν)
    (hk : κ ≤ ν/4) (hη : η ≤ ν/4)
    (he : dD/2 + ν*L^2 ≤ q*D + (κ+η)*L^2 + G*L) :
    dD + ν/2*L^2 ≤ 2*q*D + 2*(G^2/ν) := by
  have hy : G*L - ν/4*L^2 ≤ G^2/ν := (le_div_iff₀ hν).2 (by
    nlinarith only [sq_nonneg (ν*L - 2*G)])
  nlinarith only [he, hy, mul_le_mul_of_nonneg_right hk (sq_nonneg L),
    mul_le_mul_of_nonneg_right hη (sq_nonneg L)]

theorem strong_spend_validation {s b H ν M c : ℝ}
    {D B q κ η L G : ℝ → ℝ}
    (hsb : s ≤ b) (hν : 0 < ν) (hM : 0 ≤ M)
    (hDc : Continuous D) (hBc : Continuous B)
    (hcap : c^4 * M * H ≤ (ν/4)^4)
    (hform : ∀ t ∈ Ioo s b, κ t ≤ ν/4)
    (hinterp : ∀ t ∈ Ioo s b, (η t)^4 ≤ c^4 * M * D t)
    (hd : ∀ t ∈ Ioo s b, ∃ d, HasDerivAt D d t ∧
      d/2 + ν*(L t)^2 ≤ q t*D t + (κ t + η t)*(L t)^2 + G t*L t)
    (hB : ∀ t ∈ Ioo s b,
      HasDerivAt B (2*q t*D t + 2*((G t)^2/ν)) t)
    (hbudget : ∀ t ∈ Icc s b, D s + (B t - B s) < H) :
    ∀ t ∈ Icc s b, D t < H := by
  apply conditional_spend_barrier hsb hDc hBc ?_ hbudget
  intro t ht hlt
  have hfour := (hinterp t ht).trans
    ((mul_le_mul_of_nonneg_left hlt.le (mul_nonneg (pow_nonneg _ 4) hM)).trans hcap)
  have hη : η t ≤ ν/4 := by
    by_contra! hbad
    exact (not_lt_of_ge hfour) (pow_lt_pow_left₀ hbad (by positivity) (by decide))
  obtain ⟨d, hh, he⟩ := hd t ht
  have habs := strong_spend_step hν (hform t ht) hη he
  refine ⟨_, hh.sub (hB t ht), ?_⟩
  linarith only [habs, mul_nonneg (half_pos hν).le (sq_nonneg (L t))]

end ResponseAudit
```
