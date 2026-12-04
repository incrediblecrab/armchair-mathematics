```lean
open Filter
open scoped Topology

theorem dyadic_sample_bracket (n : ℕ) :
    ∃ m : ℕ, 2^m ≤ n+1 ∧ n+1 < 2^(m+1) := by
  induction n with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨m, hl, hu⟩ := ih
    by_cases h : n+2 < 2^(m+1)
    · exact ⟨m, by omega, h⟩
    · have he : n+2 = 2^(m+1) := by omega
      refine ⟨m+1, he.ge, ?_⟩
      change n+2 < 2^((m+1)+1)
      rw [pow_succ (2 : ℕ) (m+1), ← he]
      omega

theorem dyadic_sample_decay_ratios {σ : ℝ} (hl : 1/2 < σ) (hu : σ < 1) :
    let w := (2 : ℝ)^(-σ)
    0 < w ∧ w < 1 ∧ 1 < 2*w ∧ 2*w^2 < 1 ∧ (2 : ℝ)^(1-σ) = 2*w := by
  dsimp only
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have h₂' : (1 : ℝ) < 2 := by norm_num
  have hr : (2 : ℝ)^(1-σ) = 2*2^(-σ) := by
    rw [sub_eq_add_neg, Real.rpow_add h₂, Real.rpow_one]
  have ht : 2*((2 : ℝ)^(-σ))^2 = (2 : ℝ)^(1-2*σ) := by
    rw [show 1-2*σ = 1+((-σ)+(-σ)) by ring, Real.rpow_add h₂, Real.rpow_one,
      Real.rpow_add h₂, pow_two]
  refine ⟨Real.rpow_pos_of_pos h₂ _,
    Real.rpow_lt_one_of_one_lt_of_neg h₂' (by linarith), ?_, ?_, hr⟩
  · rw [← hr]
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt h₂' (sub_pos.mpr hu)
  · rw [ht]
    exact Real.rpow_lt_one_of_one_lt_of_neg h₂' (by linarith)

theorem dyadic_sample_scalar_shell {S H L σ D w K : ℝ}
    (hS : 0 ≤ S) (hH : 0 ≤ H) (hL : 0 ≤ L) (hσ : 0 < σ) (hD : 0 < D)
    (hw : 0 ≤ w) (hw₁ : w ≤ 1) (hr : 1 < 2*w)
    (m : ℕ) (hlo : (2 : ℝ)^m ≤ K) (hhi : K ≤ 2*(2 : ℝ)^m) :
    let r := 2*w
    let θ := 2*w^2
    let B := 2*L*r/(r-1)
    ((S+K*H)/σ)*w^(2*m) +
        (2*L*(1+(2*(m : ℝ)+1)*L)*r^(2*m+1)/(r-1))/K +
        w^(2*m+2)/D ≤
      ((S+2*H)/σ + B*(1+(2*(m : ℝ)+1)*L) + 1/D)*θ^m := by
  let r := 2*w
  let θ := 2*w^2
  let B := 2*L*r/(r-1)
  let F := 1+(2*(m : ℝ)+1)*L
  change ((S+K*H)/σ)*w^(2*m) + (2*L*F*r^(2*m+1)/(r-1))/K + w^(2*m+2)/D ≤
    ((S+2*H)/σ + B*F + 1/D)*θ^m
  have hk : 0 < K := lt_of_lt_of_le (by positivity : 0 < (2 : ℝ)^m) hlo
  have hr₀ : 0 < r-1 := sub_pos.mpr hr
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hB : 0 ≤ B := div_nonneg (by dsimp only [r]; positivity) hr₀.le
  have ht : 0 ≤ θ := by dsimp [θ]; positivity
  have hst : S+K*H ≤ (S+2*H)*(2 : ℝ)^m := by
    have hp : (1 : ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hhi hH, mul_nonneg hS (sub_nonneg.mpr hp)]
  have he₁ : ((S+K*H)/σ)*w^(2*m) ≤ ((S+2*H)/σ)*θ^m := calc
    _ ≤ (((S+2*H)*2^m)/σ)*w^(2*m) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hst hσ.le) (pow_nonneg hw _)
    _ = _ := by dsimp only [θ]; rw [mul_pow, pow_mul]; ring
  have hid : r^2/2 = θ := by dsimp [r, θ]; ring
  have hpow : r^(2*m+1) = (θ^m * (2 : ℝ)^m)*r := by
    rw [← hid, div_pow, div_mul_cancel₀ _ (by positivity : (2 : ℝ)^m ≠ 0),
      pow_succ, pow_mul]
  have he₂ : (2*L*F*r^(2*m+1)/(r-1))/K ≤ (B*F)*θ^m := by
    apply (div_le_iff₀ hk).2
    calc
      _ = ((B*F)*θ^m)*(2 : ℝ)^m := by rw [hpow]; dsimp only [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  have he₃ : w^(2*m+2)/D ≤ (1/D)*θ^m := by
    rw [show (1/D)*θ^m = θ^m/D by ring]
    apply div_le_div_of_nonneg_right _ hD.le
    rw [pow_add, pow_mul]
    refine (mul_le_of_le_one_right (pow_nonneg (sq_nonneg w) m) (pow_le_one₀ hw hw₁)).trans ?_
    exact pow_le_pow_left₀ (sq_nonneg _) (by dsimp [θ]; linarith only [sq_nonneg w]) m
  linarith only [he₁, he₂, he₃]

theorem dyadic_sample_limit_of_finite_errors (Z : ℕ → ℂ) {c b : ℂ} (hc : c ≠ 0)
    {S H L σ D w : ℝ} (hS : 0 ≤ S) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hσ : 0 < σ) (hD : 0 < D) (hw : 0 ≤ w) (hw₁ : w ≤ 1)
    (hr : 1 < 2*w) (ht : 2*w^2 < 1)
    (herr : ∀ K : ℕ, 0 < K → ∀ m : ℕ,
      ‖c*(Z K-b)‖ ≤
        ((S+(K : ℝ)*H)/σ)*w^(2*m) +
        (2*L*(1+(2*(m : ℝ)+1)*L)*(2*w)^(2*m+1)/(2*w-1))/(K : ℝ) +
        w^(2*m+2)/D) :
    Tendsto Z atTop (𝓝 b) := by
  let θ := 2*w^2
  let B := 2*L*(2*w)/(2*w-1)
  let U (m : ℕ) := ((S+2*H)/σ + B*(1+(2*(m : ℝ)+1)*L) + 1/D)*θ^m
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hg : Tendsto (fun m : ℕ => θ^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ ht
  have hlin : Summable (fun m : ℕ => (m : ℝ)*θ^m) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (r := θ) (by rwa [Real.norm_eq_abs, abs_of_nonneg hθ])
  have hU : Tendsto U atTop (𝓝 0) := by
    let a := (S+2*H)/σ + B*(1+L) + 1/D
    let d := 2*B*L
    have he : U = fun m : ℕ => a*θ^m + d*((m : ℝ)*θ^m) := by
      funext m
      dsimp only [U, a, d]
      ring
    rw [he]
    simpa using ((tendsto_const_nhds (x := a)).mul hg).add
      ((tendsto_const_nhds (x := d)).mul hlin.tendsto_atTop_zero)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hU (‖c‖*ε) (mul_pos (norm_pos_iff.mpr hc) hε)
  refine ⟨2^M, fun K hK => ?_⟩
  have hk : 0 < K := lt_of_lt_of_le (pow_pos (by decide : 0 < (2 : ℕ)) M) hK
  obtain ⟨m, hm₁, hm₂⟩ := dyadic_sample_bracket (K-1)
  rw [Nat.sub_add_cancel hk] at hm₁ hm₂
  have hm : M ≤ m := by
    by_contra! h
    have hpow : (2 : ℕ)^(m+1) ≤ 2^M := by gcongr <;> omega
    omega
  have hl' : (2 : ℝ)^m ≤ K := by exact_mod_cast hm₁
  have hu' : (K : ℝ) ≤ 2*(2 : ℝ)^m := by
    rw [pow_succ, Nat.mul_comm] at hm₂
    exact_mod_cast hm₂.le
  have H := (herr K hk m).trans
    (dyadic_sample_scalar_shell hS hH hL hσ hD hw hw₁ hr m hl' hu')
  change ‖c*(Z K-b)‖ ≤ U m at H
  have H' : |U m| < ‖c‖*ε := by simpa only [Real.dist_eq, sub_zero] using hM m hm
  rw [dist_eq_norm]
  rw [norm_mul] at H
  by_contra! h
  linarith only [H, (le_abs_self _).trans_lt H', mul_le_mul_of_nonneg_left h (norm_nonneg c)]
```
