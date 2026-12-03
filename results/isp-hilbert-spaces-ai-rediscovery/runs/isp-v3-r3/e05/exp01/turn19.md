```lean
open Filter Topology MeasureTheory

noncomputable def dyadicCopies (W : ℕ → ℝ) (k : ℕ) : ℕ :=
  ⌈Real.log (W k) / Real.log 2⌉₊ + 3 * k

theorem dyadic_copies_width_and_attenuation
    (W : ℕ → ℝ) (hW : ∀ k, 1 ≤ W k)
    (hs : Summable fun k : ℕ => Real.log (W k) / (2 : ℝ) ^ k) :
    (Summable fun k : ℕ => (dyadicCopies W k : ℝ) / (2 : ℝ) ^ k) ∧
    ∀ k, W k * (1 / 2 : ℝ) ^ dyadicCopies W k ≤ (1 / 2 : ℝ) ^ (3 * k) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq (k : ℕ) : 0 ≤ Real.log (W k) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (hW k)) h2.le
  constructor
  · have hg := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)
    have hkg : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
        (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    have hsum := ((hs.mul_left (Real.log 2)⁻¹).add hg).add (hkg.mul_left 3)
    apply Summable.of_nonneg_of_le (fun k => by positivity) _ hsum
    intro k
    have hh := (Nat.ceil_lt_add_one (hq k)).le
    have hb : (dyadicCopies W k : ℝ) ≤
        Real.log (W k) / Real.log 2 + 1 + 3 * (k : ℝ) := by
      unfold dyadicCopies
      push_cast
      linarith
    calc
      (dyadicCopies W k : ℝ) / (2 : ℝ) ^ k ≤
          (Real.log (W k) / Real.log 2 + 1 + 3 * (k : ℝ)) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right hb (by positivity)
      _ = _ := by
        change _ = (Real.log 2)⁻¹ * (Real.log (W k) / (2 : ℝ) ^ k) +
          (1 / 2 : ℝ) ^ k + 3 * ((k : ℝ) * (1 / 2 : ℝ) ^ k)
        simp only [one_div, div_eq_mul_inv, one_mul, inv_pow]
        ring
  · intro k
    let d := ⌈Real.log (W k) / Real.log 2⌉₊
    have hd : W k ≤ (2 : ℝ) ^ d := by
      apply (Real.log_le_log_iff (lt_of_lt_of_le zero_lt_one (hW k)) (by positivity)).mp
      rw [Real.log_pow]
      exact (div_le_iff₀ h2).mp (Nat.le_ceil _)
    have hcancel : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
    change W k * (1 / 2 : ℝ) ^ (d + 3 * k) ≤ _
    rw [pow_add, ← mul_assoc]
    have hle := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (1 / 2 : ℝ) ^ d)
    rw [hcancel] at hle
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hle
      (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (3 * k))

theorem summable_int_of_dyadic_shell_bound (b : ℤ → ℝ) (C : ℝ) (K : ℕ)
    (hC : 0 ≤ C) (hb : ∀ n, 0 ≤ b n)
    (hs : ∀ k ≥ K, ∀ n : ℤ, 2 ^ k ≤ n.natAbs → n.natAbs < 2 ^ (k + 1) →
      b n ≤ C * (1 / 2 : ℝ) ^ (3 * k)) : Summable b := by
  have half (u : ℕ → ℤ) (hu : ∀ n, (u n).natAbs = n) :
      Summable (fun n => b (u n)) := by
    have hg := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (4 * C)
    apply Summable.of_norm_bounded_eventually hg
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (2 ^ K : ℕ)] with n hn
    have hn0 : n ≠ 0 := by
      have hp : 0 < (2 : ℕ) ^ K := by positivity
      omega
    let k := n.log2
    have hl : 2 ^ k ≤ n := Nat.log2_self_le hn0
    have hh : n < 2 ^ (k + 1) := Nat.lt_log2_self
    have hk : K ≤ k := by
      by_contra! h
      have ht : (2 : ℕ) ^ (k + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hcast : (n : ℝ) ≤ (2 : ℝ) ^ k * 2 := by
      have h : n ≤ 2 ^ k * 2 := by simpa only [pow_succ] using hh.le
      exact_mod_cast h
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hrate : (1 / 2 : ℝ) ^ (2 * k) ≤ 4 / (n : ℝ) ^ 2 := by
      have he : (1 / 2 : ℝ) ^ (2 * k) = 1 / ((2 : ℝ) ^ k) ^ 2 := by
        rw [Nat.mul_comm 2 k, pow_mul]
        simp only [one_div, inv_pow]
      rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
      have h := pow_le_pow_left₀ hnpos.le hcast 2
      nlinarith
    have hmon : (1 / 2 : ℝ) ^ (3 * k) ≤ (1 / 2 : ℝ) ^ (2 * k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb _)]
    calc
      b (u n) ≤ C * (1 / 2 : ℝ) ^ (3 * k) :=
        hs k hk (u n) (by rwa [hu]) (by rwa [hu])
      _ ≤ C * (4 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hmon.trans hrate) hC
      _ = _ := by ring
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨half (fun n => (n : ℤ)) (fun _ => rfl),
     half (fun n => -(n : ℤ)) (fun n => by simp)⟩

theorem arcPair_multiplier_one (n : ℤ) (a : ℝ) :
    (2 : ℂ)⁻¹ * (fourier (-n) (a : AddCircle (1 : ℝ)) +
      fourier (-n) (-(a : AddCircle (1 : ℝ)))) =
      (Real.cos (2 * Real.pi * (n : ℝ) * a) : ℂ) := by
  change (2 : ℂ)⁻¹ * (fourier (-n) (a : AddCircle (1 : ℝ)) +
    fourier (-n) ((-a : ℝ) : AddCircle (1 : ℝ))) = _
  rw [fourier_coe_apply, fourier_coe_apply, Complex.ofReal_cos]
  push_cast
  unfold Complex.cos
  ring_nf

theorem dyadic_arcPair_attenuates (k : ℕ) (n : ℤ)
    (hl : 2 ^ k ≤ n.natAbs) (hu : n.natAbs < 2 ^ (k + 1)) :
    let a : ℝ := 1 / (6 * (2 : ℝ) ^ k)
    ‖(2 : ℂ)⁻¹ * (fourier (-n) (a : AddCircle (1 : ℝ)) +
      fourier (-n) (-(a : AddCircle (1 : ℝ))))‖ ≤ 1 / 2 := by
  let a : ℝ := 1 / (6 * (2 : ℝ) ^ k)
  let θ := 2 * Real.pi * (n : ℝ) * a
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have hn : (n.natAbs : ℝ) = |(n : ℝ)| := by
    cases n with
    | ofNat m => simp
    | negSucc m =>
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      simp
      rw [abs_of_nonpos (show -1 + -(m : ℝ) ≤ 0 by linarith)]
      ring
  have he : |θ| = (Real.pi / 3) * (n.natAbs : ℝ) / (2 : ℝ) ^ k := by
    change |(2 * Real.pi * (n : ℝ)) * a| = _
    rw [abs_mul, abs_of_nonneg ha, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), ← hn]
    dsimp [a]
    ring
  have h₁ : Real.pi / 3 ≤ |θ| := by
    rw [he, le_div_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)
  have h₂ : |θ| ≤ Real.pi - Real.pi / 3 := by
    have hu' : n.natAbs ≤ 2 ^ k * 2 := by simpa only [pow_succ] using hu.le
    have hcast : (n.natAbs : ℝ) ≤ (2 : ℝ) ^ k * 2 := by exact_mod_cast hu'
    rw [he, div_le_iff₀ hp]
    calc
      Real.pi / 3 * (n.natAbs : ℝ) ≤ Real.pi / 3 * ((2 : ℝ) ^ k * 2) :=
        mul_le_mul_of_nonneg_left hcast (by positivity)
      _ = _ := by ring
  have hπ : Real.pi - Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hmax := Real.cos_le_cos_of_nonneg_of_le_pi
    (by positivity : 0 ≤ Real.pi / 3) (h₂.trans hπ) h₁
  have hmin := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hπ h₂
  rw [Real.cos_pi_sub, Real.cos_pi_div_three] at hmin
  rw [Real.cos_pi_div_three] at hmax
  change ‖(2 : ℂ)⁻¹ * (fourier (-n) (a : AddCircle (1 : ℝ)) +
    fourier (-n) (-(a : AddCircle (1 : ℝ))))‖ ≤ _
  rw [arcPair_multiplier_one, Complex.norm_real, Real.norm_eq_abs]
  change |Real.cos θ| ≤ 1 / 2
  rw [← Real.cos_abs θ]
  exact abs_le.mpr ⟨hmin, hmax⟩

section PairBlocks

variable {E : Type} [NormedAddCommGroup E] [CompactSpace E]

noncomputable def pairSmooth (a : E) (f : C(E, ℂ)) : C(E, ℂ) :=
  ⟨fun x => (2 : ℂ)⁻¹ * (f (x - a) + f (x + a)), by fun_prop⟩

private theorem avg_ball (u v c : ℂ) (d : ℝ)
    (hu : ‖u - c‖ ≤ d) (hv : ‖v - c‖ ≤ d) :
    ‖(2 : ℂ)⁻¹ * (u + v) - c‖ ≤ d := by
  rw [show (2 : ℂ)⁻¹ * (u + v) - c = (2 : ℂ)⁻¹ * ((u - c) + (v - c)) by ring,
    norm_mul, norm_inv]
  have h := (norm_add_le (u - c) (v - c)).trans (add_le_add hu hv)
  norm_num
  linarith

theorem pairSmooth_local (a : E) (m : ℕ) (f : C(E, ℂ)) (x : E) (c : ℂ) (d : ℝ)
    (h : ∀ y, ‖y - x‖ ≤ (m : ℝ) * ‖a‖ → ‖f y - c‖ ≤ d) :
    ‖((pairSmooth a)^[m] f) x - c‖ ≤ d := by
  induction m generalizing x with
  | zero => simpa using h x (by simp)
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    apply avg_ball
    · apply ih
      intro y hy
      apply h
      calc
        ‖y - x‖ = ‖(y - (x - a)) + (-a)‖ := by congr 1; abel
        _ ≤ ‖y - (x - a)‖ + ‖-a‖ := norm_add_le _ _
        _ ≤ _ := by rw [norm_neg, Nat.cast_succ, add_mul, one_mul]; linarith
    · apply ih
      intro y hy
      apply h
      calc
        ‖y - x‖ = ‖(y - (x + a)) + a‖ := by congr 1; abel
        _ ≤ ‖y - (x + a)‖ + ‖a‖ := norm_add_le _ _
        _ ≤ _ := by rw [Nat.cast_succ, add_mul, one_mul]; linarith

theorem pairSmooth_lipschitz (a : E) (m : ℕ) (f : C(E, ℂ)) (L : ℝ)
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) (x y : E) :
    ‖((pairSmooth a)^[m] f) x - ((pairSmooth a)^[m] f) y‖ ≤ L * ‖x - y‖ := by
  induction m generalizing x y with
  | zero => exact hf x y
  | succ m ih =>
    let g := (pairSmooth a)^[m] f
    rw [Function.iterate_succ_apply']
    change ‖(2 : ℂ)⁻¹ * (g (x - a) + g (x + a)) -
      (2 : ℂ)⁻¹ * (g (y - a) + g (y + a))‖ ≤ _
    have h₁ : ‖g (x - a) - g (y - a)‖ ≤ L * ‖x - y‖ := by
      simpa only [sub_sub_sub_cancel_right] using ih (x - a) (y - a)
    have h₂ : ‖g (x + a) - g (y + a)‖ ≤ L * ‖x - y‖ := by
      simpa only [add_sub_add_right_eq_sub] using ih (x + a) (y + a)
    have h := avg_ball (g (x - a) - g (y - a)) (g (x + a) - g (y + a))
      0 _ (by simpa using h₁) (by simpa using h₂)
    rw [sub_zero] at h
    convert h using 2 <;> ring

noncomputable def pairStages (a : ℕ → E) (m : ℕ → ℕ) (f : C(E, ℂ)) : ℕ → C(E, ℂ)
  | 0 => f
  | n + 1 => (pairSmooth (a n))^[m n] (pairStages a m f n)

theorem localized_pairStages_limit
    (a : ℕ → E) (m : ℕ → ℕ) (f : C(E, ℂ)) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖)
    (hs : Summable fun j => (m j : ℝ) * ‖a j‖) :
    ∃ g : C(E, ℂ), Tendsto (pairStages a m f) atTop (𝓝 g) ∧
      ∀ (x : E) (c : ℂ), (∀ y, ‖y - x‖ ≤ ∑' j, (m j : ℝ) * ‖a j‖ → f y = c) →
        g x = c := by
  let F := pairStages a m f
  let R (j : ℕ) := (m j : ℝ) * ‖a j‖
  have hR (j : ℕ) : 0 ≤ R j := by dsimp [R]; positivity
  have hLip (n : ℕ) (x y : E) : ‖F n x - F n y‖ ≤ L * ‖x - y‖ := by
    induction n generalizing x y with
    | zero => exact hf x y
    | succ n ih => exact pairSmooth_lipschitz _ _ _ _ ih x y
  have hstep (n : ℕ) : dist (F n) (F (n + 1)) ≤ L * R n := by
    rw [dist_comm, dist_eq_norm]
    apply (ContinuousMap.norm_le _ (mul_nonneg hL (hR n))).mpr
    intro x
    apply pairSmooth_local (a n) (m n) (F n) x
    intro y hy
    exact (hLip n y x).trans (mul_le_mul_of_nonneg_left hy hL)
  have hc : CauchySeq F := cauchySeq_of_summable_dist
    (Summable.of_nonneg_of_le (fun _ => dist_nonneg) hstep (hs.mul_left L))
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨g, hg, ?_⟩
  have localStage (n : ℕ) (x : E) (c : ℂ)
      (h : ∀ y, ‖y - x‖ ≤ ∑ j ∈ Finset.range n, R j → f y = c) : F n x = c := by
    induction n generalizing x with
    | zero => exact h x (by simp)
    | succ n ih =>
      have hb : ‖F (n + 1) x - c‖ ≤ 0 := by
        apply pairSmooth_local (a n) (m n) (F n) x
        intro z hz
        have hzc : F n z = c := by
          apply ih
          intro y hy
          apply h
          rw [Finset.sum_range_succ]
          calc
            ‖y - x‖ = ‖(y - z) + (z - x)‖ := by congr 1; abel
            _ ≤ ‖y - z‖ + ‖z - x‖ := norm_add_le _ _
            _ ≤ _ := add_le_add hy hz
        simp [hzc]
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
  intro x c h
  have hval (n : ℕ) : F n x = c :=
    localStage n x c (fun y hy => h y (hy.trans (hs.sum_le_tsum _ (fun j _ => hR j))))
  have hcont : Continuous (fun q : C(E, ℂ) => q x) := by fun_prop
  have hlim : Tendsto (fun n => F n x) atTop (𝓝 (g x)) := (hcont.tendsto g).comp hg
  exact tendsto_nhds_unique hlim (by simpa only [hval] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)))

end PairBlocks

theorem arcCoeff_bound {p : ℝ} [Fact (0 < p)] (n : ℤ) (f : C(AddCircle p, ℂ)) :
    ‖fourierCoeff (⇑f) n‖ ≤ ‖f‖ := by
  let μ : Measure (AddCircle p) := AddCircle.haarAddCircle
  change ‖∫ x, fourier (-n) x * f x ∂μ‖ ≤ ‖f‖
  have hb : ∀ᵐ x ∂μ, ‖fourier (-n) x * f x‖ ≤ ‖f‖ := by
    apply Filter.Eventually.of_forall
    intro x
    have hu : ‖fourier (-n) x‖ = 1 := Circle.norm_coe _
    rw [norm_mul, hu, one_mul]
    exact f.norm_coe_le_norm x
  simpa [μ] using norm_integral_le_of_norm_le_const hb

noncomputable def arcCoeffCLM {p : ℝ} [Fact (0 < p)] (n : ℤ) :
    C(AddCircle p, ℂ) →L[ℂ] ℂ := by
  let μ : Measure (AddCircle p) := AddCircle.haarAddCircle
  let u : C(AddCircle p, ℂ) := fourier (-n)
  have hint (f : C(AddCircle p, ℂ)) : Integrable (fun x => u x * f x) μ :=
    (u.continuous.mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : C(AddCircle p, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, u x * f x ∂μ
      map_add' := by
        intro f g
        change (∫ x, u x * (f x + g x) ∂μ) = _
        simp only [mul_add, integral_add (hint f) (hint g)]
      map_smul' := by
        intro c f
        change (∫ x, u x * (c * f x) ∂μ) = c * ∫ x, u x * f x ∂μ
        simp only [mul_left_comm (u _) c, integral_const_mul] }
  refine L.mkContinuous 1 (fun f => ?_)
  rw [one_mul]
  exact arcCoeff_bound n f

def arcTranslate {p : ℝ} (a : AddCircle p) (f : C(AddCircle p, ℂ)) :
    C(AddCircle p, ℂ) :=
  ⟨fun x => f (x - a), f.continuous.comp (continuous_id.sub continuous_const)⟩

theorem arcTranslate_coeff {p : ℝ} [Fact (0 < p)] (n : ℤ)
    (a : AddCircle p) (f : C(AddCircle p, ℂ)) :
    arcCoeffCLM n (arcTranslate a f) = fourier (-n) a * arcCoeffCLM n f := by
  let μ : Measure (AddCircle p) := AddCircle.haarAddCircle
  have hadd (x y : AddCircle p) :
      fourier (-n) (x + y) = fourier (-n) x * fourier (-n) y := by
    simp only [fourier_apply, smul_add, AddCircle.toCircle_add]
    rfl
  change (∫ x, fourier (-n) x * f (x - a) ∂μ) =
    fourier (-n) a * ∫ x, fourier (-n) x * f x ∂μ
  calc
    _ = ∫ x, fourier (-n) (a + x) * f (a + x - a) ∂μ :=
      (integral_add_left_eq_self (μ := μ) (fun x => fourier (-n) x * f (x - a)) a).symm
    _ = _ := by simp only [hadd, add_sub_cancel_left, mul_assoc, integral_const_mul]

theorem pairSmooth_pow_coeff {p : ℝ} [Fact (0 < p)] (n : ℤ)
    (a : AddCircle p) (f : C(AddCircle p, ℂ)) (m : ℕ) :
    arcCoeffCLM n ((pairSmooth a)^[m] f) =
      ((2 : ℂ)⁻¹ * (fourier (-n) a + fourier (-n) (-a))) ^ m * arcCoeffCLM n f := by
  have he (h : C(AddCircle p, ℂ)) : pairSmooth a h =
      (2 : ℂ)⁻¹ • (arcTranslate a h + arcTranslate (-a) h) := by
    ext x
    change (2 : ℂ)⁻¹ * (h (x - a) + h (x + a)) =
      (2 : ℂ)⁻¹ * (h (x - a) + h (x - -a))
    rw [sub_neg_eq_add]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', he, map_smul, map_add,
      arcTranslate_coeff, arcTranslate_coeff, ih, smul_eq_mul, pow_succ]
    ring

theorem dyadic_shell_bound_of_stage_limit
    {E : Type} [TopologicalSpace E] (F : ℕ → E) (g : E)
    (hg : Tendsto F atTop (𝓝 g)) (A : ℤ → E → ℂ) (hA : ∀ n, Continuous (A n))
    (q : ℤ → ℕ → ℂ) (m : ℕ → ℕ) (C : ℝ)
    (h0 : ∀ n, ‖A n (F 0)‖ ≤ C)
    (hstep : ∀ n j, A n (F (j + 1)) = q n j ^ m j * A n (F j))
    (hcontract : ∀ n j, ‖q n j‖ ≤ 1)
    (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n) (W : ℕ → ℝ) (K : ℕ)
    (hshell : ∀ j n, 2 ^ (K + j) ≤ n.natAbs → n.natAbs < 2 ^ (K + j + 1) →
      ‖q n j‖ ≤ 1 / 2 ∧ w n ≤ W (K + j))
    (hdec : ∀ j, W (K + j) * (1 / 2 : ℝ) ^ m j ≤ (1 / 2 : ℝ) ^ (3 * (K + j))) :
    ∀ k ≥ K, ∀ n : ℤ, 2 ^ k ≤ n.natAbs → n.natAbs < 2 ^ (k + 1) →
      ‖A n g‖ * w n ≤ C * (1 / 2 : ℝ) ^ (3 * k) := by
  intro k hk n hlo hhi
  let j := k - K
  have hj : K + j = k := by dsimp [j]; omega
  obtain ⟨hq, hwk⟩ := hshell j n (by rwa [hj]) (by rwa [hj])
  have hC : 0 ≤ C := (norm_nonneg _).trans (h0 n)
  have hmono : Antitone (fun i => ‖A n (F i)‖) := by
    apply antitone_nat_of_succ_le
    intro i
    change ‖A n (F (i + 1))‖ ≤ ‖A n (F i)‖
    rw [hstep, norm_mul, norm_pow]
    have hpow : ‖q n i‖ ^ m i ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hcontract n i) (m i)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (norm_nonneg (A n (F i)))
  have hlim : ‖A n g‖ ≤ ‖A n (F (j + 1))‖ := by
    apply le_of_tendsto (((hA n).tendsto g).comp hg).norm
    filter_upwards [eventually_ge_atTop (j + 1)] with i hi
    exact hmono hi
  have hjC : ‖A n (F j)‖ ≤ C := (hmono (Nat.zero_le j)).trans (h0 n)
  rw [hstep, norm_mul, norm_pow] at hlim
  have hmul := hlim.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq (m j))
    hjC (norm_nonneg _) (by positivity))
  calc
    ‖A n g‖ * w n ≤ ((1 / 2 : ℝ) ^ m j * C) * W (K + j) :=
      mul_le_mul hmul hwk (hw n) (mul_nonneg (by positivity) hC)
    _ = C * (W (K + j) * (1 / 2 : ℝ) ^ m j) := by ring
    _ ≤ C * (1 / 2 : ℝ) ^ (3 * (K + j)) := mul_le_mul_of_nonneg_left (hdec j) hC
    _ = _ := by rw [hj]

theorem disjoint_plateaus_of_local_smoothing
    {E : Type} [NormedAddCommGroup E] (Q : C(E, ℂ) → Prop)
    (hsmooth : ∀ r : ℝ, 0 < r → ∀ f : C(E, ℂ),
      (∀ u v : E, ‖f u - f v‖ ≤ ‖u - v‖) →
      ∃ g : C(E, ℂ), Q g ∧ ∀ (z : E) (s : ℂ),
        (∀ w, ‖w - z‖ ≤ r → f w = s) → g z = s)
    (x y : E) (hxy : x ≠ y) :
    ∃ f g : C(E, ℂ), Q f ∧ Q g ∧ f x ≠ 0 ∧ g y ≠ 0 ∧ ∀ z, f z * g z = 0 := by
  let r := ‖x - y‖ / 8
  have hr : 0 < r := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (by norm_num)
  let b (c : E) : C(E, ℂ) :=
    ⟨fun z => ((max 0 (2 * r - max r ‖z - c‖) : ℝ) : ℂ), by fun_prop⟩
  have clip (u v : ℝ) :
      |max 0 (2 * r - max r u) - max 0 (2 * r - max r v)| ≤ |u - v| := by
    simp only [max_def, abs_le]
    split_ifs <;> constructor <;> linarith [le_abs_self (u-v), neg_abs_le (u-v)]
  have lip (c u v : E) : ‖b c u - b c v‖ ≤ ‖u - v‖ := by
    change ‖((max 0 (2*r - max r ‖u-c‖) : ℝ) : ℂ) -
      ((max 0 (2*r - max r ‖v-c‖) : ℝ) : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hab := abs_norm_sub_norm_le (u - c) (v - c)
    rw [sub_sub_sub_cancel_right] at hab
    exact (clip _ _).trans hab
  have triangle (u v w : E) : ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖ := by
    simpa only [dist_eq_norm] using dist_triangle u v w
  have make (c : E) : ∃ g : C(E, ℂ), Q g ∧ g c ≠ 0 ∧
      ∀ z, 3*r ≤ ‖z - c‖ → g z = 0 := by
    obtain ⟨g, hg, hlocal⟩ := hsmooth r hr (b c) (lip c)
    have hgc : g c = (r : ℂ) := by
      apply hlocal
      intro w hw
      change ((max 0 (2*r - max r ‖w-c‖) : ℝ) : ℂ) = (r : ℂ)
      rw [max_eq_left hw, show 2*r-r = r by ring, max_eq_right hr.le]
    refine ⟨g, hg, ?_, ?_⟩
    · rw [hgc]
      exact_mod_cast hr.ne'
    · intro z hz
      apply hlocal
      intro w hw
      have ht := triangle z w c
      rw [norm_sub_rev z w] at ht
      have hd : 2*r ≤ ‖w-c‖ := by linarith
      change ((max 0 (2*r - max r ‖w-c‖) : ℝ) : ℂ) = 0
      rw [max_eq_right (show r ≤ ‖w-c‖ by linarith),
        max_eq_left (show 2*r - ‖w-c‖ ≤ 0 by linarith), Complex.ofReal_zero]
  obtain ⟨f, hf, hfx, hsf⟩ := make x
  obtain ⟨g, hg, hgy, hsg⟩ := make y
  refine ⟨f, g, hf, hg, hfx, hgy, fun z => ?_⟩
  by_cases hx : 3*r ≤ ‖z-x‖
  · rw [hsf z hx, zero_mul]
  · have ht := triangle x z y
    rw [norm_sub_rev x z] at ht
    have he : ‖x-y‖ = 8*r := by dsimp [r]; ring
    have hz : 3*r ≤ ‖z-y‖ := by linarith
    rw [hsg z hz, mul_zero]

theorem disjoint_weighted_fourier_witnesses_of_dyadic_log
    (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (W : ℕ → ℝ) (hW : ∀ k, 1 ≤ W k)
    (hs : Summable fun k : ℕ => Real.log (W k) / (2 : ℝ) ^ k)
    (hcover : ∀ (k : ℕ) (n : ℤ), 2 ^ k ≤ n.natAbs → n.natAbs < 2 ^ (k+1) → w n ≤ W k)
    (x y : AddCircle (1 : ℝ)) (hxy : x ≠ y) :
    ∃ f g : C(AddCircle (1 : ℝ), ℂ),
      (Summable fun n : ℤ => ‖fourierCoeff (⇑f) n‖ * w n) ∧
      (Summable fun n : ℤ => ‖fourierCoeff (⇑g) n‖ * w n) ∧
      f x ≠ 0 ∧ g y ≠ 0 ∧ ∀ z, f z * g z = 0 := by
  let Q (f : C(AddCircle (1 : ℝ), ℂ)) := Summable fun n : ℤ => ‖fourierCoeff (⇑f) n‖ * w n
  apply disjoint_plateaus_of_local_smoothing Q _ x y hxy
  intro r hr f hLip
  let v (k : ℕ) : ℝ := (dyadicCopies W k : ℝ) / (2 : ℝ)^k
  obtain ⟨hwidth, hdec⟩ := dyadic_copies_width_and_attenuation W hW hs
  have hv : Summable v := hwidth
  have hev : ∀ᶠ i : ℕ in atTop, (∑' j : ℕ, v (j + i)) < r :=
    (tendsto_sum_nat_add v).eventually (gt_mem_nhds hr)
  obtain ⟨K, hK⟩ := hev.exists
  let d (k : ℕ) : ℝ := 1 / (6 * (2 : ℝ)^k)
  let a (j : ℕ) : AddCircle (1 : ℝ) := ↑(d (K + j))
  let m (j : ℕ) : ℕ := dyadicCopies W (K + j)
  have hsub : Summable (fun j : ℕ => v (j + K)) := by
    first
    | exact (summable_nat_add_iff K).mpr hv
    | exact hv.comp_injective (show Function.Injective (fun j : ℕ => j + K) by
        intro i j h
        exact Nat.add_right_cancel h)
  have hle (j : ℕ) : (m j : ℝ) * ‖a j‖ ≤ v (j + K) := by
    have hnorm : ‖a j‖ ≤ ‖d (K + j)‖ := QuotientAddGroup.norm_mk_le_norm
    have hd : 0 ≤ d (K + j) := by dsimp [d]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hd] at hnorm
    have hsmall : d (K + j) ≤ 1 / (2 : ℝ)^(K + j) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith [show 0 ≤ (2 : ℝ) ^ (K + j) by positivity]
    calc
      (m j : ℝ) * ‖a j‖ ≤ (m j : ℝ) * (1 / (2 : ℝ)^(K + j)) :=
        mul_le_mul_of_nonneg_left (hnorm.trans hsmall) (Nat.cast_nonneg _)
      _ = v (j + K) := by dsimp only [m, v]; rw [Nat.add_comm j K]; ring
  have ha : Summable (fun j => (m j : ℝ) * ‖a j‖) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hle hsub
  have htotal : (∑' j, (m j : ℝ) * ‖a j‖) ≤ ∑' j : ℕ, v (j + K) := by
    apply le_of_tendsto_of_tendsto' ha.hasSum hsub.hasSum
    intro s
    exact Finset.sum_le_sum (fun j _ => hle j)
  obtain ⟨g, hg, hlocal⟩ := localized_pairStages_limit a m f 1 zero_le_one
    (fun u t => by simpa only [one_mul] using hLip u t) ha
  refine ⟨g, ?_, fun z s hz => hlocal z s (fun t ht => hz t ((ht.trans htotal).trans hK.le))⟩
  let q (n : ℤ) (j : ℕ) := (2 : ℂ)⁻¹ * (fourier (-n) (a j) + fourier (-n) (-(a j)))
  have hcontract (n : ℤ) (j : ℕ) : ‖q n j‖ ≤ 1 := by
    dsimp only [q, a]
    rw [arcPair_multiplier_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hbound := dyadic_shell_bound_of_stage_limit (pairStages a m f) g hg
    (fun n h => arcCoeffCLM n h) (fun n => (arcCoeffCLM n).continuous) q m ‖f‖
    (fun n => arcCoeff_bound n f)
    (fun n j => pairSmooth_pow_coeff n (a j) (pairStages a m f j) (m j))
    hcontract w hw W K
    (fun j n hlo hhi => ⟨dyadic_arcPair_attenuates (K + j) n hlo hhi,
      hcover (K + j) n hlo hhi⟩)
    (fun j => hdec (K + j))
  exact summable_int_of_dyadic_shell_bound _ ‖f‖ K (norm_nonneg _)
    (fun n => mul_nonneg (norm_nonneg _) (hw n)) hbound
```
