```lean
namespace BiasedPencil

open Set Filter Topology MeasureTheory

noncomputable section

def line (t : ℝ) : ℂ := ⟨1 / 2, t⟩

private theorem line_eq :
    line = fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by
  funext t
  apply Complex.ext <;> norm_num [line, Complex.mul_re, Complex.mul_im]

def pencil (A B : ℝ → ℂ) (t : ℝ) : ℂ :=
  A t * riemannZeta (line t) + B t * deriv riemannZeta (line t)

def HasPhase (P : ℝ → ℂ) (bias a b : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Icc a b) ∧ ∀ t ∈ Icc a b, ∃ r : ℝ, 0 < r ∧
    (P t).re = r * Real.cos (θ t) ∧ (P t).im + bias = r * Real.sin (θ t)

private theorem phase_samples {a b : ℝ} (hab : a ≤ b) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc a b)) (u : ℝ) :
    ∃ (n : ℕ) (x : Fin n → ℝ), Function.Injective x ∧
      (∀ i, x i ∈ Icc a b ∧ Real.cos (θ (x i)) = Real.cos u ∧
        Real.sin (θ (x i)) = Real.sin u) ∧
      |θ b - θ a| ≤ (2 * Real.pi) * ((n : ℝ) + 1) := by
  let l := (min (θ a) (θ b) - u) / (2 * Real.pi)
  let h := (max (θ a) (θ b) - u) / (2 * Real.pi)
  have hp : 0 < 2 * Real.pi := by positivity
  have hlh : l ≤ h := div_le_div_of_nonneg_right
    (sub_le_sub_right ((min_le_left _ _).trans (le_max_left _ _)) _) hp.le
  let n := (⌊h⌋ - ⌊l⌋).toNat
  have hn : (n : ℤ) = ⌊h⌋ - ⌊l⌋ :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono hlh))
  have hn' : (n : ℝ) = (⌊h⌋ : ℝ) - (⌊l⌋ : ℝ) := by exact_mod_cast hn
  let j (i : Fin n) : ℤ := ⌊l⌋ + 1 + (i.val : ℤ)
  have hits (i : Fin n) :
      ∃ t ∈ Icc a b, θ t = u + (j i : ℝ) * (2 * Real.pi) := by
    have hi := i.isLt
    have hj₁ : ⌊l⌋ + 1 ≤ j i := by dsimp [j]; omega
    have hj₂ : j i ≤ ⌊h⌋ := by dsimp [j]; omega
    have h₁ : l ≤ (j i : ℝ) :=
      (Int.lt_floor_add_one l).le.trans (by exact_mod_cast hj₁)
    have h₂ : (j i : ℝ) ≤ h :=
      (show (j i : ℝ) ≤ (⌊h⌋ : ℝ) by exact_mod_cast hj₂).trans (Int.floor_le h)
    have hlo : min (θ a) (θ b) ≤ u + (j i : ℝ) * (2 * Real.pi) := by
      linarith only [(div_le_iff₀ hp).mp h₁]
    have hhi : u + (j i : ℝ) * (2 * Real.pi) ≤ max (θ a) (θ b) := by
      linarith only [(le_div_iff₀ hp).mp h₂]
    rcases le_total (θ a) (θ b) with horder | horder
    · exact intermediate_value_Icc hab hθ
        ⟨by simpa only [min_eq_left horder] using hlo,
         by simpa only [max_eq_right horder] using hhi⟩
    · exact intermediate_value_Icc' hab hθ
        ⟨by simpa only [min_eq_right horder] using hlo,
         by simpa only [max_eq_left horder] using hhi⟩
  choose x hx he using hits
  refine ⟨n, x, ?_, ?_, ?_⟩
  · intro i k hik
    have H := (he i).symm.trans ((congrArg θ hik).trans (he k))
    have H' : (j i : ℝ) = (j k : ℝ) := mul_right_cancel₀ hp.ne' (add_left_cancel H)
    have H'' : j i = j k := by exact_mod_cast H'
    apply Fin.ext
    dsimp [j] at H''
    omega
  · intro i
    refine ⟨hx i, ?_, ?_⟩
    · rw [he i]
      exact Real.cos_add_int_mul_two_pi _ _
    · rw [he i]
      exact Real.sin_add_int_mul_two_pi _ _
  · have hd : h - l ≤ (n : ℝ) + 1 := by
      linarith only [Int.floor_le l, Int.lt_floor_add_one h, hn']
    calc
      |θ b - θ a| = max (θ a) (θ b) - min (θ a) (θ b) := by
        rcases le_total (θ a) (θ b) with ho | ho
        · rw [max_eq_right ho, min_eq_left ho, abs_of_nonneg (sub_nonneg.mpr ho)]
        · rw [max_eq_left ho, min_eq_right ho, abs_of_nonpos (sub_nonpos.mpr ho), neg_sub]
      _ = (2 * Real.pi) * (h - l) := by
        dsimp [h, l]
        field_simp [Real.pi_ne_zero] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd hp.le

theorem order_one {f : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ f z)
    (hz : f z = 0) (hd : deriv f z ≠ 0) : analyticOrderAt f z = 1 := by
  have hnt : analyticOrderAt f z ≠ ⊤ := by
    intro ht
    have he : f =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp ht
    have hv := he.deriv.eq_of_nhds
    change deriv f z = deriv (fun _ : ℂ => (0 : ℂ)) z at hv
    exact hd (by simpa using hv)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℕ∞) = analyticOrderAt f z :=
    WithTop.ne_top_iff_exists.mp hnt
  obtain ⟨g, hg, hu, he⟩ := ha.analyticOrderAt_eq_natCast.mp hk.symm
  have hfac : f =ᶠ[𝓝 z] (fun w : ℂ => (w-z)^k * g w) := by
    change ∀ᶠ w in 𝓝 z, f w = (w-z)^k * g w
    filter_upwards [he] with w hw
    simpa only [smul_eq_mul] using hw
  cases k with
  | zero => exact False.elim (hu (by simpa [hz] using hfac.eq_of_nhds.symm))
  | succ k =>
    cases k with
    | zero => simpa using hk.symm
    | succ k =>
      obtain ⟨b, _, _, hb⟩ := OrderSelector.peel_one (k + 1) hg hu
      exact False.elim (hd (by simpa using (hfac.deriv.trans hb).eq_of_nhds))

theorem analytic_line (t : ℝ) : AnalyticAt ℂ riemannZeta (line t) := by
  have hne : line t ≠ 1 := by
    intro H
    have H' := congrArg Complex.re H
    norm_num [line] at H'
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have H : ∀ᶠ w in 𝓝 (line t), w ≠ (1 : ℂ) := isOpen_compl_singleton.mem_nhds hne
  filter_upwards [H] with w hw
  exact differentiableAt_riemannZeta hw

theorem finite_simple_set (b : ℝ) :
    {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
      0 < ρ.im ∧ ρ.im ≤ b ∧ analyticOrderAt riemannZeta ρ = 1}.Finite := by
  let K := line '' Icc 0 b
  have hl : Continuous line := by rw [line_eq]; fun_prop
  have hK : IsCompact K := isCompact_Icc.image hl
  have hf : AnalyticOnNhd ℂ riemannZeta K := by
    rintro z ⟨t, _, rfl⟩
    exact analytic_line t
  apply ((MeromorphicOn.divisor riemannZeta K).finiteSupport hK).subset
  rintro ρ ⟨_, hre, hpos, hle, hord⟩
  have hρ : ρ ∈ K := ⟨ρ.im, ⟨hpos.le, hle⟩, Complex.ext hre.symm rfl⟩
  change MeromorphicOn.divisor riemannZeta K ρ ≠ 0
  rw [hf.meromorphicOn.divisor_apply hρ, (hf ρ hρ).meromorphicOrderAt_eq, hord]
  exact one_ne_zero

private theorem detected {a b t : ℝ} {A B : ℝ → ℂ} (ha : 0 < a)
    (ht : t ∈ Icc a b) (hz : riemannZeta (line t) = 0)
    (hi : (pencil A B t).im ≠ 0) :
    line t ∈ {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
      0 < ρ.im ∧ ρ.im ≤ b ∧ analyticOrderAt riemannZeta ρ = 1} := by
  have hd : deriv riemannZeta (line t) ≠ 0 := by
    intro H
    exact hi (by simp [pencil, hz, H])
  exact ⟨⟨hz, by norm_num [line], by norm_num [line]⟩, rfl, ha.trans_le ht.1,
    ht.2, order_one (analytic_line t) hz hd⟩

theorem avoids_small_bias {a b : ℝ} (ha : 0 < a) (A B : ℝ → ℂ)
    (hline : ∀ t ∈ Icc a b, (pencil A B t).re = 0 → riemannZeta (line t) = 0) :
    ∃ d > (0 : ℝ), ∀ δ : ℝ, 0 < |δ| → |δ| < d →
      ∀ t ∈ Icc a b, pencil A B t + (δ : ℂ) * Complex.I ≠ 0 := by
  classical
  let v (ρ : ℂ) : ℝ :=
    if (pencil A B ρ.im).im = 0 then 1 else |(pencil A B ρ.im).im|
  have hv (ρ : ℂ) : 0 < v ρ := by
    dsimp only [v]
    split_ifs with h
    · exact zero_lt_one
    · exact abs_pos.mpr h
  let W : Finset ℝ := insert 1 ((finite_simple_set b).toFinset.image v)
  have hW : W.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let d := W.min' hW
  have hdW : d ∈ W := Finset.min'_mem W hW
  have hd : 0 < d := by
    rcases Finset.mem_insert.mp hdW with h | h
    · rw [h]; exact zero_lt_one
    · obtain ⟨ρ, _, he⟩ := Finset.mem_image.mp h
      exact he ▸ hv ρ
  refine ⟨d, hd, ?_⟩
  intro δ hδ hsmall t ht hzero
  have hr : (pencil A B t).re = 0 := by
    simpa [Complex.mul_re] using congrArg Complex.re hzero
  have hi : (pencil A B t).im = -δ := by
    have H : (pencil A B t).im + δ = 0 := by
      simpa [Complex.mul_im] using congrArg Complex.im hzero
    linarith only [H]
  have hn : (pencil A B t).im ≠ 0 := by
    rw [hi]
    exact neg_ne_zero.mpr (abs_pos.mp hδ)
  have hs := detected ha ht (hline t ht hr) hn
  have hm : v (line t) ∈ W := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨line t, (finite_simple_set b).mem_toFinset.mpr hs, rfl⟩)
  have hbd : d ≤ v (line t) := Finset.min'_le W _ hm
  change d ≤ (if (pencil A B t).im = 0 then 1 else |(pencil A B t).im|) at hbd
  rw [if_neg hn, hi, abs_neg] at hbd
  exact (not_lt_of_ge hbd) hsmall

theorem simple_count_of_biased_phases
    {a b δ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ)
    (A B : ℝ → ℂ) (p q : ℝ → ℝ)
    (hline : ∀ t ∈ Icc a b, (pencil A B t).re = 0 → riemannZeta (line t) = 0)
    (hp : HasPhase (pencil A B) δ a b p) (hq : HasPhase (pencil A B) (-δ) a b q) :
    |p b - p a| + |q b - q a| ≤
      (2 * Real.pi) * ((simpleCriticalZeroCount b : ℝ) + 2) := by
  classical
  obtain ⟨n, x, hix, hx, hn⟩ := phase_samples hab hp.1 (-(Real.pi / 2))
  obtain ⟨m, y, hiy, hy, hm⟩ := phase_samples hab hq.1 (Real.pi / 2)
  have hpx (i : Fin n) :
      (pencil A B (x i)).re = 0 ∧ (pencil A B (x i)).im < 0 := by
    obtain ⟨ht, hc, hs⟩ := hx i
    obtain ⟨r, hr, hre, him⟩ := hp.2 _ ht
    have H : (pencil A B (x i)).im + δ = -r := by simpa [hs] using him
    exact ⟨by simpa [hc] using hre, by linarith⟩
  have hqy (i : Fin m) :
      (pencil A B (y i)).re = 0 ∧ 0 < (pencil A B (y i)).im := by
    obtain ⟨ht, hc, hs⟩ := hy i
    obtain ⟨r, hr, hre, him⟩ := hq.2 _ ht
    have H : (pencil A B (y i)).im + -δ = r := by simpa [hs] using him
    exact ⟨by simpa [hc] using hre, by linarith⟩
  have hxy (i : Fin n) (k : Fin m) : x i ≠ y k := by
    intro he
    have H := (hpx i).2
    rw [he] at H
    exact (not_lt_of_ge (hqy k).2.le) H
  let S : Set ℂ := {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
    0 < ρ.im ∧ ρ.im ≤ b ∧ analyticOrderAt riemannZeta ρ = 1}
  let z (i : Fin n ⊕ Fin m) := line (Sum.elim x y i)
  have hinj : Function.Injective z := by
    intro i k H
    have he : Sum.elim x y i = Sum.elim x y k := congrArg Complex.im H
    cases i with
    | inl i =>
      cases k with
      | inl k => exact congrArg Sum.inl (hix he)
      | inr k => exact (hxy i k he).elim
    | inr i =>
      cases k with
      | inl k => exact (hxy k i he.symm).elim
      | inr k => exact congrArg Sum.inr (hiy he)
  have hsub : Set.range z ⊆ S := by
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl i => exact detected ha (hx i).1 (hline _ (hx i).1 (hpx i).1) (hpx i).2.ne
    | inr i => exact detected ha (hy i).1 (hline _ (hy i).1 (hqy i).1) (hqy i).2.ne'
  have hcount : n + m ≤ simpleCriticalZeroCount b := calc
    n + m = (Set.range z).ncard := by
      simpa [Nat.card_eq_fintype_card] using (Set.ncard_range_of_injective hinj).symm
    _ ≤ S.ncard := Set.ncard_le_ncard hsub (finite_simple_set b)
  have hc : (n : ℝ) + (m : ℝ) ≤ (simpleCriticalZeroCount b : ℝ) := by
    exact_mod_cast hcount
  calc
    _ ≤ (2 * Real.pi) * ((n : ℝ) + 1) + (2 * Real.pi) * ((m : ℝ) + 1) :=
      add_le_add hn hm
    _ = (2 * Real.pi) * ((n : ℝ) + (m : ℝ) + 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hc (le_refl (2 : ℝ))) (by positivity)

private theorem vertical_derivative {F : ℂ → ℂ} (t : ℝ)
    (hd : DifferentiableAt ℂ F (line t)) (hr : ∀ u, (F (line u)).im = 0) :
    (deriv F (line t)).re = 0 := by
  have hcast : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t :=
    Complex.ofRealCLM.hasDerivAt
  have hl : HasDerivAt line Complex.I t := by
    rw [line_eq]
    simpa using (hcast.mul_const Complex.I).const_add (1 / 2 : ℂ)
  have hF : HasDerivAt (F ∘ line) (Complex.I * deriv F (line t)) t := by
    simpa [smul_eq_mul, mul_comm] using hd.hasDerivAt.scomp t hl
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hF
  change HasDerivAt (fun u : ℝ => (F (line u)).im) ((Complex.I * deriv F (line t)).im) t at hi
  rw [show (fun u : ℝ => (F (line u)).im) = fun _ => 0 from funext hr] at hi
  simpa [Complex.mul_im] using hi.deriv.symm

theorem completion_detects (H : ℂ → ℂ) (c : ℝ → ℝ) (t : ℝ)
    (hH : DifferentiableAt ℂ H (line t)) (hnz : H (line t) ≠ 0)
    (hr : ∀ u, (H (line u) * riemannZeta (line u)).im = 0) :
    (pencil (fun u => H (line u) + (c u : ℂ) * deriv H (line u))
      (fun u => (c u : ℂ) * H (line u)) t).re = 0 ↔ riemannZeta (line t) = 0 := by
  let F : ℂ → ℂ := fun z => H z * riemannZeta z
  have hd := hH.hasDerivAt.mul (analytic_line t).differentiableAt.hasDerivAt
  have hD : deriv F (line t) =
      deriv H (line t) * riemannZeta (line t) + H (line t) * deriv riemannZeta (line t) :=
    hd.deriv
  have hR : (deriv F (line t)).re = 0 :=
    vertical_derivative t hd.differentiableAt hr
  have hP : pencil (fun u => H (line u) + (c u : ℂ) * deriv H (line u))
      (fun u => (c u : ℂ) * H (line u)) t =
      F (line t) + (c t : ℂ) * deriv F (line t) := by
    rw [hD]
    dsimp [pencil, F]
    ring
  rw [hP]
  have hval : (F (line t) + (c t : ℂ) * deriv F (line t)).re = (F (line t)).re := by
    simp [Complex.mul_re, hR]
  rw [hval]
  constructor
  · intro h
    have hz : F (line t) = 0 := Complex.ext h (hr t)
    exact (mul_eq_zero.mp hz).resolve_left hnz
  · intro h
    simp [F, h]

private theorem negative_ray {w : ℂ} {δ : ℝ}
    (hr : (w^2 + (δ : ℂ)^2).re < 0) (hi : (w^2 + (δ : ℂ)^2).im = 0) :
    w.re = 0 ∧ w.im ≠ 0 := by
  have hr' : w.re*w.re - w.im*w.im + δ*δ < 0 := by
    simpa [pow_two, Complex.mul_re] using hr
  have hi' : w.re*w.im + w.im*w.re = 0 := by
    simpa [pow_two, Complex.mul_im] using hi
  have him : w.im ≠ 0 := by
    intro h
    rw [h] at hr'
    nlinarith only [hr', sq_nonneg w.re, sq_nonneg δ]
  have hp : w.re*w.im = 0 := by linarith only [hi']
  exact ⟨(mul_eq_zero.mp hp).resolve_right him, him⟩

/-- A single phase suffices for the product of the opposite biases:
each hit of its negative real ray detects a distinct simple zero. -/
theorem simple_count_of_product_phase
    {a b δ : ℝ} (ha : 0 < a) (hab : a ≤ b) (A B : ℝ → ℂ) (θ : ℝ → ℝ)
    (hline : ∀ t ∈ Icc a b, (pencil A B t).re = 0 → riemannZeta (line t) = 0)
    (hθ : HasPhase (fun t => (pencil A B t)^2 + (δ : ℂ)^2) 0 a b θ) :
    |θ b - θ a| ≤ (2 * Real.pi) * ((simpleCriticalZeroCount b : ℝ) + 1) := by
  classical
  obtain ⟨n, x, hix, hx, hn⟩ := phase_samples hab hθ.1 Real.pi
  let z (i : Fin n) := line (x i)
  have hz : Function.Injective z := fun i j he => hix (congrArg Complex.im he)
  let S : Set ℂ := {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
    0 < ρ.im ∧ ρ.im ≤ b ∧ analyticOrderAt riemannZeta ρ = 1}
  have hsub : Set.range z ⊆ S := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨ht, hc, hs⟩ := hx i
    obtain ⟨r, hr, hre, him⟩ := hθ.2 _ ht
    have h₁ : ((pencil A B (x i))^2 + (δ : ℂ)^2).re < 0 := by
      calc
        _ = r * Real.cos (θ (x i)) := hre
        _ < 0 := by rw [hc, Real.cos_pi]; linarith
    have h₂ : ((pencil A B (x i))^2 + (δ : ℂ)^2).im = 0 := by
      simpa [hs] using him
    obtain ⟨h₃, h₄⟩ := negative_ray h₁ h₂
    exact detected ha ht (hline _ ht h₃) h₄
  have hcount : n ≤ simpleCriticalZeroCount b := calc
    n = (Set.range z).ncard := by simpa using (Set.ncard_range_of_injective hz).symm
    _ ≤ S.ncard := Set.ncard_le_ncard hsub (finite_simple_set b)
  have hc : (n : ℝ) ≤ (simpleCriticalZeroCount b : ℝ) := by exact_mod_cast hcount
  exact hn.trans (mul_le_mul_of_nonneg_left (add_le_add hc (le_refl (1 : ℝ))) (by positivity))

theorem product_majorant (G W : ℂ) (δ : ℝ) :
    ‖G^2 + (δ : ℂ)^2 * W^2‖ ≤ ‖G‖^2 + δ^2 * ‖W‖^2 := by
  calc
    _ ≤ ‖G^2‖ + ‖(δ : ℂ)^2 * W^2‖ := norm_add_le _ _
    _ = _ := by simp [norm_mul, norm_pow, Real.norm_eq_abs, sq_abs]

/-- On a nonvanishing integration edge the logarithm of the biased product
costs one log of the second moment, with a quadratic perturbation budget. -/
theorem product_log_budget {a b C δ : ℝ} (hab : a ≤ b) (hC : 0 < C)
    (G W : ℝ → ℂ) (hG : Continuous G) (hW : Continuous W)
    (hne : ∀ t ∈ Icc a b, G t ^ 2 + (δ : ℂ)^2 * W t ^ 2 ≠ 0)
    (hbudget : (∫ t in a..b, ‖G t‖^2 + δ^2 * ‖W t‖^2) ≤ (b-a)*C) :
    (∫ t in a..b, Real.log ‖G t ^ 2 + (δ : ℂ)^2 * W t ^ 2‖) ≤
      (b-a) * Real.log C := by
  let Z := fun t => G t ^ 2 + (δ : ℂ)^2 * W t ^ 2
  let M := fun t => ‖G t‖^2 + δ^2 * ‖W t‖^2
  have hZ : Continuous Z := by dsimp [Z]; fun_prop
  have hM : Continuous M := by dsimp [M]; fun_prop
  have hI : ContinuousOn (fun t => Real.log ‖Z t‖) (uIcc a b) := by
    apply hZ.norm.continuousOn.log
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (norm_pos_iff.mpr (hne t ht)).ne'
  have hJ : Continuous (fun t => C⁻¹ * M t) := continuous_const.mul hM
  have hU : Continuous (fun t => Real.log C - 1 + C⁻¹ * M t) := continuous_const.add hJ
  have hpt (t : ℝ) (ht : t ∈ Icc a b) :
      Real.log ‖Z t‖ ≤ Real.log C - 1 + C⁻¹ * M t := by
    have hp : 0 < ‖Z t‖ := norm_pos_iff.mpr (hne t ht)
    have H := Real.log_le_sub_one_of_pos (div_pos hp hC)
    rw [Real.log_div hp.ne' hC.ne'] at H
    have hm : ‖Z t‖ / C ≤ M t / C :=
      div_le_div_of_nonneg_right (product_majorant (G t) (W t) δ) hC.le
    calc
      _ ≤ Real.log C - 1 + ‖Z t‖ / C := by linarith only [H]
      _ ≤ Real.log C - 1 + M t / C := add_le_add (le_refl _) hm
      _ = _ := by ring
  calc
    _ ≤ ∫ t in a..b, Real.log C - 1 + C⁻¹ * M t :=
      intervalIntegral.integral_mono_on hab hI.intervalIntegrable (hU.intervalIntegrable _ _) hpt
    _ = (b-a)*(Real.log C-1) + C⁻¹ * (∫ t in a..b, M t) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hJ.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    _ ≤ (b-a)*(Real.log C-1) + C⁻¹ * ((b-a)*C) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hbudget (inv_pos.mpr hC).le)
    _ = _ := by field_simp [hC.ne'] <;> ring

end
end BiasedPencil
```
