```lean
namespace BiasedPencil

open Set Filter Topology

noncomputable section

def line (t : ℝ) : ℂ := ⟨1 / 2, t⟩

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
    simpa only [smul_eq_mul] using he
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
  have hl : Continuous line := by
    first
    | unfold line; fun_prop
    | have he : line = fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by
        funext t
        apply Complex.ext <;> norm_num [line, Complex.mul_re, Complex.mul_im]
      rw [he]
      fun_prop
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

/-- Opposite rays of the two biased pencils detect disjoint simple zeros,
even if the unperturbed pencil has zeros on the counting interval. -/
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
  have hsimple {t : ℝ} (ht : t ∈ Icc a b) (hr : (pencil A B t).re = 0)
      (hi : (pencil A B t).im ≠ 0) : line t ∈ S := by
    have hz := hline t ht hr
    have hd : deriv riemannZeta (line t) ≠ 0 := by
      intro H
      exact hi (by simp [pencil, hz, H])
    exact ⟨⟨hz, by norm_num [line], by norm_num [line]⟩, rfl, ha.trans_le ht.1,
      ht.2, order_one (analytic_line t) hz hd⟩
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
    | inl i => exact hsimple (hx i).1 (hpx i).1 (hpx i).2.ne
    | inr i => exact hsimple (hy i).1 (hqy i).1 (hqy i).2.ne'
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

end
end BiasedPencil
```
