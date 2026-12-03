```lean
open Filter Topology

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
    exact (clip _ _).trans (by simpa only [sub_sub_sub_cancel_right] using
      abs_norm_sub_norm_le (u - c) (v - c))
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
    refine ⟨g, hg, hgc ▸ ?_, ?_⟩
    · exact_mod_cast hr.ne'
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
    rw [hsg z (by linarith), mul_zero]

theorem spectral_point_lift_to_addCircle (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ x : AddCircle (1 : ℝ), fourier 1 x = z := by
  refine ⟨((z.arg / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  calc
    _ = Complex.exp ((z.arg : ℂ) * Complex.I) := by
      rw [fourier_coe_apply]
      congr 1
      push_cast
      have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
      <;> ring
    _ = z := by simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

example (a : ℝ) : ‖(a : AddCircle (1 : ℝ))‖ ≤ ‖a‖ := by
  change ‖(QuotientAddGroup.mk a : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ))‖ ≤ ‖a‖
  exact?
```
