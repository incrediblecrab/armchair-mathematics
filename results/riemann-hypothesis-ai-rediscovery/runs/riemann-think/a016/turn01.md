```lean
open Set Filter
open scoped Topology BigOperators

theorem P_of_dyadic_mean_square_inverse_coefficients
    (m : ℕ → ℝ) (hm0 : m 0 = 0) (hm : DyadicMeanSquare m)
    (hinv : ∀ s : ℂ, 3 < s.re →
      HasSum (fun n : ℕ => ((m (n + 1) : ℂ) - (m n : ℂ)) *
        (((n + 1 : ℕ) : ℂ) ^ (-s))) (riemannZeta s)⁻¹) : P := by
  have hfar (s : ℂ) (hs : 3 < s.re) : dyadicAbel m s = (riemannZeta s)⁻¹ := by
    let v (n : ℕ) : ℂ := (m n : ℂ)
    let f (n : ℕ) : ℂ := (n : ℂ) ^ (-s)
    let d (n : ℕ) := (v (n + 1) - v n) * f (n + 1)
    -- Subtract the endpoint term so that each Abel block telescopes exactly.
    let G (n : ℕ) := (∑ k ∈ Finset.range n, d k) - v n * f n
    have hstep (n : ℕ) :
        (m n : ℂ) * ((n : ℂ) ^ (-s) - ((n : ℂ) + 1) ^ (-s)) =
          G (n + 1) - G n := by
      simp only [G, Finset.sum_range_succ, d, v, f, Nat.cast_add, Nat.cast_one]
      ring
    have htel (a n : ℕ) :
        (∑ k ∈ Finset.range n, (G (a + k + 1) - G (a + k))) =
          G (a + n) - G a := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        change G (a + n) - G a + (G (a + n + 1) - G (a + n)) =
          G (a + n + 1) - G a
        ring
    have hblock (j : ℕ) :
        dyadicAbelBlock m j s = G (2 ^ (j + 1)) - G (2 ^ j) := by
      have hlen : 2 * (2 : ℕ) ^ j - 2 ^ j = 2 ^ j := by omega
      have hend : (2 : ℕ) ^ (j + 1) = 2 ^ j + 2 ^ j := by
        rw [pow_succ]
        omega
      simp only [dyadicAbelBlock, hstep, Finset.sum_Ico_eq_sum_range, hlen, hend]
      simpa only [Nat.add_comm] using htel (2 ^ j) (2 ^ j)
    have hpre (J : ℕ) :
        (∑ j ∈ Finset.range J, dyadicAbelBlock m j s) = G (2 ^ J) := by
      induction J with
      | zero => simp [G, d, v, f, hm0]
      | succ J ih =>
        rw [Finset.sum_range_succ, ih, hblock]
        ring
    obtain ⟨U, _, hsU, u, hu, hb⟩ :=
      dyadic_local_majorant hm (s := s) (by linarith)
    have hsum : Summable (fun j => dyadicAbelBlock m j s) :=
      hu.of_norm_bounded (fun j => hb j s hsU)
    have hA : Tendsto (fun J : ℕ => G (2 ^ J)) atTop (𝓝 (dyadicAbel m s)) := by
      simpa only [hpre, dyadicAbel] using hsum.hasSum.tendsto_sum_nat
    have hpow : Tendsto (fun J : ℕ => (2 : ℕ) ^ J) atTop atTop := by
      have hg (j : ℕ) : j < (2 : ℕ) ^ j := by
        induction j with
        | zero => decide
        | succ j ih => rw [pow_succ]; omega
      exact tendsto_atTop.2 (fun n =>
        (eventually_ge_atTop n).mono (fun j hj => hj.trans (hg j).le))
    have hdir : HasSum d (riemannZeta s)⁻¹ := hinv s hs
    have hpart : Tendsto (fun J : ℕ => ∑ k ∈ Finset.range (2 ^ J), d k)
        atTop (𝓝 (riemannZeta s)⁻¹) := hdir.tendsto_sum_nat.comp hpow
    have hbd : Tendsto (fun J : ℕ => v (2 ^ J) * f (2 ^ J)) atTop (𝓝 0) :=
      dyadic_boundary_decay hm hs
    have hB : Tendsto (fun J : ℕ => G (2 ^ J)) atTop (𝓝 (riemannZeta s)⁻¹) := by
      simpa only [G, sub_zero] using hpart.sub hbd
    exact tendsto_nhds_unique hA hB

  -- This connected domain reaches the Dirichlet half-plane, contains the
  -- entire target strip, and avoids the pole without assigning it a value.
  let H := {z : ℂ | 1 / 2 < z.re}
  let L := {z : ℂ | z.re < 1}
  let V := {z : ℂ | 0 < z.im}
  let U := (H ∩ L) ∪ (H ∩ V)
  have hoH : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hoL : IsOpen L := isOpen_lt Complex.continuous_re continuous_const
  have hoV : IsOpen V := isOpen_lt continuous_const Complex.continuous_im
  have ho : IsOpen U := (hoH.inter hoL).union (hoH.inter hoV)
  have cvH : Convex ℝ H := by
    apply convex_halfSpace_gt (f := Complex.re)
    constructor <;> intros <;> simp
  have cvL : Convex ℝ L := by
    apply convex_halfSpace_lt (f := Complex.re)
    constructor <;> intros <;> simp
  have cvV : Convex ℝ V := by
    apply convex_halfSpace_gt (f := Complex.im)
    constructor <;> intros <;> simp
  have hpc : IsPreconnected U := by
    have hi : ((H ∩ L) ∩ (H ∩ V)).Nonempty := by
      refine ⟨(⟨3 / 4, 1⟩ : ℂ), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num [H, L, V]
    change IsPreconnected ((H ∩ L) ∪ (H ∩ V))
    apply IsPreconnected.union <;> first
      | exact hi
      | exact (cvH.inter cvL).isPreconnected
      | exact (cvH.inter cvV).isPreconnected
  have hsub : U ⊆ H := by
    rintro z (hz | hz) <;> exact hz.1
  have hpole : (1 : ℂ) ∉ U := by
    rintro (hz | hz)
    · have h : (1 : ℂ).re < 1 := hz.2
      norm_num at h
    · have h : 0 < (1 : ℂ).im := hz.2
      norm_num at h
  have hd : DifferentiableOn ℂ (fun z => riemannZeta z * dyadicAbel m z) U := by
    intro z hz
    have hn : z ≠ 1 := by rintro rfl; exact hpole hz
    exact (differentiableAt_riemannZeta hn).differentiableWithinAt.mul
      (((dyadicAbel_diff hm).mono hsub) z hz)
  let c : ℂ := ⟨4, 1⟩
  have hc : c ∈ U := Or.inr ⟨by norm_num [H, c], by norm_num [V, c]⟩
  have ho3 : IsOpen {z : ℂ | 3 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hloc : (fun z => riemannZeta z * dyadicAbel m z) =ᶠ[𝓝 c]
      (fun _ => (1 : ℂ)) := by
    filter_upwards [ho3.mem_nhds (show c ∈ {z : ℂ | 3 < z.re} by norm_num [c])] with z hz
    change 3 < z.re at hz
    change riemannZeta z * dyadicAbel m z = 1
    rw [hfar z hz, mul_inv_cancel₀
      (riemannZeta_ne_zero_of_one_le_re (show 1 ≤ z.re by linarith))]
  have he := (hd.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hpc hc hloc
  apply P_iff_right_half_strip.mpr
  intro s hl hu hz
  have hsU : s ∈ U := Or.inl ⟨hl, hu⟩
  have h : riemannZeta s * dyadicAbel m s = 1 := he hsU
  simp [hz] at h
```
