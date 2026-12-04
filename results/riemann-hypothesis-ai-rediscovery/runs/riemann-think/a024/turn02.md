```lean
open Set Filter
open scoped BigOperators Topology

theorem P_of_dyadic_inverse_partial_sums (m : ℕ → ℝ) (hm0 : m 0 = 0)
    (hm : DyadicMeanSquare m)
    (hseed : ∀ s : ℂ, 3 < s.re →
      HasSum (fun k : ℕ => ((m (k + 1) : ℂ) - (m k : ℂ)) *
        (((k + 1 : ℕ) : ℂ) ^ (-s))) ((riemannZeta s)⁻¹)) : P := by
  have hright (s : ℂ) (hs : 3 < s.re) :
      dyadicAbel m s = (riemannZeta s)⁻¹ := by
    let u (n : ℕ) := (n : ℂ) ^ (-s)
    let f (k : ℕ) := ((m (k + 1) : ℂ) - (m k : ℂ)) * u (k + 1)
    let G (n : ℕ) := (∑ k ∈ Finset.range n, f k) - (m n : ℂ) * u n
    have step (n : ℕ) :
        (m n : ℂ) * (u n - u (n + 1)) = G (n + 1) - G n := by
      simp only [G, Finset.sum_range_succ, f]
      ring
    have tel (a d : ℕ) :
        (∑ n ∈ Finset.Ico a (a + d), (m n : ℂ) * (u n - u (n + 1))) =
          G (a + d) - G a := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ih, step]
        ring
    have block (j : ℕ) :
        dyadicAbelBlock m j s = G (2 ^ (j + 1)) - G (2 ^ j) := by
      simpa only [dyadicAbelBlock, u, Nat.cast_add, Nat.cast_one, pow_succ,
        two_mul, mul_two] using tel (2 ^ j) (2 ^ j)
    have hG1 : G 1 = 0 := by simp [G, f, hm0]
    have partialSum (j : ℕ) :
        (∑ k ∈ Finset.range j, dyadicAbelBlock m k s) = G (2 ^ j) := by
      induction j with
      | zero => simpa only [Finset.sum_range_zero, pow_zero] using hG1.symm
      | succ j ih =>
        rw [Finset.sum_range_succ, ih, block]
        ring
    have hpow : Tendsto (fun j : ℕ => (2 : ℕ) ^ j) atTop atTop := by
      have aux (j : ℕ) : j < 2 ^ j := by
        induction j with
        | zero => decide
        | succ j ih => rw [pow_succ]; omega
      exact tendsto_atTop.2 fun N =>
        (eventually_ge_atTop N).mono (fun j hj => hj.trans (aux j).le)
    have hf : HasSum f ((riemannZeta s)⁻¹) := hseed s hs
    have hlim : Tendsto (fun j : ℕ => G (2 ^ j)) atTop (𝓝 ((riemannZeta s)⁻¹)) := by
      simpa only [G, u, Function.comp_apply, sub_zero] using
        (hf.tendsto_sum_nat.comp hpow).sub (dyadic_boundary_decay hm hs)
    obtain ⟨V, _, hsV, v, hv, hbound⟩ :=
      dyadic_local_majorant hm (show 1 / 2 < s.re by linarith)
    have hsum : Summable (fun j : ℕ => dyadicAbelBlock m j s) :=
      hv.of_norm_bounded (fun j => hbound j s hsV)
    have hlim' := hsum.hasSum.tendsto_sum_nat
    simp only [partialSum] at hlim'
    exact tendsto_nhds_unique hlim' hlim
  let H : Set ℂ := {z | 1 / 2 < z.re}
  let A : Set ℂ := {z | 0 < z.im}
  let B : Set ℂ := {z | z.re < 1}
  let U := (H ∩ A) ∪ (H ∩ B)
  have oH : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have oA : IsOpen A := isOpen_lt continuous_const Complex.continuous_im
  have oB : IsOpen B := isOpen_lt Complex.continuous_re continuous_const
  have oU : IsOpen U := (oH.inter oA).union (oH.inter oB)
  have cH : Convex ℝ H := by
    apply convex_halfSpace_gt (f := Complex.re)
    constructor <;> intros <;> simp
  have cA : Convex ℝ A := by
    apply convex_halfSpace_gt (f := Complex.im)
    constructor <;> intros <;> simp
  have cB : Convex ℝ B := by
    apply convex_halfSpace_lt (f := Complex.re)
    constructor <;> intros <;> simp
  have hmeet : ((H ∩ A) ∩ (H ∩ B)).Nonempty := by
    refine ⟨(⟨3 / 4, 1⟩ : ℂ), ?_⟩
    norm_num [H, A, B]
  have cU : IsPreconnected U := by
    obtain ⟨x, hxA, hxB⟩ := hmeet
    change IsPreconnected ((H ∩ A) ∪ (H ∩ B))
    apply IsPreconnected.union <;>
      first
      | exact hxA
      | exact hxB
      | exact (cH.inter cA).isPreconnected
      | exact (cH.inter cB).isPreconnected
      | exact x
  have hpole : (1 : ℂ) ∉ U := by norm_num [U, H, A, B]
  let F (z : ℂ) := dyadicAbel m z * riemannZeta z
  have hd : DifferentiableOn ℂ F U := by
    apply DifferentiableOn.mul
    · apply (dyadicAbel_diff hm).mono
      rintro z (hz | hz) <;> exact hz.1
    · intro z hz
      apply DifferentiableAt.differentiableWithinAt
      apply differentiableAt_riemannZeta
      rintro rfl
      exact hpole hz
  let p : ℂ := ⟨4, 1⟩
  have hpU : p ∈ U := Or.inl ⟨by norm_num [H, p], by norm_num [A, p]⟩
  have hlocal : F =ᶠ[𝓝 p] (fun _ : ℂ => (1 : ℂ)) := by
    have ho : IsOpen {z : ℂ | 3 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show p ∈ {z : ℂ | 3 < z.re} by norm_num [p])] with z hz
    change 3 < z.re at hz
    have hn := riemannZeta_ne_zero_of_one_le_re (show 1 ≤ z.re by linarith)
    simp [F, hright z hz, hn]
  have hid := (hd.analyticOnNhd oU).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const cU hpU hlocal
  apply P_iff_right_half_strip.mpr
  intro s hl hu hz
  have he := hid (show s ∈ U from Or.inr ⟨hl, hu⟩)
  simpa [F, hz] using he
```
