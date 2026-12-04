```lean
namespace BoundaryPhase

open Filter Topology Set
noncomputable section

def slope (F : ℂ → ℂ) (t : ℝ) : ℝ := (deriv F (t : ℂ) / F (t : ℂ)).re

def theta (c : ℝ) (F : ℂ → ℂ) (t : ℝ) : ℝ := -Real.arctan (c * slope F t)

private theorem pole_atTop {f : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (h : Tendsto (fun δ => δ * f δ) (𝓝[>] 0) (𝓝 q)) :
    Tendsto f (𝓝[>] 0) atTop := by
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_atTop.2
  intro M
  have he := (tendsto_order.mp (h.sub (hid.mul_const M))).1 0 (by simpa using hq)
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  filter_upwards [he, hp] with δ hd hδ
  change 0 < δ * f δ - δ * M at hd
  by_contra! hbad
  linarith only [mul_le_mul_of_nonneg_left hbad.le hδ.le, hd]

theorem theta_sides {F J : ℂ → ℂ} {r c : ℝ} (hc : 0 < c)
    (hJ : ContinuousAt J (r : ℂ)) (hp : 0 < (J (r : ℂ)).re)
    (he : ∀ᶠ z in 𝓝 (r : ℂ), z ≠ (r : ℂ) →
      (z-r) * (deriv F z / F z) = J z) :
    Tendsto (fun δ => theta c F (r-δ)) (𝓝[>] 0) (𝓝 (Real.pi/2)) ∧
    Tendsto (fun δ => theta c F (r+δ)) (𝓝[>] 0) (𝓝 (-(Real.pi/2))) := by
  have side (s : ℝ) (hs : s ≠ 0) :
      Tendsto (fun δ => s * (c * slope F (r+s*δ))) (𝓝[>] 0) atTop := by
    let x := fun δ : ℝ => ((r + s*δ : ℝ) : ℂ)
    have hxcont : Continuous x := by dsimp [x]; fun_prop
    have ht₀ : Tendsto x (𝓝 0) (𝓝 (r : ℂ)) := by simpa [x] using hxcont.tendsto 0
    have ht : Tendsto x (𝓝[>] 0) (𝓝 (r : ℂ)) := ht₀.mono_left nhdsWithin_le_nhds
    have hj : Tendsto (fun δ => (J (x δ)).re) (𝓝[>] 0) (𝓝 (J (r : ℂ)).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hJ.tendsto.comp ht)
    apply pole_atTop (mul_pos hc hp)
    apply (hj.const_mul c).congr'
    have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    filter_upwards [ht.eventually he, hpos] with δ hδ hd
    have hne : r + s*δ ≠ r := fun h => (mul_ne_zero hs hd.ne') (by linarith only [h])
    have hn : x δ ≠ (r : ℂ) := by
      change ((r + s*δ : ℝ) : ℂ) ≠ (r : ℂ)
      exact_mod_cast hne
    have hr : (s*δ) * (deriv F (x δ) / F (x δ)).re = (J (x δ)).re := by
      simpa only [x, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_self, zero_mul, sub_zero, add_sub_cancel_left]
        using congrArg Complex.re (hδ hn)
    change c * (J (x δ)).re = δ * (s * (c * slope F (r+s*δ)))
    rw [← hr]
    dsimp [slope, x]
    ring
  have ha := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  constructor
  · simpa [theta, Function.comp_def, sub_eq_add_neg, Real.arctan_neg] using
      ha.comp (side (-1) (by norm_num))
  · simpa [theta, Function.comp_def] using (ha.comp (side 1 one_ne_zero)).neg

theorem straight_log {u v : ℝ} (huv : u ≤ v) (f d : ℝ → ℝ)
    (hf : ContinuousOn f (Icc u v)) (hd : ContinuousOn d (Icc u v))
    (hn : ∀ t ∈ Icc u v, f t ≠ 0) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc u v) ∧
      (∀ t ∈ Icc u v, Complex.exp (L t) = (f t : ℂ) - Complex.I * (d t : ℂ)) ∧
      (L v).im - (L u).im = -Real.arctan (d v / f v) - (-Real.arctan (d u / f u)) := by
  let q := fun t => f t / f u
  let w := fun t => (1 : ℂ) - Complex.I * ((d t / f t : ℝ) : ℂ)
  have hu₀ := hn u ⟨le_rfl, huv⟩
  have hq : ContinuousOn q (Icc u v) := hf.div_const _
  have hqu : q u = 1 := div_self hu₀
  have hpos (t : ℝ) (ht : t ∈ Icc u v) : 0 < q t := by
    by_contra! hle
    have hsub : Icc u t ⊆ Icc u v := fun x hx => ⟨hx.1, hx.2.trans ht.2⟩
    have hz : (0 : ℝ) ∈ q '' Icc u t :=
      intermediate_value_Icc' ht.1 (hq.mono hsub) ⟨hle, by rw [hqu]; norm_num⟩
    obtain ⟨x, hx, hx₀⟩ := hz
    exact (div_ne_zero (hn x (hsub hx)) hu₀) hx₀
  have hw : ContinuousOn w (Icc u v) :=
    continuousOn_const.sub (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (hd.div hf hn)))
  have hre (t : ℝ) : (w t).re = 1 := by simp [w, Complex.mul_re]
  have hsl (t : ℝ) : w t ∈ Complex.slitPlane := Or.inl (by rw [hre]; norm_num)
  have hw₀ (t : ℝ) : w t ≠ 0 := by
    intro hz
    have h := hre t
    simp [hz] at h
  have hang (t : ℝ) : (Complex.log (w t)).im = -Real.arctan (d t / f t) := by
    change (w t).arg = _
    have hr : 0 < (w t).re := by rw [hre]; norm_num
    have hh : (w t).arg = Real.arctan ((w t).im / (w t).re) := by
      first | exact Complex.arg_of_re_pos hr | exact?
    rw [hh]
    simp [w, Complex.mul_re, Complex.mul_im, Real.arctan_neg]
  let L := fun t => ((Real.log (q t) : ℝ) : ℂ) + Complex.log (f u : ℂ) + Complex.log (w t)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro t ht
    exact ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((hq t ht).log (hpos t ht).ne')).add continuousWithinAt_const).add
      ((Complex.hasDerivAt_log (hsl t)).continuousAt.comp_continuousWithinAt (hw t ht))
  · intro t ht
    have hfu : (f u : ℂ) ≠ 0 := by exact_mod_cast hu₀
    have hft : (f t : ℂ) ≠ 0 := by exact_mod_cast hn t ht
    have hprod : (q t : ℂ) * (f u : ℂ) = (f t : ℂ) := by
      exact_mod_cast div_mul_cancel₀ (f t) hu₀
    dsimp only [L]
    rw [Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hpos t ht),
      Complex.exp_log hfu, Complex.exp_log (hw₀ t), hprod]
    dsimp [w]
    push_cast
    field_simp [hft] <;> ring
  · simp only [L, Complex.add_im, Complex.ofReal_im, zero_add, hang]
    ring

def previous (r : ℕ → ℝ) (u δ : ℝ) : ℕ → ℝ
  | 0 => u
  | j+1 => r j + δ

def meshChange (θ : ℝ → ℝ) (r : ℕ → ℝ) (A : ℕ → ℝ → ℝ)
    (u v : ℝ) (k : ℕ) (δ : ℝ) : ℝ :=
  (∑ j ∈ Finset.range k, (θ (r j - δ) - θ (previous r u δ j) + A j δ))
    + θ v - θ (previous r u δ k)

theorem telescope (θ : ℝ → ℝ) (r : ℕ → ℝ) (A : ℕ → ℝ → ℝ) (u v δ : ℝ) (k : ℕ) :
    meshChange θ r A u v k δ = θ v - θ u +
      ∑ j ∈ Finset.range k, (θ (r j-δ) - θ (r j+δ) + A j δ) := by
  induction k with
  | zero => simp [meshChange, previous]
  | succ k ih =>
    unfold meshChange at ih ⊢
    simp only [Finset.sum_range_succ, previous]
    linarith only [ih]

theorem mesh_limit (θ : ℝ → ℝ) (r : ℕ → ℝ) (A : ℕ → ℝ → ℝ) (n : ℕ → ℕ)
    (u v : ℝ) (k : ℕ)
    (hL : ∀ j ∈ Finset.range k, Tendsto (fun δ => θ (r j-δ)) (𝓝[>] 0) (𝓝 (Real.pi/2)))
    (hR : ∀ j ∈ Finset.range k, Tendsto (fun δ => θ (r j+δ)) (𝓝[>] 0) (𝓝 (-(Real.pi/2))))
    (hA : ∀ j ∈ Finset.range k, Tendsto (A j) (𝓝[>] 0) (𝓝 (-((n j : ℝ)*Real.pi)))) :
    Tendsto (meshChange θ r A u v k) (𝓝[>] 0)
      (𝓝 (θ v - θ u + Real.pi * ∑ j ∈ Finset.range k, (1-(n j : ℝ)))) := by
  have term (j : ℕ) (hj : j ∈ Finset.range k) :
      Tendsto (fun δ => θ (r j-δ) - θ (r j+δ) + A j δ) (𝓝[>] 0)
        (𝓝 (Real.pi * (1-(n j : ℝ)))) := by
    convert ((hL j hj).sub (hR j hj)).add (hA j hj) using 2 <;> ring
  have hs : Tendsto
      (fun δ => ∑ j ∈ Finset.range k, (θ (r j-δ) - θ (r j+δ) + A j δ)) (𝓝[>] 0)
      (𝓝 (∑ j ∈ Finset.range k, Real.pi * (1-(n j : ℝ)))) := by
    first | exact tendsto_finset_sum _ term | exact tendsto_finsetSum _ term
  change Tendsto (fun δ => meshChange θ r A u v k δ) _ _
  simp_rw [telescope]
  rw [Finset.mul_sum]
  exact tendsto_const_nhds.add hs

theorem weight_le_simple (n : ℕ → ℕ) (k : ℕ) :
    (∑ j ∈ Finset.range k, (1-(n j : ℝ))) ≤
      (((Finset.range k).filter (fun j => n j = 0)).card : ℝ) := by
  calc
    _ ≤ ∑ j ∈ Finset.range k, (if n j = 0 then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs with h
      · simp [h]
      · have hh : (1 : ℝ) ≤ (n j : ℝ) := by
          exact_mod_cast (show 1 ≤ n j from Nat.pos_of_ne_zero h)
        linarith
    _ = _ := by rw [← Finset.sum_filter]; simp

end
end BoundaryPhase
```
