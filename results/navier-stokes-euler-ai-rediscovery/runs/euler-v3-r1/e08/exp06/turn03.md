```lean
namespace CircleDistortion
open Filter

theorem acceleration_coefficient_limit
    {d w acc : ℕ → ℝ} {p₁ p₄ : ℝ → ℝ} {L H c B : ℝ}
    (hL : 0 < L) (hd : ∀ n, 0 < d n) (hw : ∀ n, 0 < w n)
    (hd₀ : Tendsto d atTop (nhds 0))
    (hb : Tendsto (fun n => (w n - 1) / d n ^ 2) atTop (nhds B))
    (hc : ContinuousAt p₄ 0)
    (hsample : ∀ r > 0, ∃ s ∈ Ioo 0 r, p₁ r / r - H = r ^ 2 * p₄ s / 6)
    (he : ∀ n, acc n + c ^ 2 * (w n - 1 / w n ^ 3) =
      -(L ^ 4) * w n * (p₁ (d n * L * w n) / (d n * L * w n) - H)) :
    Tendsto (fun n => acc n / d n ^ 2) atTop
      (nhds (-(L ^ 6) * p₄ 0 / 6 - 4 * c ^ 2 * B)) := by
  let b := fun n => (w n - 1) / d n ^ 2
  have hb' : Tendsto b atTop (nhds B) := hb
  have tc (x : ℝ) : Tendsto (fun _ : ℕ => x) atTop (nhds x) := tendsto_const_nhds
  have hw₁ : Tendsto w atTop (nhds 1) := by
    have hi : w = fun n => d n ^ 2 * b n + 1 := by
      funext n
      dsimp [b]
      field_simp [(hd n).ne'] <;> ring
    rw [hi]
    simpa using ((hd₀.pow 2).mul hb').add (tc 1)
  choose s hs hq using fun n =>
    hsample (d n * L * w n) (mul_pos (mul_pos (hd n) hL) (hw n))
  have hr₀ : Tendsto (fun n => d n * L * w n) atTop (nhds 0) := by
    simpa using (hd₀.mul (tc L)).mul hw₁
  have hs₀ : Tendsto s atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (tc 0) hr₀
      (fun n => (hs n).1.le) (fun n => (hs n).2.le)
  let k := fun z : ℝ => (z + 1) * (z ^ 2 + 1) / z ^ 3
  have ck : ContinuousAt k 1 := by
    dsimp [k]
    fun_prop (disch := norm_num)
  have hk : Tendsto (fun n => k (w n)) atTop (nhds 4) := by
    have ht : Tendsto (fun n => k (w n)) atTop (nhds (k 1)) := ck.tendsto.comp hw₁
    norm_num [k] at ht ⊢
    exact ht
  have ha (n : ℕ) : acc n / d n ^ 2 =
      -(L ^ 6) * w n ^ 3 * p₄ (s n) / 6 - c ^ 2 * k (w n) * b n := by
    have h := he n
    rw [hq n] at h
    dsimp [k, b]
    linear_combination (norm := (field_simp [(hd n).ne', (hw n).ne'] <;> ring))
      (1 / d n ^ 2) * h
  have hp : Tendsto (fun n => p₄ (s n)) atTop (nhds (p₄ 0)) := hc.tendsto.comp hs₀
  have hf : Tendsto (fun n => -(L ^ 6) * w n ^ 3 * p₄ (s n) / 6) atTop
      (nhds (-(L ^ 6) * p₄ 0 / 6)) := by
    simpa using ((((tc (-(L ^ 6))).mul (hw₁.pow 3)).mul hp).div (tc 6) (by norm_num))
  simp_rw [ha]
  simpa only [mul_comm (c ^ 2) (4 : ℝ)] using hf.sub (((tc (c ^ 2)).mul hk).mul hb')

theorem affine_launch {d l w u : ℝ} (hd : d ≠ 0)
    (hr : d * w = d) (hv : d * (l * w + u) = d * l) :
    w = 1 ∧ u = 0 := by
  have hw : w = 1 := mul_left_cancel₀ hd (hr.trans (mul_one d).symm)
  rw [hw, mul_one] at hv
  exact ⟨hw, by linarith only [mul_left_cancel₀ hd hv]⟩

end CircleDistortion
```
