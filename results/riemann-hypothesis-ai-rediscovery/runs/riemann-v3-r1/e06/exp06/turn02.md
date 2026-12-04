```lean
open scoped ComplexConjugate

theorem hardy_pair_kernel_energy {a : ℂ} (ha : ‖a‖ < 1) (hne : a ≠ conj a) :
    ∃ x y : ℂ, HasSum (fun n : ℕ =>
      ‖(if n = 0 then (1 : ℂ) else 0) - x * a^n - y * (conj a)^n‖^2) (‖a‖^4) := by
  let b := conj a
  have hb : ‖b‖ = ‖a‖ := Complex.norm_conj _
  have small (z w : ℂ) (hz : ‖z‖ = ‖a‖) (hw : ‖w‖ = ‖a‖) : ‖z*w‖ < 1 := by
    rw [norm_mul, hz, hw]
    nlinarith only [mul_pos (sub_pos.mpr ha) (show 0 < 1 + ‖a‖ by positivity)]
  have den (z : ℂ) (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hz
    exact lt_irrefl _ hz
  have ht := den _ (small a b rfl hb)
  have haa : 1 - a^2 ≠ 0 := by simpa only [pow_two] using den _ (small a a rfl rfl)
  have hbb : 1 - b^2 ≠ 0 := by simpa only [pow_two] using den _ (small b b hb hb)
  have hab : a ≠ b := hne
  have schur : ∃ x y : ℂ,
      x / (1-a*b) + y / (1-b^2) = 1 ∧
      x / (1-a^2) + y / (1-a*b) = 1 ∧ 1 - (x+y) = (a*b)^2 := by
    first
    | exact hardy_pair_schur hab ht haa hbb
    | refine ⟨(1-a*b)*b*(a^2-1)/(a-b), (1-a*b)*a*(1-b^2)/(a-b), ?_, ?_, ?_⟩ <;>
        field_simp [sub_ne_zero.mpr hab, ht, haa, hbb] <;> ring
  obtain ⟨x, y, hxb, hxa, hxy⟩ := schur
  let δ : ℕ → ℂ := fun n => if n = 0 then 1 else 0
  let v : ℕ → ℂ := fun n => δ n - x*a^n - y*b^n
  have spike (f : ℕ → ℂ) : HasSum (fun n => δ n * f n) (f 0) := by
    have H : HasSum (fun n => δ n * f n) (δ 0 * f 0) :=
      hasSum_single 0 (fun n hn => by simp [δ, hn])
    simpa [δ] using H
  have kernel (z w t : ℂ) (hz : ‖z‖ = ‖a‖) (hw : ‖w‖ = ‖a‖) :
      HasSum (fun n : ℕ => t*z^n*w^n) (t/(1-z*w)) := by
    simpa only [mul_pow, mul_assoc, div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one (small z w hz hw)).mul_left t
  have vanish (w : ℂ) (hw : ‖w‖ = ‖a‖)
      (he : x/(1-a*w) + y/(1-b*w) = 1) :
      HasSum (fun n => v n * w^n) 0 := by
    have H : HasSum (fun n => v n * w^n) (1-x/(1-a*w)-y/(1-b*w)) := by
      simpa only [v, sub_mul, pow_zero] using
        (((spike (fun n => w^n)).sub (kernel a w x rfl hw)).sub (kernel b w y hb hw))
    rwa [show 1-x/(1-a*w)-y/(1-b*w) = 0 by linear_combination -he] at H
  have va := vanish a rfl (by rw [← pow_two, mul_comm b a]; exact hxa)
  have vb := vanish b hb (by simpa only [pow_two] using hxb)
  have conjv (n : ℕ) : conj (v n) = δ n - conj x*b^n - conj y*a^n := by
    have hδ : conj (δ n) = δ n := by by_cases h : n = 0 <;> simp [δ, h]
    simp only [v, b, map_sub, map_mul, map_pow, hδ, Complex.conj_conj]
  have prodv (n : ℕ) : v n * conj (v n) =
      δ n * v n - conj x * (v n * b^n) - conj y * (v n * a^n) := by
    rw [conjv]; ring
  have H : HasSum (fun n => v n * conj (v n)) (v 0) := by
    simp_rw [prodv]
    simpa only [mul_zero, sub_zero] using
      (((spike v).sub (vb.mul_left (conj x))).sub (va.mul_left (conj y)))
  have v0 : v 0 = ((‖a‖^4 : ℝ) : ℂ) := calc
    v 0 = 1-(x+y) := by simp [v, δ] <;> ring
    _ = (a*b)^2 := hxy
    _ = _ := by dsimp only [b]; rw [Complex.mul_conj, ← Complex.sq_norm]; push_cast; ring
  have HR : HasSum (fun n => (v n * conj (v n)).re) (v 0).re := Complex.reCLM.hasSum H
  refine ⟨x, y, ?_⟩
  change HasSum (fun n => ‖v n‖^2) (‖a‖^4)
  simpa only [Complex.mul_conj, v0, Complex.ofReal_re, ← Complex.sq_norm] using HR
```
