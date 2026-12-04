```lean
namespace BandTriangle

open MeasureTheory Real

noncomputable section

def kernel (q t : ℝ) : ℝ := (1 - Real.cos (q*t)) / t^2

theorem kernel_integrable (q : ℝ) : Integrable (kernel q) := by
  have hi : Integrable (fun t : ℝ => (1+t^2)⁻¹) := by
    first | exact integrable_inv_one_add_sq | exact?
  have hm : Measurable (kernel q) := by unfold kernel; fun_prop
  apply (hi.const_mul (q^2+2)).mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  change ‖(1 - Real.cos (q*t)) / t^2‖ ≤ (q^2+2) * (1+t^2)⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _))]
  by_cases ht : t = 0
  · subst t
    simp <;> positivity
  have hs : |Real.sin (q*t/2)| ≤ |q*t/2| := by
    first | exact Real.abs_sin_le_abs _ | exact?
  have hsq : Real.sin (q*t/2)^2 ≤ (q*t/2)^2 := by
    simpa only [← sq, sq_abs] using mul_self_le_mul_self (abs_nonneg _) hs
  have hc := Real.cos_two_mul (q*t/2)
  rw [show 2*(q*t/2) = q*t by ring] at hc
  have hsmall : 1 - Real.cos (q*t) ≤ q^2*t^2 := by
    nlinarith only [hsq, hc, Real.sin_sq_add_cos_sq (q*t/2), sq_nonneg (q*t)]
  have hlarge : 1 - Real.cos (q*t) ≤ 2 := by linarith [Real.neg_one_le_cos (q*t)]
  calc
    _ ≤ (q^2+2)/(1+t^2) := (div_le_div_iff₀ (sq_pos_of_ne_zero ht) (by positivity)).mpr
      (by nlinarith only [hsmall, mul_le_mul_of_nonneg_right hlarge (sq_nonneg t)])
    _ = _ := div_eq_mul_inv _ _

theorem kernel_mass (a : ℝ) :
    (∫ t : ℝ, kernel a t) = |a| * ∫ t : ℝ, kernel 1 t := by
  by_cases ha : a = 0
  · simp [ha, kernel]
  have hf : kernel a = fun t => a^2 * kernel 1 (a*t) := by
    funext t
    by_cases ht : t = 0
    · simp [ht, kernel]
    · simp only [kernel, one_mul, mul_pow]
      field_simp [ha, ht] <;> ring
  have hscale : (∫ t : ℝ, kernel 1 (a*t)) = |a⁻¹| • ∫ t : ℝ, kernel 1 t := by
    first
    | exact Measure.integral_comp_mul_left _ _
    | exact integral_comp_mul_left _ _
    | exact?
  rw [hf, integral_const_mul, hscale, smul_eq_mul, abs_inv, ← sq_abs a]
  field_simp [abs_ne_zero.mpr ha] <;> ring

theorem cos_transform (q d : ℝ) :
    (∫ t : ℝ, kernel q t * Real.cos (d*t)) =
      (|d+q| + |d-q| - 2*|d|)/2 * ∫ t : ℝ, kernel 1 t := by
  have hp : Integrable (fun t => kernel (d+q) t + kernel (d-q) t) :=
    (kernel_integrable _).add (kernel_integrable _)
  have hm : Integrable (fun t => 2 * kernel d t) := (kernel_integrable _).const_mul _
  calc
    _ = ∫ t : ℝ, (1/2 : ℝ) * ((kernel (d+q) t + kernel (d-q) t) - 2*kernel d t) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      simp only [kernel, add_mul, sub_mul, Real.cos_add, Real.cos_sub, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_sub hp hm,
        integral_add (kernel_integrable (d+q)) (kernel_integrable (d-q)), integral_const_mul,
        kernel_mass (d+q), kernel_mass (d-q), kernel_mass d]
      ring

theorem cos_transform_zero {q d : ℝ} (hq : 0 ≤ q) (hd : q ≤ |d|) :
    (∫ t : ℝ, kernel q t * Real.cos (d*t)) = 0 := by
  rw [cos_transform]
  rcases le_or_gt 0 d with hp | hn
  · rw [abs_of_nonneg hp] at hd
    rw [abs_of_nonneg (by linarith : 0 ≤ d+q), abs_of_nonneg (by linarith : 0 ≤ d-q),
      abs_of_nonneg hp]
    ring
  · rw [abs_of_neg hn] at hd
    rw [abs_of_nonpos (by linarith : d+q ≤ 0), abs_of_nonpos (by linarith : d-q ≤ 0),
      abs_of_neg hn]
    ring

theorem sin_transform (q d : ℝ) : (∫ t : ℝ, kernel q t * Real.sin (d*t)) = 0 := by
  have hodd (t : ℝ) : kernel q (-t) * Real.sin (d * -t) =
      -(kernel q t * Real.sin (d*t)) := by simp [kernel, mul_neg]
  have he := integral_neg_eq_self (fun t : ℝ => kernel q t * Real.sin (d*t)) volume
  change (∫ t : ℝ, kernel q (-t) * Real.sin (d * -t)) = _ at he
  simp_rw [hodd] at he
  rw [integral_neg] at he
  linarith only [he]

theorem integrable_kernel_cos (q : ℝ) (v : ℝ → ℝ) (hv : Continuous v) :
    Integrable (fun t => kernel q t * Real.cos (v t)) := by
  apply (kernel_integrable q).mul_bdd (c := 1) (Real.continuous_cos.comp hv).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t =>
    (show |Real.cos (v t)| ≤ 1 from abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

theorem phase_transform (q d b : ℝ) :
    (∫ t : ℝ, kernel q t * Real.cos (d*t+b)) =
      Real.cos b * ∫ t : ℝ, kernel q t * Real.cos (d*t) := by
  have hc := integrable_kernel_cos q (fun t => d*t) (by fun_prop)
  have hs : Integrable (fun t => kernel q t * Real.sin (d*t)) := by
    apply (kernel_integrable q).mul_bdd (c := 1) (by fun_prop)
    exact Filter.Eventually.of_forall fun t =>
      (show |Real.sin (d*t)| ≤ 1 from abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
  calc
    _ = ∫ t : ℝ, Real.cos b * (kernel q t * Real.cos (d*t)) -
          Real.sin b * (kernel q t * Real.sin (d*t)) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      rw [Real.cos_add]
      ring
    _ = _ := by
      rw [integral_sub (hc.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul,
        sin_transform]
      ring

theorem quadrature_expand {ι : Type*} (s : Finset ι) (a x : ι → ℝ) :
    (∑ i ∈ s, a i * Real.cos (x i))^2 + (∑ i ∈ s, a i * Real.sin (x i))^2 =
      ∑ i ∈ s, ∑ j ∈ s, (a i * a j) * Real.cos (x i - x j) := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum, Real.cos_sub]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem diagonal {ι : Type*} (s : Finset ι) (a v b : ι → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q ≤ |v i - v j|) :
    (∫ t : ℝ, kernel q t * ((∑ i ∈ s, a i * Real.cos (v i*t + b i))^2 +
      (∑ i ∈ s, a i * Real.sin (v i*t + b i))^2)) =
      (∫ t : ℝ, kernel q t) * ∑ i ∈ s, (a i)^2 := by
  classical
  let F (i j : ι) (t : ℝ) := (a i * a j) *
    (kernel q t * Real.cos ((v i-v j)*t + (b i-b j)))
  have hF (i j : ι) : Integrable (F i j) :=
    (integrable_kernel_cos q (fun t => (v i-v j)*t + (b i-b j)) (by fun_prop)).const_mul _
  calc
    _ = ∫ t : ℝ, ∑ i ∈ s, ∑ j ∈ s, F i j t := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      rw [quadrature_expand s a (fun i => v i*t + b i)]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change kernel q t * ((a i * a j) * Real.cos (v i*t+b i-(v j*t+b j))) = _
      rw [show v i*t+b i-(v j*t+b j) = (v i-v j)*t+(b i-b j) by ring]
      dsimp [F]
      ring
    _ = _ := by
      rw [integral_finsetSum s (fun i _ => integrable_finsetSum s (fun j _ => hF i j)),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum s (fun j _ => hF i j), Finset.sum_eq_single i]
      · simp only [F, sub_self, zero_mul, zero_add, Real.cos_zero, mul_one]
        rw [integral_const_mul]
        ring
      · intro j hj hji
        change (∫ t : ℝ, (a i*a j)*(kernel q t * Real.cos ((v i-v j)*t + (b i-b j)))) = 0
        rw [integral_const_mul, phase_transform, cos_transform_zero hq (hsep i hi j hj (Ne.symm hji))]
        ring
      · exact fun hn => (hn hi).elim

theorem translated_diagonal {ι : Type*} (s : Finset ι) (a v b : ι → ℝ) (u : ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q ≤ |v i - v j|) :
    (∫ t : ℝ, kernel q (t-u) * ((∑ i ∈ s, a i * Real.cos (v i*t + b i))^2 +
      (∑ i ∈ s, a i * Real.sin (v i*t + b i))^2)) =
      (∫ t : ℝ, kernel q t) * ∑ i ∈ s, (a i)^2 := by
  let G (t : ℝ) := kernel q (t-u) * ((∑ i ∈ s, a i * Real.cos (v i*t + b i))^2 +
    (∑ i ∈ s, a i * Real.sin (v i*t + b i))^2)
  change (∫ t : ℝ, G t) = _
  rw [← integral_add_right_eq_self G u]
  have h₁ (t : ℝ) : t+u-u=t := by ring
  have h₂ (i : ι) (t : ℝ) : v i*(t+u)+b i = v i*t+(v i*u+b i) := by ring
  simp only [G, h₁, h₂]
  exact diagonal s a v (fun i => v i*u+b i) hq hsep

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

end
end BandTriangle
```
