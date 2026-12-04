```lean
namespace DeletionStep
open Filter
open scoped Topology
noncomputable section

def line (a t : ℝ) := 1 - a*t
def qRatio (a b t : ℝ) := (line a t)^2 / line b t
def newScale (v a b t : ℝ) := v * (line b t / line a t)
def newDensity (r a b c t : ℝ) := r * (line a t * line c t / (line b t)^2)

private theorem line_zero (a : ℝ) : line a 0 = 1 := by simp [line]

private theorem line_deriv (a : ℝ) : HasDerivAt (line a) (-a) 0 := by
  have h := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id (0:ℝ)).const_mul a)
  convert h using 1 <;> first | rfl | ring

theorem ratio_deriv (a b : ℝ) : HasDerivAt (qRatio a b) (b-2*a) 0 := by
  have h := ((line_deriv a).pow 2).div (line_deriv b) (by simp [line_zero])
  convert h using 1 <;> first | rfl | (simp only [Pi.pow_apply, line_zero, one_pow, div_one]; ring)

theorem scale_deriv (v a b : ℝ) : HasDerivAt (newScale v a b) (v*(a-b)) 0 := by
  have h := ((line_deriv b).div (line_deriv a) (by simp [line_zero])).const_mul v
  convert h using 1 <;> first | rfl | (simp only [line_zero, one_pow, div_one]; ring)

theorem density_deriv (r a b c : ℝ) :
    HasDerivAt (newDensity r a b c) (r*(2*b-a-c)) 0 := by
  have h := (((line_deriv a).mul (line_deriv c)).div
    ((line_deriv b).pow 2) (by simp [Pi.pow_apply, line_zero])).const_mul r
  convert h using 1 <;> first | rfl |
    (simp only [Pi.pow_apply, Pi.mul_apply, line_zero, one_pow, div_one]; ring)

theorem linear_parts (L : (ℝ × ℝ) →L[ℝ] ℝ) (x y : ℝ) :
    L (x,y) = x * L (1,0) + y * L (0,1) := by
  have h : (x,y) = x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul]
  rfl

def stepValue (f : ℝ × ℝ → ℝ) (v r a b c t : ℝ) :=
  qRatio a b t * f (newScale v a b t, newDensity r a b c t)

theorem value_deriv {f : ℝ × ℝ → ℝ} {v r : ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt f L (v,r)) (a b c : ℝ) :
    HasDerivAt (stepValue f v r a b c)
      ((b-2*a)*f (v,r) + v*(a-b)*L (1,0) + r*(2*b-a-c)*L (0,1)) 0 := by
  have hp := (scale_deriv v a b).prodMk (density_deriv r a b c)
  have hf' : HasFDerivAt f L (newScale v a b 0, newDensity r a b c 0) := by
    simpa [newScale, newDensity, line_zero] using hf
  have h := (ratio_deriv a b).mul (hf'.comp_hasDerivAt 0 hp)
  convert h using 1 <;> first | rfl |
    (rw [linear_parts L (v*(a-b)) (r*(2*b-a-c))]
     simp only [Function.comp_apply, newScale, newDensity, qRatio, line_zero,
       one_pow, div_one, mul_one, one_mul]
     ring)

theorem mean_value_deriv {ι : Type*} (s : Finset ι) (w A B C : ι → ℝ)
    {f : ℝ × ℝ → ℝ} {v r : ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ}
    (hf : HasFDerivAt f L (v,r)) :
    HasDerivAt (fun t => ∑ i ∈ s, w i * stepValue f v r (A i) (B i) (C i) t)
      ((∑ i ∈ s, w i*(B i-2*A i)) * f (v,r) +
       v*(∑ i ∈ s, w i*(A i-B i))*L (1,0) +
       r*(∑ i ∈ s, w i*(2*B i-A i-C i))*L (0,1)) 0 := by
  have h := HasDerivAt.fun_sum (u := s) (fun i _ =>
    (value_deriv hf (A i) (B i) (C i)).const_mul (w i))
  convert h using 1 <;> first | rfl |
    (simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
     exact Finset.sum_congr rfl fun i _ => by ring)

theorem from_finite_steps {S : ℝ → ℝ} {D cost : ℝ} (h : HasDerivAt S D 0)
    (u : ℕ → ℝ) (hp : ∀ j, 0 < u j) (hu : Tendsto u atTop (𝓝 0))
    (hstep : ∀ j, S 0 - cost * u j ≤ S (u j)) : -cost ≤ D := by
  have hut : Tendsto u atTop (𝓝[Set.Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall hp⟩
  apply ge_of_tendsto (h.tendsto_slope_zero_right.comp hut)
  apply Eventually.of_forall
  intro j
  change -cost ≤ (u j)⁻¹ • (S (0 + u j) - S 0)
  rw [zero_add, smul_eq_mul, ← div_eq_inv_mul]
  apply (le_div_iff₀ (hp j)).mpr
  linarith [hstep j]

end
end DeletionStep
```
