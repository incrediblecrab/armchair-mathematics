```lean
open scoped BigOperators

private theorem gauss_log_ratio (t : ℝ) (ht : 1 ≤ t) :
    2 * (t - 1) ≤ (t + 1) * Real.log t := by
  let f : ℝ → ℝ := fun x => Real.log x - 2 * ((x - 1) / (x + 1))
  have hd (x : ℝ) (hx : 1 ≤ x) :
      HasDerivAt f
        (x⁻¹ - 2 * ((1 * (x + 1) - (x - 1) * 1) / (x + 1)^2)) x := by
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x + 1 ≠ 0 := by linarith
    exact (Real.hasDerivAt_log hx0).sub
      ((((hasDerivAt_id x).sub_const 1).div ((hasDerivAt_id x).add_const 1) hx1).const_mul 2)
  have mono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 1 ≤ x := interior_subset hx
      rw [(hd x hx').deriv]
      have hx0 : 0 < x := by linarith
      have hx1 : 0 < x + 1 := by linarith
      have eq : x⁻¹ - 2 * ((1 * (x + 1) - (x - 1) * 1) / (x + 1)^2)
          = (x - 1)^2 / (x * (x + 1)^2) := by
        field_simp [hx0.ne', hx1.ne'] <;> ring
      rw [eq]
      positivity
  have h := mono (show (1:ℝ) ∈ Set.Ici 1 from le_rfl) ht ht
  change f 1 ≤ f t at h
  simp [f] at h
  have ht1 : 0 < t + 1 := by linarith
  have h' : (2 * (t - 1)) / (t + 1) ≤ Real.log t := by
    rw [mul_div_assoc]
    linarith
  simpa [mul_comm] using (div_le_iff₀ ht1).mp h'

private theorem gauss_atom_sorted (a b : ℝ) (hb : 0 < b) (hab : b ≤ a) :
    4 * (a-b)^2 ≤ (a^2-b^2) * (Real.log (a^2) - Real.log (b^2)) := by
  have ha := lt_of_lt_of_le hb hab
  have h := gauss_log_ratio (a/b) ((one_le_div hb).2 hab)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have q : 2*(a-b) ≤ (a+b)*(Real.log a - Real.log b) := by
    calc
      2*(a-b) = (2*(a/b-1))*b := by field_simp <;> ring
      _ ≤ ((a/b+1)*(Real.log a - Real.log b))*b :=
        mul_le_mul_of_nonneg_right h hb.le
      _ = _ := by field_simp <;> ring
  rw [Real.log_pow, Real.log_pow]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right q (sub_nonneg.mpr hab)]

theorem gauss_entropy_atom {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    4*(Real.sqrt u - Real.sqrt v)^2 ≤ (u-v)*(Real.log u - Real.log v) := by
  rcases le_total (Real.sqrt u) (Real.sqrt v) with h | h
  · have H := gauss_atom_sorted _ _ (Real.sqrt_pos.2 hu) h
    rw [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le] at H
    nlinarith only [H]
  · have H := gauss_atom_sorted _ _ (Real.sqrt_pos.2 hv) h
    simpa only [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le] using H

section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

noncomputable def gaussZ (p : ι → E) (x : E) : ℝ :=
  ∑ i, Real.exp (-‖x - p i‖^2 / 2)

noncomputable def gaussWeight (p : ι → E) (x : E) (i : ι) : ℝ :=
  Real.exp (-‖x - p i‖^2 / 2) / gaussZ p x

noncomputable def gaussB (p : ι → E) (x : E) : E :=
  ∑ i, gaussWeight p x i • p i

variable [Nonempty ι]

theorem gaussZ_pos (p : ι → E) (x : E) : 0 < gaussZ p x :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem gaussWeight_pos (p : ι → E) (x : E) (i : ι) : 0 < gaussWeight p x i :=
  div_pos (Real.exp_pos _) (gaussZ_pos p x)

theorem gaussWeight_sum (p : ι → E) (x : E) : ∑ i, gaussWeight p x i = 1 := by
  simp only [gaussWeight, ← Finset.sum_div]
  exact div_self (gaussZ_pos p x).ne'

theorem gauss_energy (p : ι → E) (x y : E) :
    4 * ∑ i, (Real.sqrt (gaussWeight p x i) - Real.sqrt (gaussWeight p y i))^2
      ≤ inner ℝ (x-y) (gaussB p x - gaussB p y) := by
  have L (z : E) (i : ι) : Real.log (gaussWeight p z i) =
      inner ℝ z (p i) - ‖p i‖^2/2 - ‖z‖^2/2 - Real.log (gaussZ p z) := by
    rw [gaussWeight, Real.log_div (Real.exp_pos _).ne' (gaussZ_pos p z).ne',
      Real.log_exp, norm_sub_sq_real]
    ring
  let k := ‖y‖^2/2 - ‖x‖^2/2 + Real.log (gaussZ p y) - Real.log (gaussZ p x)
  have dlog (i : ι) : Real.log (gaussWeight p x i) - Real.log (gaussWeight p y i) =
      inner ℝ (x-y) (p i) + k := by
    rw [L x i, L y i, inner_sub_left]
    dsimp [k]
    ring
  have zero : ∑ i, (gaussWeight p x i - gaussWeight p y i) = 0 := by
    rw [Finset.sum_sub_distrib, gaussWeight_sum, gaussWeight_sum, sub_self]
  calc
    _ ≤ ∑ i, (gaussWeight p x i - gaussWeight p y i) *
        (Real.log (gaussWeight p x i) - Real.log (gaussWeight p y i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        gauss_entropy_atom (gaussWeight_pos p x i) (gaussWeight_pos p y i)
    _ = ∑ i, ((gaussWeight p x i - gaussWeight p y i) * inner ℝ (x-y) (p i) +
        (gaussWeight p x i - gaussWeight p y i) * k) :=
      Finset.sum_congr rfl fun i _ => by rw [dlog i, mul_add]
    _ = ∑ i, (gaussWeight p x i - gaussWeight p y i) * inner ℝ (x-y) (p i) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, zero, zero_mul, add_zero]
    _ = _ := by
      simp only [gaussB, inner_sub_right, inner_sum, real_inner_smul_right, sub_mul,
        Finset.sum_sub_distrib]

end

theorem gauss_merge {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    (Real.sqrt (∑ i ∈ s, (u i)^2) - Real.sqrt (∑ i ∈ s, (v i)^2))^2 ≤
      ∑ i ∈ s, (u i-v i)^2 := by
  have hu : 0 ≤ ∑ i ∈ s, (u i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ i ∈ s, (v i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s u v
  have prod : (Real.sqrt (∑ i ∈ s, (u i)^2) * Real.sqrt (∑ i ∈ s, (v i)^2))^2 =
      (∑ i ∈ s, (u i)^2) * ∑ i ∈ s, (v i)^2 := by
    rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
  have dot : ∑ i ∈ s, u i*v i ≤
      Real.sqrt (∑ i ∈ s, (u i)^2) * Real.sqrt (∑ i ∈ s, (v i)^2) := by
    by_contra! hh
    have hh' := mul_self_lt_mul_self (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hh
    nlinarith only [hh', prod, cs]
  have ss : ∑ i ∈ s, (u i-v i)^2 =
      (∑ i ∈ s, (u i)^2) + (∑ i ∈ s, (v i)^2) - 2 * ∑ i ∈ s, u i*v i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  nlinarith only [ss, dot, Real.sq_sqrt hu, Real.sq_sqrt hv]
```
