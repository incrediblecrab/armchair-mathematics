```lean
namespace ShellMellin

noncomputable def op (c : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * deriv f r + c * f r

def CollarRegular (f : ℝ → ℝ) : Prop :=
  (∀ r ∈ uIcc (1 : ℝ) 2, DifferentiableAt ℝ f r) ∧
  ContinuousOn (deriv f) (uIcc (1 : ℝ) 2) ∧ f 1 = 0 ∧ f 2 = 0

theorem moment_step {f : ℝ → ℝ} (hf : CollarRegular f) (c : ℝ) (n : ℕ) :
    (∫ r in (1 : ℝ)..2, op c f r / r ^ n) =
      (c + (n : ℝ) - 1) * (∫ r in (1 : ℝ)..2, f r / r ^ n) := by
  obtain ⟨hd, cd, h₁, h₂⟩ := hf
  have hn (r : ℝ) (hr : r ∈ uIcc (1 : ℝ) 2) : r ≠ 0 := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hr
    exact (lt_of_lt_of_le zero_lt_one hr.1).ne'
  have cf : ContinuousOn f (uIcc (1 : ℝ) 2) :=
    fun r hr => (hd r hr).continuousAt.continuousWithinAt
  have co : ContinuousOn (op c f) (uIcc (1 : ℝ) 2) :=
    (continuousOn_id.mul cd).add (continuousOn_const.mul cf)
  have cq : ContinuousOn (fun r => f r / r ^ n) (uIcc (1 : ℝ) 2) :=
    cf.div (continuousOn_id.pow n) (fun r hr => pow_ne_zero n (hn r hr))
  have ca : ContinuousOn (fun r => op c f r / r ^ n) (uIcc (1 : ℝ) 2) :=
    co.div (continuousOn_id.pow n) (fun r hr => pow_ne_zero n (hn r hr))
  have cb : ContinuousOn (fun r => (c + (n : ℝ) - 1) * (f r / r ^ n))
      (uIcc (1 : ℝ) 2) := continuousOn_const.mul cq
  have dF (r : ℝ) (hr : r ∈ uIcc (1 : ℝ) 2) :
      HasDerivAt (fun x => x * f x / x ^ n)
        (op c f r / r ^ n - (c + (n : ℝ) - 1) * (f r / r ^ n)) r := by
    have H := ((hasDerivAt_id r).mul (hd r hr).hasDerivAt).div
      ((hasDerivAt_id r).pow n) (show (id r) ^ n ≠ 0 from pow_ne_zero n (hn r hr))
    convert H using 1 <;> first | rfl |
      (dsimp [op]; cases n <;> simp [pow_succ] <;> field_simp [hn r hr] <;> ring)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt dF
    (ca.intervalIntegrable.sub cb.intervalIntegrable)
  rw [intervalIntegral.integral_sub ca.intervalIntegrable cb.intervalIntegrable,
    intervalIntegral.integral_const_mul] at he
  simpa [h₁, h₂, sub_eq_zero] using he

theorem remote_moments_zero {f : ℝ → ℝ}
    (h₀ : CollarRegular f) (h₁ : CollarRegular (op (-12) f))
    (h₂ : CollarRegular (op (-8) (op (-12) f))) :
    ∀ n ∈ ({0, 9, 13} : Finset ℕ),
      (∫ r in (1 : ℝ)..2, op 1 (op (-8) (op (-12) f)) r / r ^ n) = 0 := by
  intro n hn
  rw [moment_step h₂ 1 n, moment_step h₁ (-8) n, moment_step h₀ (-12) n]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with h | h | h <;> subst n <;> norm_num

end ShellMellin
```
