import Mathlib

/-!
# The first explicit instance (superseded by `ConvertibleGoods.Vt`)

The earliest Lean result of this folder, kept as it was compiled (run 50530800746) apart from this comment and the `#print axioms` lines, which `ConvertibleGoods/Audit.lean` replaces. Same model and encoding as `ConvertibleGoods/Model.lean`, written for three goods (`Fin 3`) in its own namespace. One instance, three goods valued `1, 83/100, 107/200` by both agents, in which every envy-free allocation converts all three goods, for every conversion rate `0 < α < 107/366 (≈ 0.2923)`; 107/366 is this instance's breakpoint, not a limit of the method. The instance `ConvertibleGoods.Vt t` (`ConvertibleGoods/Threshold.lean`) needs three conversions on the larger range `0 < α < t`, `t ≈ 0.2956`, which is the exact threshold.
-/

namespace ConvertibleInterval

def share (p : Fin 3 → ℝ) (j : Bool) (g : Fin 3) : ℝ := if j then p g else 1 - p g

def bundleVal (α : ℝ) (V : Bool → Fin 3 → ℝ) (d o : Fin 3 → Bool) (p : Fin 3 → ℝ) (i j : Bool) : ℝ :=
  ∑ g, if d g then α * V i g * share p j g else if o g = j then V i g else 0

def EF (α : ℝ) (V : Bool → Fin 3 → ℝ) (d o : Fin 3 → Bool) (p : Fin 3 → ℝ) : Prop :=
  ∀ i j : Bool, bundleVal α V d o p i j ≤ bundleVal α V d o p i i

noncomputable def V : Bool → Fin 3 → ℝ := fun _ g => ![1, 83/100, 107/200] g

/-- The paper's two-agent upper bound `⌈(1+α)/(2α)⌉` equals 3 for `1/5 ≤ α < 1/3`. -/
theorem bound_eq_three (α : ℝ) (h1 : 1/5 ≤ α) (h2 : α < 1/3) : ⌈(1 + α) / (2 * α)⌉ = 3 := by
  have hα : 0 < 2 * α := by linarith
  rw [Int.ceil_eq_iff]
  constructor
  · rw [show ((3 : ℤ) : ℝ) - 1 = 2 by norm_num, lt_div_iff₀ hα]; linarith
  · rw [show ((3 : ℤ) : ℝ) = 3 by norm_num, div_le_iff₀ hα]; linarith

/-- For every `0 < α < 107/366`, every allocation converting at most two goods fails envy-freeness. -/
theorem needs_three (α : ℝ) (hα : 0 < α) (hα' : α < 107/366)
    (d o : Fin 3 → Bool) (p : Fin 3 → ℝ) (hp : ∀ g, 0 ≤ p g ∧ p g ≤ 1)
    (hD : (Finset.univ.filter (fun g => d g = true)).card ≤ 2) : ¬ EF α V d o p := by
  intro hEF
  have hall : ¬ (d 0 = true ∧ d 1 = true ∧ d 2 = true) := by
    rintro ⟨a, b, c⟩
    have : (Finset.univ.filter (fun g => d g = true)) = Finset.univ := by
      ext g; fin_cases g <;> simp [a, b, c]
    rw [this] at hD; simp at hD
  have h1 := hEF true false
  have h2 := hEF false true
  have q0 := mul_nonneg hα.le (hp 0).1
  have q1 := mul_nonneg hα.le (hp 1).1
  have q2 := mul_nonneg hα.le (hp 2).1
  have r0 := mul_le_of_le_one_right hα.le (hp 0).2
  have r1 := mul_le_of_le_one_right hα.le (hp 1).2
  have r2 := mul_le_of_le_one_right hα.le (hp 2).2
  simp only [bundleVal, share, V, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1 h2
  cases hd0 : d 0 <;> cases hd1 : d 1 <;> cases hd2 : d 2 <;>
  cases ho0 : o 0 <;> cases ho1 : o 1 <;> cases ho2 : o 2 <;>
  simp only [hd0, hd1, hd2, ho0, ho1, ho2, if_true, if_false, Bool.false_eq_true,
    reduceCtorEq] at h1 h2 hall <;>
  first
  | (simp at hall; done)
  | linarith
  | nlinarith

/-- Converting all three goods and splitting each equally is envy-free. -/
theorem three_suffice (α : ℝ) : EF α V (fun _ => true) (fun _ => true) (fun _ => 1/2) := by
  intro i j
  cases i <;> cases j <;> simp [bundleVal, share, V, Fin.sum_univ_three] <;> nlinarith

end ConvertibleInterval
