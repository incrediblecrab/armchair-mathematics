/-
Pending (December 19, 2026): two agents, conversion rate α, model of Luan, Li and Bei, arXiv:2612.18418. Compiled on lean-sandbox.yml (ConvertibleInterval run 50530800746, Convertible724 run 50530800743, exit 0, standard axioms; planted defects 50530035992, 50530787700, 50530787752, 50529724943 exit 1). NOT YET a result: the independent statement review and novelty pass are under way. Instance and Lean by Claude Opus 5.5.
-/
import Mathlib

/-!
Fair division with convertible goods (Luan, Li, Bei, arXiv:2612.18418), two agents, goods; same model and encoding
as `Convertible724.lean`. One instance, three goods valued `1, 83/100, 107/200` by both agents, in which every
envy-free allocation converts all three goods, for every conversion rate `0 < α < 107/366 (≈ 0.2923)`.
Since the paper's upper bound (Proposition 5) `⌈(1+α)/(2α)⌉` equals 3 for `1/5 ≤ α < 1/3`, the worst-case two-agent number of
conversions is exactly 3 for every `α ∈ [1/5, 107/366)`.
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

#print axioms ConvertibleInterval.bound_eq_three
#print axioms ConvertibleInterval.needs_three
#print axioms ConvertibleInterval.three_suffice
