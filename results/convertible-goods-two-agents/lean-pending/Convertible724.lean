/-
Pending (December 19, 2026): two agents, conversion rate α, model of Luan, Li and Bei, arXiv:2612.18418. Compiled on lean-sandbox.yml (ConvertibleInterval run 50530800746, Convertible724 run 50530800743, exit 0, standard axioms; planted defects 50530035992, 50530787700, 50530787752, 50529724943 exit 1). NOT YET a result: the independent statement review and novelty pass are under way. Instance and Lean by Claude Opus 5.5.
-/
import Mathlib

/-!
Fair division with convertible goods (Luan, Li, Bei, arXiv:2612.18418), two agents, goods.
Model (Section 2 of the paper): a set `D` of goods is converted; a converted good becomes divisible and is worth
`α * v_i(g)` to agent `i`; unconverted goods are allocated integrally; agent `i`'s value for a bundle is
`∑_g p_{j,g} u_i(g)`. Envy-free: every agent values her own bundle at least as much as the other agent's.
Proposition 5 of the paper: converting at most `⌈(1+α)/(2α)⌉` goods always suffices for two agents;
the paper proves tightness for `α ∈ [1/3, 1]` and leaves the exact two-agent bound open for `α < 1/3`.

Here, at `α = 7/24` (where `⌈(1+α)/(2α)⌉ = 3`), an instance with three goods valued `1, 21/25, 27/50` by both
agents in which every envy-free allocation converts all three goods.

Encoding: agents are `Bool`; `d g = true` iff good `g` is converted; an unconverted good `g` goes to agent `o g`;
a converted good `g` is split with share `p g` to agent `true` and `1 - p g` to agent `false`.
-/

namespace Convertible

def share (p : Fin 3 → ℝ) (j : Bool) (g : Fin 3) : ℝ := if j then p g else 1 - p g

/-- Value, to agent `i` with valuation `V i`, of agent `j`'s bundle. -/
def bundleVal (α : ℝ) (V : Bool → Fin 3 → ℝ) (d o : Fin 3 → Bool) (p : Fin 3 → ℝ) (i j : Bool) : ℝ :=
  ∑ g, if d g then α * V i g * share p j g else if o g = j then V i g else 0

/-- Envy-freeness of the mixed allocation. -/
def EF (α : ℝ) (V : Bool → Fin 3 → ℝ) (d o : Fin 3 → Bool) (p : Fin 3 → ℝ) : Prop :=
  ∀ i j : Bool, bundleVal α V d o p i j ≤ bundleVal α V d o p i i

/-- Both agents value the goods `1, 21/25, 27/50`. -/
noncomputable def V : Bool → Fin 3 → ℝ := fun _ g => ![1, 21/25, 27/50] g

/-- The paper's two-agent upper bound equals 3 at `α = 7/24`. -/
theorem bound_eq_three : ⌈(1 + (7/24 : ℝ)) / (2 * (7/24))⌉ = 3 := by
  rw [Int.ceil_eq_iff]; norm_num

/-- Every allocation converting at most two goods fails envy-freeness. -/
theorem needs_three (d o : Fin 3 → Bool) (p : Fin 3 → ℝ) (hp : ∀ g, 0 ≤ p g ∧ p g ≤ 1)
    (hD : (Finset.univ.filter (fun g => d g = true)).card ≤ 2) : ¬ EF (7/24) V d o p := by
  intro hEF
  have hall : ¬ (d 0 = true ∧ d 1 = true ∧ d 2 = true) := by
    rintro ⟨a, b, c⟩
    have : (Finset.univ.filter (fun g => d g = true)) = Finset.univ := by
      ext g; fin_cases g <;> simp [a, b, c]
    rw [this] at hD; simp at hD
  have h1 := hEF true false
  have h2 := hEF false true
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  simp only [bundleVal, share, V, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1 h2
  cases hd0 : d 0 <;> cases hd1 : d 1 <;> cases hd2 : d 2 <;>
  cases ho0 : o 0 <;> cases ho1 : o 1 <;> cases ho2 : o 2 <;>
  simp only [hd0, hd1, hd2, ho0, ho1, ho2, if_true, if_false, Bool.false_eq_true,
    reduceCtorEq] at h1 h2 hall <;>
  first
  | (simp at hall; done)
  | ((try norm_num at h1) <;> (try norm_num at h2) <;> linarith [hp0.1, hp0.2, hp1.1, hp1.2, hp2.1, hp2.2])

/-- Converting all three goods and splitting each equally is envy-free, so exactly three conversions are needed. -/
theorem three_suffice : EF (7/24) V (fun _ => true) (fun _ => true) (fun _ => 1/2) := by
  intro i j
  cases i <;> cases j <;> simp [bundleVal, share, V, Fin.sum_univ_three] <;> norm_num

/-- For comparison: the paper's own geometric lower bound (Theorem 10 at `n = 2`, `γ = (1+α)/2`) gives only
`m = 2` at `α = 7/24`, since `γ^3 < α`. -/
theorem geometric_gives_two : ((1 + (7/24 : ℝ)) / 2) ^ 3 < 7/24 ∧ 7/24 < ((1 + (7/24 : ℝ)) / 2) ^ 2 := by
  norm_num

end Convertible

#print axioms Convertible.bound_eq_three
#print axioms Convertible.needs_three
#print axioms Convertible.three_suffice
#print axioms Convertible.geometric_gives_two
