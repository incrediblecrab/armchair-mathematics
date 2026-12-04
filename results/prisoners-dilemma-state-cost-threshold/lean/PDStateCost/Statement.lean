import Mathlib

open Finset

namespace PDStateCost

/-! # Statement (definitions follow arXiv:2611.36033v1, Section 3, pages 2–3) -/

/-- The two stage-game actions: cooperate `C` and defect `D`. -/
inductive Act | C | D
  deriving DecidableEq, Repr

instance : Fintype Act := ⟨{Act.C, Act.D}, by intro x; cases x <;> simp⟩

/-- The Prisoner's Dilemma stage payoffs `T, R, P, S` (page 2). -/
structure Game where
  T : ℝ
  R : ℝ
  P : ℝ
  S : ℝ

/-- `G.u a b` is the stage payoff of a player who plays `a` against an opponent who plays `b`
(the payoff table on page 2; the game is symmetric). -/
def Game.u (G : Game) : Act → Act → ℝ
  | .C, .C => G.R
  | .C, .D => G.S
  | .D, .C => G.T
  | .D, .D => G.P

/-- The paper's standing assumptions `T > R > P > S`, `2R > T + S` (page 2), together with the
regular regime `2P ≤ R + S` (Proposition 7, page 6). -/
def Game.Regular (G : Game) : Prop :=
  G.R < G.T ∧ G.P < G.R ∧ G.S < G.P ∧ G.T + G.S < 2 * G.R ∧ 2 * G.P ≤ G.R + G.S

/-- A Moore machine `⟨Q, q⁰, σ, μ⟩` (page 2): a finite state set `Q`, an initial state, an output
function `σ : Q → S_i` and a transition function `μ : Q × S_{3-i} → Q` on the opponent's action. -/
structure Machine where
  Q : Type
  [fintype : Fintype Q]
  init : Q
  out : Q → Act
  trans : Q → Act → Q

attribute [instance] Machine.fintype

/-- `|M| = |Q|`. -/
def Machine.size (M : Machine) : ℕ := Fintype.card M.Q

/-- The joint run `(q₁ᵗ, q₂ᵗ)` (page 2): in state `qᵢᵗ` player `i` plays `σᵢ(qᵢᵗ)` and moves to
`μᵢ(qᵢᵗ, s_{3-i}ᵗ)`. Index `t` here is the paper's period `t + 1`. -/
def run (M₁ M₂ : Machine) : ℕ → M₁.Q × M₂.Q
  | 0 => (M₁.init, M₂.init)
  | t + 1 => (M₁.trans (run M₁ M₂ t).1 (M₂.out (run M₁ M₂ t).2),
              M₂.trans (run M₁ M₂ t).2 (M₁.out (run M₁ M₂ t).1))

/-- Player 1's stage payoff at time `t`. -/
def stream₁ (G : Game) (M₁ M₂ : Machine) (t : ℕ) : ℝ :=
  G.u (M₁.out (run M₁ M₂ t).1) (M₂.out (run M₁ M₂ t).2)

/-- Player 2's stage payoff at time `t`. -/
def stream₂ (G : Game) (M₁ M₂ : Machine) (t : ℕ) : ℝ :=
  G.u (M₂.out (run M₁ M₂ t).2) (M₁.out (run M₁ M₂ t).1)

/-- After `|Q₁|·|Q₂|` steps the joint run is on its eventual cycle. -/
def cycleStart (M₁ M₂ : Machine) : ℕ := M₁.size * M₂.size

theorem run_add_eq (M₁ M₂ : Machine) {a b : ℕ} (h : run M₁ M₂ a = run M₁ M₂ b) (n : ℕ) :
    run M₁ M₂ (a + n) = run M₁ M₂ (b + n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    show run M₁ M₂ (a + n + 1) = run M₁ M₂ (b + n + 1)
    rw [run, run, ih]

/-- The joint run is ultimately periodic, and `run (cycleStart)` lies on the eventual cycle. -/
theorem exists_cycle (M₁ M₂ : Machine) :
    ∃ p, 0 < p ∧ run M₁ M₂ (cycleStart M₁ M₂ + p) = run M₁ M₂ (cycleStart M₁ M₂) := by
  classical
  set N := cycleStart M₁ M₂
  have hcard : Fintype.card (M₁.Q × M₂.Q) < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fin, Fintype.card_prod]
    simp [N, cycleStart, Machine.size]
  obtain ⟨i, j, hij, h⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (N + 1) => run M₁ M₂ k) hcard
  have hi := i.isLt
  have hj := j.isLt
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
  · refine ⟨j - i, by omega, ?_⟩
    have := run_add_eq M₁ M₂ h.symm (N - i)
    have e1 : (j : ℕ) + (N - i) = N + (j - i) := by omega
    have e2 : (i : ℕ) + (N - i) = N := by omega
    rw [e1, e2] at this; exact this
  · refine ⟨i - j, by omega, ?_⟩
    have := run_add_eq M₁ M₂ h (N - j)
    have e1 : (i : ℕ) + (N - j) = N + (i - j) := by omega
    have e2 : (j : ℕ) + (N - j) = N := by omega
    rw [e1, e2] at this; exact this

open Classical in
/-- The length of the eventual joint cycle: the least `p > 0` returning to `run (cycleStart)`. -/
noncomputable def cycleLen (M₁ M₂ : Machine) : ℕ := Nat.find (exists_cycle M₁ M₂)

/-- `πᵢ(M₁, M₂)`: player `i`'s average payoff over the eventual joint cycle (page 2). -/
noncomputable def payoff₁ (G : Game) (M₁ M₂ : Machine) : ℝ :=
  (∑ j ∈ range (cycleLen M₁ M₂), stream₁ G M₁ M₂ (cycleStart M₁ M₂ + j)) / cycleLen M₁ M₂

noncomputable def payoff₂ (G : Game) (M₁ M₂ : Machine) : ℝ :=
  (∑ j ∈ range (cycleLen M₁ M₂), stream₂ G M₁ M₂ (cycleStart M₁ M₂ + j)) / cycleLen M₁ M₂

/-- `Uᵢ(M₁, M₂) = πᵢ(M₁, M₂) − λ|Mᵢ|` (page 2), with `c` for the per-state cost `λ`. -/
noncomputable def utility₁ (G : Game) (c : ℝ) (M₁ M₂ : Machine) : ℝ :=
  payoff₁ G M₁ M₂ - c * M₁.size

noncomputable def utility₂ (G : Game) (c : ℝ) (M₁ M₂ : Machine) : ℝ :=
  payoff₂ G M₁ M₂ - c * M₂.size

/-- Definition 1 (page 2): neither player can increase utility by changing their machine at the
start, against every finite replacement machine. -/
def IsNE (G : Game) (c : ℝ) (M₁ M₂ : Machine) : Prop :=
  (∀ M₁' : Machine, utility₁ G c M₁' M₂ ≤ utility₁ G c M₁ M₂) ∧
  (∀ M₂' : Machine, utility₂ G c M₁ M₂' ≤ utility₂ G c M₁ M₂)

/-- The payoff profile `v = (π₁, π₂)` (page 2). -/
noncomputable def profile (G : Game) (M₁ M₂ : Machine) : ℝ × ℝ :=
  (payoff₁ G M₁ M₂, payoff₂ G M₁ M₂)

/-- `g(N) = (N(R − P) − (T − R)) / (N(N + 1))` (Proposition 4, page 4). -/
noncomputable def g (G : Game) (N : ℕ) : ℝ :=
  ((N : ℝ) * (G.R - G.P) - (G.T - G.R)) / ((N : ℝ) * ((N : ℝ) + 1))

/-- `λ₂ = max_{N ∈ ℤ>0} g(N)`, the value given by Proposition 4 (page 4). -/
noncomputable def lam2 (G : Game) : ℝ := ⨆ N : ℕ, g G (N + 1)

/-- `λ_alt = min{(T − R)/2, (T + S)/2 − P}` (Proposition 7, page 6). -/
noncomputable def lamAlt (G : Game) : ℝ := min ((G.T - G.R) / 2) ((G.T + G.S) / 2 - G.P)

/-- `λ₄ = sup{λ ≥ 0 : an NE yields v ≠ (P, P)}` (page 3). -/
noncomputable def lam4 (G : Game) : ℝ :=
  sSup {c : ℝ | 0 ≤ c ∧ ∃ M₁ M₂ : Machine, IsNE G c M₁ M₂ ∧ profile G M₁ M₂ ≠ (G.P, G.P)}

/-- `λ₂ = sup{λ ≥ 0 : an NE yields (R, R)}` (page 3), the paper's own definition. -/
noncomputable def lam2sup (G : Game) : ℝ :=
  sSup {c : ℝ | 0 ≤ c ∧ ∃ M₁ M₂ : Machine, IsNE G c M₁ M₂ ∧ profile G M₁ M₂ = (G.R, G.R)}

/-- The second conjecture of Section 5 (page 7), `λ₄ = max{λ₂, λ_alt}`, in the regular regime,
with `λ₂` and `λ₄` the suprema defined on page 3. -/
def Conjecture : Prop := ∀ G : Game, G.Regular → lam4 G = max (lam2sup G) (lamAlt G)

/-- The upper half of the second conjecture of Section 5 (page 7): in the regular regime, above
`max{λ₂, λ_alt}` every Nash equilibrium yields `(P, P)`. -/
def UpperBound : Prop :=
  ∀ G : Game, G.Regular → ∀ c : ℝ, max (lam2 G) (lamAlt G) < c →
    ∀ M₁ M₂ : Machine, IsNE G c M₁ M₂ → profile G M₁ M₂ = (G.P, G.P)

/-- The same, stated with the paper's supremum: `λ₄ ≤ max{λ₂, λ_alt}`. -/
def Lam4Bound : Prop := ∀ G : Game, G.Regular → lam4 G ≤ max (lam2 G) (lamAlt G)

end PDStateCost
