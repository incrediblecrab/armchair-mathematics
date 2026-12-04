# The defection threshold λ₄ of the repeated Prisoner's Dilemma with state costs (arXiv:2611.36033)

**A mathematical statement from a game theory paper.** Omar Muhammad and Amrit Mahendra Joseph, *Equilibrium Thresholds in the Repeated Prisoner's Dilemma with State Costs*, [arXiv:2611.36033v1](https://arxiv.org/abs/2611.36033v1) (cs.GT, November 26, 2026), Section 5.

**Result.** In the regular regime (T > R > P > S, 2R > T + S, 2P ≤ R + S), for every per-state cost λ > max{λ₂, λ_alt}, every Nash equilibrium of Moore machines yields the payoff profile (P, P). Equivalently λ₄ ≤ max{λ₂, λ_alt}. This is the half of the paper's second conjecture, λ₄ = max{λ₂, λ_alt}, that the paper leaves open; the other half, λ₄ ≥ max{λ₂, λ_alt}, is the paper's Proposition 8. Lean proves the upper bound from the paper's definitions (see [Lean](#lean)), with λ₂ taken as its closed form max_N g(N) from the paper's Proposition 4.

**In plain words.** Two players repeat the Prisoner's Dilemma forever, each using a finite automaton (a Moore machine) and paying λ per state per unit time on top of the long-run average payoff. The paper studies how expensive states must be before mutual defection is the only equilibrium outcome. It proves that above R − P only (M_D, M_D) survives, and that below max{λ₂, λ_alt} two explicit equilibria avoid mutual defection: a "password" machine that sustains mutual cooperation up to λ₂, and a two-state alternator that sustains alternating exploitation up to λ_alt. It conjectures, from exhaustive search over machines with at most two states and seeded searches up to three, that nothing else survives above max{λ₂, λ_alt}. Lean proves this for machines of every size.

## The statement

Read from the rendered pages of arXiv:2611.36033v1.

- Page 2, Section 3: a Moore machine is M_i = ⟨Q_i, q_i⁰, σ_i, μ_i⟩ with Q_i finite, σ_i : Q_i → S_i and μ_i : Q_i × S_{3−i} → Q_i. "At period t, player i in state q_i^t plays s_i^t = σ_i(q_i^t) and moves to q_i^{t+1} = μ_i(q_i^t, s_{3−i}^t). Write |M_i| = |Q_i|". "The joint run (q_1^t, q_2^t) is deterministic on the finite product Q_1 × Q_2, hence ultimately periodic. We define player i's supergame payoff π_i(M_1, M_2) as their average payoff over the eventual joint cycle". "U_i(M_1, M_2) = π_i(M_1, M_2) − λ|M_i|."
- Page 2, Definition 1: "A pair (M_1, M_2) is a Nash equilibrium if neither player can increase utility by changing their machine at the start, holding the opponent's machine fixed: U_1(M_1, M_2) ≥ U_1(M_1′, M_2) and U_2(M_1, M_2) ≥ U_2(M_1, M_2′) for all finite replacement machines M_1′, M_2′."
- Page 2: "We assume T > R > P > S and 2R > T + S". Page 2, Section 4: "A payoff profile is the pair v = (π_1(M_1, M_2), π_2(M_1, M_2)) of players' game payoffs, before subtracting state costs."
- Page 3: "λ₂ = sup{λ ≥ 0 : an NE yields (R, R)}", "λ₄ = sup{λ ≥ 0 : an NE yields v ≠ (P, P)}".
- Page 4, Proposition 4: "λ₂ = max_{N∈ℤ>0} g(N), g(N) = (N(R − P) − (T − R))/(N(N + 1))."
- Page 6, Proposition 7: λ_alt := min{(T − R)/2, (T + S)/2 − P}; "In the regular regime 2P ≤ R + S, this threshold is (T − R)/2." Proposition 8: "If T + S > 2P, then λ₃ ≥ λ_alt and λ₄ ≥ max{λ₂, λ_alt}." Then: "Thus the proven bounds in the regular regime are … max{λ₂, λ_alt} ≤ λ₄ ≤ R − P. The two constructions motivate the conjectures below; their optimality for λ₃ and λ₄ remains open."
- Page 7, Section 5: "Preliminary computational testing, exhaustive over machine pairs with at most two states and supplemented by seeded searches up to three states, corroborates the conjectures λ₃ = λ_alt and λ₄ = max{λ₂, λ_alt} across five tested payoff parametrizations satisfying 2P ≤ R + S." "Establishing these conjectures for machines of arbitrary size remains open."

The paper does not state the conjecture's parameter range. Our reading is the regular regime, where Proposition 8 gives the lower bound and every tested parametrization lies.

## The proof

Write v_i for the equilibrium payoffs and k for the machine size. The proof was found by GPT-6.2 Astra; the outline below is the one formalised.

1. **Arithmetic.** λ > g(1) = ((R − P) − (T − R))/2 and λ > (T − R)/2 give 4λ > R − P and 6λ > T − P.
2. **Lemma 1 and equal sizes.** Against an opponent with m states, some positional response (one that follows a simple entry path and then a simple cycle of the opponent's state graph, so a lasso with at most m states) does at least as well as any response: a closed walk splits at a repeated vertex into two shorter closed walks, one of which has at least the average. At positive cost both equilibrium machines therefore have the same size k, and each attains the maximum payoff against the other (the paper's Lemmas 1 and 2). The one-state all-D deviation gives v_i ≥ P + (k − 1)λ.
3. **k = 1.** Both machines are constant, and each must defect, so the profile is (P, P).
4. **Spanning lasso and merging.** For k ≥ 2, a positional response attaining v_1 must visit all k opponent states (else a smaller machine earns the same). Two of its states that prescribe the same action but see different opponent outputs can be merged into one state that branches on the input (a simulation of the same play with one state fewer). So the response is constant (excluded: one state suffices), or the opponent's output is constant (excluded: all-D is a one-state best response), or the response matches the opponent everywhere, or it complements the opponent everywhere.
5. **Matching is excluded.** A matching response earns at most R. Against all-D the opponent then shows C within every k consecutive rounds (else the matching lasso would end in a D-only cycle and earn P), so all-D earns at least ((k − 1)P + T)/k, and equilibrium forces λ ≤ g(k − 1) < λ. This step also excludes eventual mutual cooperation.
6. **Complementing recurrent play.** Splitting the equilibrium's recurrent closed walk again, every edge lies on a simple cycle of maximal mean, whose lasso is complementing, so in the recurrent play the two players always choose different actions. Each machine's recurrent state is then a function of its previous state, so the opponent's recurrent states repeat with some period d ≤ k.
7. **Payoff bounds.** v_1 + v_2 = T + S < T + P, and both floors give 2(k − 1)λ ≤ T + S − 2P, which with 6λ > T − P excludes k ≥ 4. Periods d = 1 and d = 3 leave one player below the floor. So k ∈ {2, 3}, d = 2: strict alternation with v_1 = v_2 = (T + S)/2.
8. **Endgame.** With recurrent opponent states y_C, y_D (μ(y_C, D) = y_D, μ(y_D, C) = y_C): for k = 2, all-C never meets two consecutive D's and earns at least (R + S)/2, so λ ≤ (T − R)/2. For k = 3: an opponent starting on its cycle admits a two-state alternator; one starting in an outside C state falls to all-C; one starting in an outside D state that leaves on D admits a two-state response that plays D first and enters the alternation in the right phase. What remains is an opponent whose initial state outputs D and loops on D. By symmetry both machines are of that kind, and then they play (D, D) forever, contradicting alternation.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). **It is full for the upper bound λ₄ ≤ max{λ₂, λ_alt}**, with λ₂ as the closed form of Proposition 4.

**The formal statement** (`PDStateCost/Statement.lean`). `Machine` is a structure with a state type `Q`, a `Fintype Q` instance, an initial state, an output `out : Q → Act` and a transition `trans : Q → Act → Q` on the opponent's action; `size` is `Fintype.card Q`. `run M₁ M₂ t` is the joint run, with both transitions reading the other machine's output from the same joint state. `payoff₁` is the average of player 1's stage payoffs over `cycleLen M₁ M₂` steps from `cycleStart M₁ M₂ = |Q₁|·|Q₂|`, where `cycleLen` is the least `p > 0` with `run (cycleStart + p) = run cycleStart`: by pigeonhole the joint run is on its eventual cycle by that time, so this is the average over the eventual joint cycle. `IsNE` is Definition 1, quantified over every machine `M' : Machine`. Then

```lean
noncomputable def g (G : Game) (N : ℕ) : ℝ :=
  ((N : ℝ) * (G.R - G.P) - (G.T - G.R)) / ((N : ℝ) * ((N : ℝ) + 1))
noncomputable def lam2 (G : Game) : ℝ := ⨆ N : ℕ, g G (N + 1)
noncomputable def lamAlt (G : Game) : ℝ := min ((G.T - G.R) / 2) ((G.T + G.S) / 2 - G.P)
noncomputable def lam4 (G : Game) : ℝ :=
  sSup {c : ℝ | 0 ≤ c ∧ ∃ M₁ M₂ : Machine, IsNE G c M₁ M₂ ∧ profile G M₁ M₂ ≠ (G.P, G.P)}

def UpperBound : Prop :=
  ∀ G : Game, G.Regular → ∀ c : ℝ, max (lam2 G) (lamAlt G) < c →
    ∀ M₁ M₂ : Machine, IsNE G c M₁ M₂ → profile G M₁ M₂ = (G.P, G.P)
def Lam4Bound : Prop := ∀ G : Game, G.Regular → lam4 G ≤ max (lam2 G) (lamAlt G)
```

`Game.Regular` is T > R > P > S, 2R > T + S and 2P ≤ R + S. The theorems are `upper_bound : UpperBound` and `lam4_bound : Lam4Bound`. A Lean `Machine` has its states in a type in `Type`, and every finite machine can be relabelled onto such a type (for instance `Fin n`) without changing its run, size or payoffs, so quantifying over `Machine` is quantifying over all finite replacement machines. GPT-6.2 Astra reviewed the faithfulness of the formal statement against the paper's quoted definitions and found no gap.

**The proof.**

- `Basic`: `payoff₁_eq`, the cycle average equals the average over any period of the payoff stream; the player swap `payoff₁_swap`; one-state machines.
- `Positional`: `posM B pol`, the response that tracks the opponent's state and plays `pol`, restricted to the states it visits (a lasso); `simple_realize` turns a reachable simple cycle into such a response with the cycle's mean.
- `Walks`: `cw_bound`, the closed-walk decomposition (every closed walk's mean is at most v if every simple cycle's is, and when equal every edge lies on a simple cycle of mean v); `lemma1`, the paper's Lemma 1.
- `Equilibrium`: `BR.size_le`, `BR.floor`; `no_merge`, with the merged machine on `{q // q ≠ y'}` and its simulation of the original play; `matching_bound` (λ ≤ g(k − 1) for a matching lasso); `recurrent_comp` (the equilibrium's recurrent play is complementing).
- `Endgame`: `alternation` (steps 6 and 7) and `endgame` (step 8, with the all-C deviation `allC_bound`, the two-state alternator and the entry machine `entryM`).
- `Main`: `upper_bound_aux`, `upper_bound`, `lam4_bound`.

`PDStateCost/Audit.lean` fails the build on `sorryAx` or on any axiom other than the standard three. No proof uses `native_decide`. Its output on GitHub Actions (December 4, 2026), compiling the eight modules concatenated as one file in the repository's Lean sandbox (Lean and Mathlib v4.36.0):

```
PDStateCost.exists_cycle depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.payoff₁_eq depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.payoff₁_swap depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.simple_realize depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.cw_bound depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.lemma1 depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.BR.size_le depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.no_merge depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.matching_bound depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.recurrent_comp depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.alternation depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.endgame depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.upper_bound_aux depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.upper_bound depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.lam4_bound depends on: [propext, Classical.choice, Quot.sound]
[exit 0]
```

**Planted defects.** Two altered copies of the same file were compiled in the same sandbox, and both failed, as they should.

- **A smaller λ_alt.** With (T − R)/2 replaced by (T − R)/4 in `lamAlt`, `lamAlt_eq` fails (`linarith failed to find a contradiction`) and the audit reports `sorryAx` for `upper_bound` and `lam4_bound` (exit 1). The altered statement is false whenever λ₂ < (T − R)/2: by Proposition 7 the alternator pair is an equilibrium yielding ((T + S)/2, (T + S)/2) for λ up to (T − R)/2.
- **A planted gap.** A theorem proved by `sorry` and added to the audit list makes the audit fail on it (exit 1).

The package is not yet wired into the repository's `lean/` entry point or `lean.yml`.

## What is not claimed

- **λ₂ enters through Proposition 4.** The statements use λ₂ = max_N g(N), the value the paper proves in Proposition 4 for its definition λ₂ = sup{λ ≥ 0 : an NE yields (R, R)}. That identification, and the lower bound λ₄ ≥ max{λ₂, λ_alt} (Proposition 8), are the paper's and are not yet formalised here, so the equality λ₄ = max{λ₂, λ_alt} is not yet proved in Lean.
- **Not the first conjecture.** λ₃ = λ_alt, for semi-perfect equilibrium, is not addressed.
- **Only the regular regime.** Outside 2P ≤ R + S nothing is claimed.
- **Not refereed.** The proof was checked by one independent referee and by Lean, not by peer review.

## Prior work checked (December 4, 2026)

None found that proves or refutes the conjecture.

- arXiv:2611.36033 has one version (v1, November 26, 2026), with no journal reference.
- Semantic Scholar lists no citing papers, and OpenAlex resolves the paper (W7241650363).
- A web search for the thresholds and the alternator conjecture found only the classical literature the paper builds on (Rubinstein 1986; Abreu and Rubinstein 1988), which uses lexicographic complexity costs rather than a linear state cost.

## Credit

The statement, its setting and the lower bound are due to Omar Muhammad and Amrit Mahendra Joseph. GPT-6.2 Astra (OpenAI) found the proof in run x007-r1 of the cross-field conjectures experiment ([run record](https://github.com/incrediblecrab/armchair-mathematics/blob/cross-field-conjectures/results/cross-field-conjectures/targets/x007-r1/e01/orchestrator.md)), on a statement that was the pipeline's extraction from the paper plus a paragraph added by a person after reading the rendered pages. An independent referee checked it by hand and reconstructed the structure formalised above. The Lean proof was written with Claude Opus 5.5 (Anthropic), and GPT-6.2 Astra (OpenAI) reviewed the faithfulness of its formal statement. Not refereed.
