# A proof that λ₄ = max{λ₂, λ_alt} in the repeated Prisoner's Dilemma with state costs, in the regular regime 2P ≤ R + S (arXiv:2611.36033)

**A mathematical statement from a game theory paper.** Omar Muhammad and Amrit Mahendra Joseph, *Equilibrium Thresholds in the Repeated Prisoner's Dilemma with State Costs*, [arXiv:2611.36033v1](https://arxiv.org/abs/2611.36033v1) (cs.GT, November 26, 2026), Section 5.

**Result.** In the regular regime (T > R > P > S, 2R > T + S, 2P ≤ R + S), the paper's second conjecture holds: λ₄ = max{λ₂, λ_alt}. The open half is the upper bound: for every per-state cost λ > max{λ₂, λ_alt}, every Nash equilibrium of Moore machines yields the payoff profile (P, P), for machines of every size. The lower half is the paper's Proposition 8. Lean proves both halves from the paper's definitions, with λ₂ and λ₄ the suprema defined on page 3 (see [Lean](#lean)). Along the way it also proves the paper's Proposition 4, λ₂ = sup_N g(N) (= max_N g(N)), in the regular regime; its necessity half the paper derives from Theorem 1* of Abreu and Rubinstein (1988). Here that theorem is not invoked: the necessity half follows from the same argument as the upper bound, which re-proves two of Abreu and Rubinstein's arguments along the way (see [Credit](#credit)).

**In plain words.** Two players repeat the Prisoner's Dilemma forever, each using a finite automaton (a Moore machine), and each pays λ per state on top of the long-run average payoff. The paper studies how expensive states must be before mutual defection is the only equilibrium outcome. It shows that below max{λ₂, λ_alt} two explicit equilibria avoid mutual defection: a "password" machine that sustains mutual cooperation up to λ₂, and a two-state alternator that sustains alternating exploitation up to λ_alt. It conjectures, from exhaustive search over machines with at most two states and seeded searches up to three, that nothing else survives above max{λ₂, λ_alt}. That is proved here for machines of every size in the regular regime.

## The statement

Read from the rendered pages of arXiv:2611.36033v1.

- Page 2, Section 3: a Moore machine is M_i = ⟨Q_i, q_i⁰, σ_i, μ_i⟩ with Q_i finite, σ_i : Q_i → S_i and μ_i : Q_i × S_{3−i} → Q_i. "At period t, player i in state q_i^t plays s_i^t = σ_i(q_i^t) and moves to q_i^{t+1} = μ_i(q_i^t, s_{3−i}^t). Write |M_i| = |Q_i|". "The joint run (q_1^t, q_2^t) is deterministic on the finite product Q_1 × Q_2, hence ultimately periodic. We define player i's supergame payoff π_i(M_1, M_2) as their average payoff over the eventual joint cycle". "U_i(M_1, M_2) = π_i(M_1, M_2) − λ|M_i|."
- Page 2, Definition 1: "A pair (M_1, M_2) is a Nash equilibrium if neither player can increase utility by changing their machine at the start, holding the opponent's machine fixed: U_1(M_1, M_2) ≥ U_1(M_1′, M_2) and U_2(M_1, M_2) ≥ U_2(M_1, M_2′) for all finite replacement machines M_1′, M_2′."
- Page 2: "We assume T > R > P > S and 2R > T + S". Page 2, Section 4: "A payoff profile is the pair v = (π_1(M_1, M_2), π_2(M_1, M_2)) of players' game payoffs, before subtracting state costs."
- Page 3: "λ₂ = sup{λ ≥ 0 : an NE yields (R, R)}", "λ₄ = sup{λ ≥ 0 : an NE yields v ≠ (P, P)}". "Here (R, R) means eventual mutual cooperation".
- Page 4, Proposition 4: "λ₂ = max_{N∈ℤ>0} g(N), g(N) = (N(R − P) − (T − R))/(N(N + 1))."
- Page 6, Proposition 7: λ_alt := min{(T − R)/2, (T + S)/2 − P}; "In the regular regime 2P ≤ R + S, this threshold is (T − R)/2." Proposition 8: "If T + S > 2P, then λ₃ ≥ λ_alt and λ₄ ≥ max{λ₂, λ_alt}." Then: "Thus the proven bounds in the regular regime are … max{λ₂, λ_alt} ≤ λ₄ ≤ R − P. The two constructions motivate the conjectures below; their optimality for λ₃ and λ₄ remains open."
- Page 7, Section 5: "Preliminary computational testing, exhaustive over machine pairs with at most two states and supplemented by seeded searches up to three states, corroborates the conjectures λ₃ = λ_alt and λ₄ = max{λ₂, λ_alt} across five tested payoff parametrizations satisfying 2P ≤ R + S." "Establishing these conjectures for machines of arbitrary size remains open."

The paper does not state the conjecture's parameter range, and this is how we read it.

- The paper's standing assumptions are T > R > P > S and 2R > T + S (p. 2).
- It states its bounds "in the regular regime" (p. 6) and tests on payoffs with 2P ≤ R + S (p. 7), but never states the conjecture's range.
- Proposition 8's lower bound holds whenever T + S > 2P (p. 6).
- For T + S < 2P the conjecture cannot hold as written: Proposition 6 gives λ₃ = 0 while λ_alt < 0.
- So the conjecture may also be read to cover R + S < 2P < T + S, a nonempty strip (for example (T, R, P, S) = (5, 3, 2, 0)), and nothing is claimed there. We prove the regular regime 2P ≤ R + S.

## The proof

Write v_i for the equilibrium payoffs and k for the machine size. The upper bound was found by GPT-6.2 Astra; the outline below is the one formalised.

1. **Arithmetic.** λ > g(1) = ((R − P) − (T − R))/2 and λ > (T − R)/2 give 4λ > R − P and 6λ > T − P.
2. **Lemma 1 and equal sizes.** Against an opponent with m states, some positional response (one that follows a simple entry path and then a simple cycle of the opponent's state graph, so a lasso with at most m states) does at least as well as any response: a closed walk splits at a repeated vertex into two shorter closed walks, one of which has at least the average. At positive cost both equilibrium machines therefore have the same size k, and each attains the maximum payoff against the other (the paper's Lemmas 1 and 2). The one-state all-D deviation gives v_i ≥ P + (k − 1)λ.
3. **k = 1.** Both machines are constant, and each must defect, so the profile is (P, P).
4. **Spanning lasso and merging.** For k ≥ 2, a positional response attaining v_1 must visit all k opponent states (else a smaller machine earns the same). Two of its states that prescribe the same action but see different opponent outputs can be merged into one state that branches on the input (a simulation of the same play with one state fewer). So the response is constant (excluded: one state suffices), or the opponent's output is constant (excluded: all-D is a one-state best response), or the response matches the opponent everywhere, or it complements the opponent everywhere.
5. **Matching is excluded.** A matching response earns at most R. Against all-D the opponent then shows C within every k consecutive rounds (else the matching lasso would end in a D-only cycle and earn P), so all-D earns at least ((k − 1)P + T)/k, and equilibrium forces λ ≤ g(k − 1) < λ. This is the necessity argument of the paper's own Proposition 4 (p. 5: the all-D machine earns at least P + (T − P)/n against a machine that shows C within every n rounds, giving λ ≤ g(n − 1)), applied to a matching lasso.
6. **Complementing recurrent play.** Splitting the equilibrium's recurrent closed walk again, every edge lies on a simple cycle of maximal mean, whose lasso is complementing, so in the recurrent play the two players always choose different actions. In particular v_1 + v_2 = T + S < 2R, which excludes eventual mutual cooperation; this is the necessity half of Proposition 4. Each machine's recurrent state is then a function of its previous state, so the opponent's recurrent states repeat with some period d ≤ k.
7. **Payoff bounds.** Both floors give 2(k − 1)λ ≤ T + S − 2P < T − P, which with 6λ > T − P excludes k ≥ 4. Periods d = 1 and d = 3 leave one player below the floor. So k ∈ {2, 3}, d = 2: strict alternation with v_1 = v_2 = (T + S)/2.
8. **Endgame.** With recurrent opponent states y_C, y_D (μ(y_C, D) = y_D, μ(y_D, C) = y_C): for k = 2, all-C never meets two consecutive D's and earns at least (R + S)/2, so λ ≤ (T − R)/2. For k = 3: an opponent starting on its cycle admits a two-state alternator; one starting in an outside C state falls to all-C; one starting in an outside D state that leaves on D admits a two-state response that plays D first and enters the alternation in the right phase. What remains is an opponent whose initial state outputs D and loops on D. By symmetry both machines are of that kind, and then they play (D, D) forever, contradicting alternation.
9. **Lower bound (Propositions 4, 7 and 8).** If every edge (q, a) of the opponent's graph satisfies u(a, σ(q)) + φ(μ(q, a)) − φ(q) ≤ v for some potential φ, every response earns at most v, since the potential telescopes over the eventual cycle. For the alternator, φ(c) = (T − S)/2 and φ(d) = 0 give v = (T + S)/2; the one-state responses earn (R + S)/2 and P; so the alternator pair is an NE at λ = λ_alt. For two password machines with N ≥ 1 and g(N) ≥ 0, φ(q_k) = (k − 1)(R − P) and φ(q_C) = N(R − P) give v = R. A response with at most N states never plays C while the opponent is at q_C (it would need N + 1 distinct states to count N defections), and with that edge removed the potential φ(q_k) = (k − 1)(b_N − P), φ(q_C) = N(b_N − P) gives v = b_N = (NP + T)/(N + 1); so the pair is an NE yielding (R, R) at λ = g(N). Taking suprema gives λ₂ ≥ max_N g(N) and λ₄ ≥ max{λ₂, λ_alt}.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). **It is full**: it states the conjecture with the paper's own definitions of λ₂ and λ₄ and proves it in the regular regime.

**The formal statement** (`PDStateCost/Statement.lean`). `Machine` is a structure with a state type `Q`, a `Fintype Q` instance, an initial state, an output `out : Q → Act` and a transition `trans : Q → Act → Q` on the opponent's action; `size` is `Fintype.card Q`. `run M₁ M₂ t` is the joint run, with both transitions reading the other machine's output from the same joint state. `payoff₁` is the average of player 1's stage payoffs over `cycleLen M₁ M₂` steps from `cycleStart M₁ M₂ = |Q₁|·|Q₂|`, where `cycleLen` is the least `p > 0` with `run (cycleStart + p) = run cycleStart`: by pigeonhole the joint run is on its eventual cycle by that time, so this is the average over the eventual joint cycle. `IsNE` is Definition 1, quantified over every machine `M' : Machine`. Then

```lean
noncomputable def lamAlt (G : Game) : ℝ := min ((G.T - G.R) / 2) ((G.T + G.S) / 2 - G.P)
noncomputable def lam4 (G : Game) : ℝ :=
  sSup {c : ℝ | 0 ≤ c ∧ ∃ M₁ M₂ : Machine, IsNE G c M₁ M₂ ∧ profile G M₁ M₂ ≠ (G.P, G.P)}
noncomputable def lam2sup (G : Game) : ℝ :=
  sSup {c : ℝ | 0 ≤ c ∧ ∃ M₁ M₂ : Machine, IsNE G c M₁ M₂ ∧ profile G M₁ M₂ = (G.R, G.R)}
def Conjecture : Prop := ∀ G : Game, G.Regular → lam4 G = max (lam2sup G) (lamAlt G)
```

`Game.Regular` is T > R > P > S, 2R > T + S and 2P ≤ R + S. "An NE yields (R, R)" is read as payoff profile (R, R); since mutual cooperation uniquely maximizes the sum of stage payoffs, that is the same as eventual mutual cooperation. Mathlib's `sSup` on ℝ is 0 for an empty or unbounded set, so the values matter only if both sets are nonempty and bounded above. Both are: the λ₄ set contains λ_alt (`alt_NE`) and is bounded by max{max_N g(N), λ_alt} (`lam4_set_bdd`, from `upper_bound`), and the λ₂ set contains g(N) whenever g(N) ≥ 0 (`pw_NE`) and is bounded by max_N g(N) (`lam2sup_set_le`). Both facts are proved and used by `conjecture`, so the audit covers them. A Lean `Machine` has its states in a type in `Type`, and every finite machine can be relabelled onto such a type (for instance `Fin n`) without changing its run, size or payoffs, so quantifying over `Machine` is quantifying over all finite replacement machines. The file also states `UpperBound` and `Lam4Bound`, the same upper bound with λ₂ replaced by its closed form `lam2 G = ⨆ N, g G (N + 1)`. GPT-6.2 Astra reviewed the faithfulness of `Statement.lean` against the paper's quoted definitions and found no gap; its one caveat is the scope, since the paper does not state the regular regime explicitly. The main theorems are `conjecture : Conjecture`, `prop4 : lam2sup G = lam2 G`, `upper_bound : UpperBound` and `lam4_bound : Lam4Bound`.

**The proof.**

- `Basic`: `payoff₁_eq`, the cycle average equals the average over any period of the payoff stream; the player swap `payoff₁_swap`; one-state machines.
- `Positional`: `posM B pol`, the response that tracks the opponent's state and plays `pol`, restricted to the states it visits (a lasso); `simple_realize` turns a reachable simple cycle into such a response with the cycle's mean.
- `Walks`: `cw_bound`, the closed-walk decomposition (every closed walk's mean is at most v if every simple cycle's is, and when equal every edge lies on a simple cycle of mean v); `lemma1`, the paper's Lemma 1.
- `Equilibrium`: `BR.size_le`, `BR.floor`; `no_merge`, with the merged machine on `{q // q ≠ y'}` and its simulation of the original play; `matching_bound` (λ ≤ g(k − 1) for a matching lasso); `recurrent_comp` (the equilibrium's recurrent play is complementing).
- `Endgame`: `alternation` (steps 6 and 7) and `endgame` (step 8, with the all-C deviation `allC_bound`, the two-state alternator and the entry machine `entryM`).
- `Main`: `upper_bound_aux`, `upper_bound`, `lam4_bound`.
- `Equilibria`: `potential_bound`; the alternator `altM` and `alt_NE` (Proposition 7 at λ = λ_alt, with the pair's payoffs); the password machine `pwM N` and `pw_NE` (Proposition 4's sufficiency at λ = g(N) whenever g(N) ≥ 0, with profile (R, R)).
- `Conjecture`: `no_RR` (no positive-cost NE above every g(N) yields (R, R)), `prop4`, and `conjecture`.

`PDStateCost/Audit.lean` fails the build on `sorryAx` or on any axiom other than the standard three. No proof uses `native_decide`. Its output on GitHub Actions (December 4, 2026), compiling the ten modules concatenated as one file in the repository's Lean sandbox (Lean and Mathlib v4.36.0):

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
PDStateCost.potential_bound depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.alt_NE depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.pw_NE depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.no_RR depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.prop4 depends on: [propext, Classical.choice, Quot.sound]
PDStateCost.conjecture depends on: [propext, Classical.choice, Quot.sound]
[exit 0]
```

**Planted defects.** Altered copies of the same file were compiled in the same sandbox, and each failed, as it should.

- **A smaller λ_alt.** With (T − R)/2 replaced by (T − R)/4 in `lamAlt`, `lamAlt_eq` and `alt_bestG1` (a helper of `alt_NE`) fail (`linarith failed to find a contradiction`), and the audit reports `sorryAx` for `upper_bound`, `lam4_bound`, `alt_NE` and `conjecture` (exit 1). The altered statements are false whenever λ₂ < (T − R)/2 (for example T = 2, R = 1, P = 0, S = −1/10, where λ₂ = 1/6): by Proposition 7 the alternator pair is an equilibrium yielding ((T + S)/2, (T + S)/2) for λ up to (T − R)/2.
- **min for max.** With `max` replaced by `min` in `Conjecture`, the proof of `conjecture` fails (`apply` cannot unify `le_antisymm (lam4_bound G hG)`), and the audit reports `sorryAx` for `conjecture` (exit 1). The altered statement is false in the same example, where λ₄ = 1/2 and min{λ₂, λ_alt} = 1/6.
- **A planted gap** (on the upper-bound package before the lower bound was added). A theorem proved by `sorry` and added to the audit list makes the audit fail on it (exit 1).

The package is wired into the repository's `lean/` entry point, `lean.yml` and `lean-sandbox.yml`; its build in `lean.yml` has not yet run.

## What is not claimed

- **Not the first conjecture.** λ₃ = λ_alt, for semi-perfect equilibrium, is not addressed.
- **Only the regular regime.** Outside 2P ≤ R + S nothing is claimed.
- **Only what the conjecture needs from Propositions 4 and 7.** Lean proves the password pair an NE at λ = g(N) and the alternator pair an NE at λ = λ_alt; it does not prove the paper's "if and only if" in Proposition 7, nor its claims about semi-perfect equilibrium.
- **Not refereed.** The proof was checked by one independent referee, Claude Fable 5.2 (Anthropic), and by Lean, not by peer review.

## Possible extension

The upper-bound argument may extend to the strip R + S < 2P < T + S with modest work, but the lower side does not come free there. This is not attempted here.

## Prior work checked (December 4, 2026)

None found that proves or refutes the conjecture.

- arXiv:2611.36033 has one version (v1, November 26, 2026), with no journal reference.
- Semantic Scholar lists no citing papers, and OpenAlex resolves the paper (W7241650363).
- A web search for the thresholds and the alternator conjecture, and one restricted to MathOverflow, found no discussion of the conjecture; it found only the literature the paper builds on (Rubinstein 1986; Abreu and Rubinstein 1988, with lexicographic complexity costs) and Karl H. Schlag, *Dynamic Stability in the Repeated Prisoners' Dilemma Played by Finite Automata* (Bonn SFB 303 discussion paper B-243, 1993), which also charges a cost proportional to the number of states but studies replicator dynamics with discounting, not Nash thresholds under the limit of means.
- Henry Chan Jung, *Finite equilibrium tests for the repeated Prisoner's Dilemma with state costs*, Zenodo, [doi:10.5281/zenodo.24731937](https://doi.org/10.5281/zenodo.24731937) (December 2, 2026, unrefereed), tests the conjecture on small machines (Nash ceilings for pairs of three-state machines at four regular payoff quadruples, and a four-state family) and states that it remains open for larger machines. Its appendix sketches, without an independent check, an exclusion of pairs with at least five states when λ₂ < λ_alt.
- GitHub code search for "2611.36033" finds three repositories: two RSS fetchers and the first author's homepage, which lists the preprint and a poster at RHPL 2026 (co-located with FSTTCS 2026) and claims nothing beyond the paper.
- [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents): GitHub code search for "2611.36033" and for "prisoner" returns no file.
- [lefttosolve.com](https://lefttosolve.com): its front page lists no entry for the paper, and a query for "prisoner" returned no matching entry. The site's search runs in the browser, so this check is weak.
- Google Scholar was not checked.

## Credit

The statement, its setting and the lower bound are due to Omar Muhammad and Amrit Mahendra Joseph. GPT-6.2 Astra (OpenAI) found the proof of the upper bound in run x007-r1 of the cross-field conjectures experiment ([run record](https://github.com/incrediblecrab/armchair-mathematics/tree/cross-field-conjectures/results/cross-field-conjectures/targets/x007-r1)), on a statement that was the pipeline's extraction from the paper plus a paragraph added by a person after reading the rendered pages. An independent referee, Claude Fable 5.2 (Anthropic), checked Astra's written proof by hand, reconstructed the structure formalised above, and ran an exact enumeration on a remote Wolfram kernel at sampled parameter points; the referee's scripts are not in the repository. The Lean proof was written with Claude Opus 5.5 (Anthropic); GPT-6.2 Astra (OpenAI) drafted the Lean proofs of the potential bound, the alternator equilibrium and the password equilibrium, and reviewed the faithfulness of the formal statement. Not refereed.

Two steps of the proof reuse arguments of Dilip Abreu and Ariel Rubinstein, *The structure of Nash equilibrium in repeated games with finite automata*, Econometrica 56(6) (1988), 1259–1281. The merge lemma (step 4) is the argument of their proof of Theorem 1(c) (p. 1270): "if the corresponding actions of player 1 are distinct, a single state can be used to effect the required transition by exploiting the switch in player 1's actions". The matching/complementing dichotomy (steps 4 and 6) is their Theorem 1*(c) (p. 1271) and its consequence for 2 × 2 games on p. 1272: "all G-action pairs in the cycle must lie on one or the other diagonal of the matrix". Their Theorem 1*(c) (p. 1271) states the dichotomy for any two periods outside Phase II, and p. 1272 gives the equilibrium-cycle corollary; the proof here applies it to every optimal lasso of a best response. The equal-size step rests on their Lemma 1 (p. 1267) and the paper's Lemmas 1 and 2, and the all-D floor is the paper's Lemma 4. Ruling out matching cycles (step 5) is the necessity argument of the paper's own Proposition 4 (p. 5), applied to a matching lasso. For the period analysis and the initial-state endgame no prior record was found. Henry Chan Jung's Zenodo note ([doi:10.5281/zenodo.24731937](https://doi.org/10.5281/zenodo.24731937), December 2, 2026) tested the conjecture on small machines and called it open.
