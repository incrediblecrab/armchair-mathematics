# Fidelity (answer-aware; never shown to the solver)

Official challenge: `openai_math/lean/ComparatorChallenges/CliqueFreeLog.lean`, declaration `OAI.CliqueFreeLog.logarithmic_independence_bound (r : ℕ) (hr : 4 ≤ r)` (solution module `OAI.Combinatorics.CliqueFree.Main`). Paper: `A-Logarithmic-Independence-Bound-for-Clique-Free-Graphs-September-25-2026`, Theorem 1.1.

`Problem.averageDegree` is the official definition verbatim, except that `{V : Type*}` becomes `{V : Type}`. `P` is the official conclusion verbatim, with two changes:
- The bound `r` ranges over all of ℕ, not only `4 ≤ r`.
- The graph binders `∀ {V : Type} [Fintype V] (G : SimpleGraph V)` become explicit.

The constant c_r is existential, so no constant from the paper appears.

## How the official theorem gives answer_P

The argument is immediate, but it has two cases.
- **Case `4 ≤ r`.** This is the official theorem itself.
- **Case `r < 4`.** Take the constant `c` that the official theorem gives at `r = 4`. A `K_r`-free graph is also `K_4`-free by `SimpleGraph.CliqueFree.mono (h : r ≤ 4)`, so the same `c` works.

For r ≤ 2 the hypotheses are in fact vacuous:
- `CliqueFree 0` is false.
- `CliqueFree 1` forces V to be empty, so the average degree is 0.
- `CliqueFree 2` forces no edges.

For r = 3 the statement is the triangle-free theorem of Ajtai–Komlós–Szemerédi (1980) and Shearer (1983), which predates the question. Including it does not change what is being asked. It does follow, as shown, from the official r = 4 case. `∀ r` matches the brief ("for every r there is c_r > 0") and the 1981 question ("for each fixed r") better than `4 ≤ r` would.

## Background in the statement

"Ajtai, Erdős, Komlós and Szemerédi (1981) asked whether this holds." The source is Combinatorica 1(4) (1981) 313–317, p. 314, Equation (3); the paper also records it as Erdős Problem 802. The statement does not mention:
- the triangle-free case;
- Shearer's n log d / (d log log d) bound;
- the AEKS log log bound;
- that the order n log d / d is best possible.

## Doubtful identifiers (official toolchain is Lean v4.34.1 at Mathlib rev d13f23b; this experiment uses v4.33.1)

- `SimpleGraph.indepNum`: added to Mathlib in 2024. A read-only grep of the local v4.33.1 Mathlib pin (0df444a) finds `noncomputable def indepNum` and `theorem CliqueFree.mono (h : m ≤ n)` in `Mathlib/Combinatorics/SimpleGraph/Clique.lean`.
- `SimpleGraph.CliqueFree`, `SimpleGraph.edgeFinset` (its `Fintype G.edgeSet` instance comes from `classical` and `Fintype V`), and `Real.log`: long-standing.

## Judging rubric (key steps of the published proof)

1. **Entropy optimizer.** Maximise F_G(w) = Σ_v w_v(1 − log w_v) − M_G(w) over nonnegative vertex weights, where M_G(w) = Σ_{uv∈E} w_u w_v. A maximizer exists and is positive, satisfies the stationarity condition log(1/w_v) = w(N(v)), and obeys a divergence identity for F_G(w) − F_G(q).
2. **Cross-mass bound from K_r-freeness.**
   - Random multipliers m_v come from a construction that is recursive on the clique size. They are bounded, have mean 1, and give small expected edge mass, which is the step that uses K_r-freeness.
   - These multipliers bound the directed edge mass between any vertex sets S and D of weight ≤ e^x by C_r g_x(w(S)) at a maximizer.
3. **Invariance under graph surgery.** The cross-mass condition, edge mass, triangle mass and neighbourhood weights are preserved or decrease under edge deletion and under vertex splitting. A splitting must preserve weights and be injective on directed edges.
4. **Weighted triangle theorem.** The cross-mass condition implies T_G(w) ≤ C_△ M_G(w). The proof runs in stages:
   - Peel edges with small common-neighbourhood weight.
   - Run reversible random walks inside each N(u); entropy smoothing gives a time at which the walks from v and z are close in total variation on average over triangles.
   - Shared rejection sampling groups the incident edges of u.
   - Split vertices to cut the maximum neighbourhood weight from e^x to e^{√x}, with summable losses.
   - Finish with the terminal bound T ≤ (L/3)M.
5. **Closure: greedy selection at bounded maximum degree Δ.**
   - At the constant weight (log Δ)/Δ, F* ≥ c·n(log Δ)²/Δ.
   - Weighted averaging over the chosen vertex counts edges inside its neighbourhood as triangles. The triangle bound then finds a vertex whose closed-neighbourhood deletion costs at most D_r log Δ of F*.
   - Iterating gives α ≥ n log Δ/(4 D_r Δ).
6. **Average to maximum degree.** Deleting the high-degree vertices converts the maximum-degree bound into α(G) ≥ c_r n log d / d for average degree d ≥ 2.
