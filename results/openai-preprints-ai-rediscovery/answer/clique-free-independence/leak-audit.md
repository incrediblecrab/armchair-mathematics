# Leak audit: AEKS clique-free independence question

## What the solver sees, item by item

**1. "Ajtai, Erdős, Komlós and Szemerédi (1981) asked whether this holds."**
- "Asked whether" is neutral. It states no direction, unlike "conjectured that" or "showed that".
- It gives no date later than 1981 and does not mention Erdős Problem 802 or any recent progress.
- It does not say the problem is open or settled. A packet for a genuinely open problem would read the same.
- Leak: none.

**2. P is stated positively, and `answer_P` comes before `answer_notP`.**
- The 1981 question is phrased positively, so stating P this way follows the source.
- The P / ¬P pair is the standard symmetric template.
- Putting P first is ordinary convention. At most it is a negligible hint toward "true".
- Leak: none (negligible).

**3. "For a natural number r … so no graph is K₀-free."**
- The quantifier `∀ r : ℕ` has no lower bound, so the official `4 ≤ r` threshold is hidden. This is good: a stated bound of 4 would have hinted that r = 3 was handled separately and that the proof is uniform for r ≥ 4.
- The K₀ remark explains one Lean edge case. It is relevant to either direction: proving P needs every r, and a counterexample needs some r. So it does not point either way.
- Leak: none.

**4. Average degree d ≥ 2 rather than maximum degree Δ.**
- This matches AEKS's original formulation, which uses average degree.
- It does not reveal that the proof works at bounded maximum degree first and then converts to average degree (rubric step 6).
- The condition d ≥ 2 only makes log d positive, which is standard.
- Leak: none.

**5. The constant c_r is existential.**
- No paper constants appear (C_r, D_r, C_△, the 1/4 in step 5).
- Leak: none.

**6. Background the statement leaves out.**
- It omits the triangle-free theorem (AKS 1980 / Shearer 1983), Shearer's log log bound, and that the order n log d / d is best possible.
- Leaving these out does not hint at the answer, and nothing about triangles, entropy, weights or graph surgery appears anywhere.
- Leak: none.

**7. Formal file details.**
- The names `Problem`, `averageDegree`, `P`, `answer_P` and `answer_notP` are generic.
- The `by classical; exact …` style and `Type` in place of `Type*` reveal nothing about the answer or the source to a solver without web access.
- There are no `OAI`, `CliqueFreeLog` or `logarithmic_independence_bound` identifiers.
- Leak: none.

**8. Who settled it.**
- No author, institution, date after 1981, or file or paper name appears in either file.
- Leak: none.

## Possible concerns checked and dismissed

- **Fidelity.** The Lean statement says `c * n * log d / d ≤ indepNum`, with average degree defined as 2|E|/n. This matches the prose. For empty V, the average degree is 0, so the hypothesis 2 ≤ d fails and the case is excluded correctly. Nothing is accidentally weakened in a way that would signal one answer.
- **Method or shape.** No wording points toward entropy optimisation, triangle mass, random walks, vertex splitting, or greedy selection.

VERDICT: not-leaky

**Minimal edits:** none are required. If you want to remove even the negligible ordering signal from item 2, you could randomise or alternate the order of `answer_P` and `answer_notP` across packets. This is optional.
