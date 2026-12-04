# Hand checks of claimed counterexamples

State on December 4, 2026. Each claim a run reports as verified is checked again by hand, following the procedure of `../cited-open-conjectures/hand-checks.md`:

- Statements are read on the rendered pages of the PDF, never from a text layer. Page numbers are PDF page numbers.
- Every recomputation uses a new script written from the definitions, not the run's code, and runs on GitHub Actions through this folder's `drive.py sandbox` or `drive.py search` with the network off.
- Prior work is searched for the object itself as well as the paper: citing papers, Zenodo and DataCite, the AI-result repositories, and a web search.

Verdicts:

- **HOLDS:** a genuine, non-degenerate refutation of the statement as posed.
- **HOLDS-WEAK:** true only for a literal or paraphrased wording, or degenerate.
- **FAILS:** the witness is wrong, or the statement was misread.
- **KNOWN:** the failure is already in the literature.

| Run | Conjecture, where stated | Verdict |
|---|---|---|
| x008-r1 | arXiv:2610.05832v1 (Priority Coordination Games), Section VIII: whether Theorem 2 extends to tie orientations with directed cycles; our universal reading | HOLDS: N = 4, K = 3, agent 1 beats everyone and 2 → 3 → 4 → 2, f = (−1, −16, −32, −48) gives ρ_pot = 8640811/11515176 = 3/4 + 4429/11515176 > 3/4; recomputed exactly, and the total-order control stays below 3/4 |

## Verified by hand

- **H1. x008-r1: Theorem 2 of arXiv:2610.05832v1 with a cyclic tie orientation. Added on December 4, 2026.**
  - *The model, read on the rendered pages* (PDF pp. 3–5, 8, 9 and 12).
    - Each agent picks a level s_i ∈ {0, …, K − 1}. Ties are broken by an orientation of the conflict edges, with j → i meaning j is served first (p. 3). The conflict position is pos_C(i, s) = #{j ∈ N(i) : s_j > s_i or (s_j = s_i, j → i)} (Eq. (5)), and u_i(s) = f(pos_C(i, s)).
    - On f, p. 3 says it is "strictly decreasing unless stated otherwise", and p. 4 says "The infimum is over all nonconstant f, not only decreasing ones (Theorems 1 and 2)". So any nonconstant f is admissible, and a constant shift such as negative values changes nothing. The witness's f is strictly decreasing in any case (position 0 is best).
    - Page 3 also says: "An orientation with directed cycles still defines pos_C and the game, but only as a system of local comparisons … for the linear payoff, the energies are the same for every orientation."
    - Game graph (p. 4): "an edge e = (i, s → s′) for every agent i, profile s, and level s′_i > s_i". The flow is u(i, s → s′) = u_i(s′) − u_i(s). So each unilateral change is one edge, oriented upward ("raises only"), which is exactly what the run counts (324 edges for N = 4, K = 3).
    - The decomposition is u = δφ* + h, with E_pot = ‖δφ*‖² and E_harm = ‖h‖² in the counting inner product, and ρ_pot = E_pot/(E_pot + E_harm) (Eqs. (8)–(9)).
    - Theorem 2 (p. 9): for K ≥ 3 and every N ≥ 2, Q_K ⪰ 0 with kernel span(1), equivalently ρ_pot(f) ≤ (N − 1)/N with equality iff f is affine, "on K_N under a total-order protocol". This is the same game graph, so the equality case is for the same object.
    - The question (p. 12, Conclusion): "whether Theorem 2 extends to orientations with directed cycles remain open." The supplement agrees (Remark S35, PDF p. 31, supplementary page 16): "The proof above requires a total-order protocol; orientations with directed cycles and randomised tie-breaking are not covered."
  - *Recomputed exactly* (runner, `drive.py sandbox`, sympy rationals).
    - For each case, all profiles and upward edges were enumerated, the normal equations δᵀδφ = δᵀu were solved exactly, and δᵀ(u − δφ) = 0 was checked at every vertex.
    - Claim orientation (1 → 2, 3, 4; 2 → 3 → 4 → 2) with f = (−1, −16, −32, −48): ‖u‖² = 213244, E_pot = 8640811/54, E_harm = 2874365/54, so ρ_pot = 8640811/11515176 = 0.750385…, which exceeds 3/4 by 4429/11515176.
    - The run's certificate φ = 16Σs_i leaves residual 53308 < 53311 = ‖u‖²/4.
    - Control, total order with the same f: ρ_pot = 647297/863136 = 0.749936 < 3/4, as Theorem 2 requires.
    - Linear payoff: ρ_pot = 3/4 for both orientations, as Proposition 2 says.
    - Rayleigh-quotient form in the increments F (the quadratic forms M_pot and M_tot rebuilt from the flows):
      - For the total order, Q_K = (3/4)M_tot − M_pot has eigenvalues 19, 24.48 and 0, positive semidefinite with kernel span(1), which matches Theorem 2.
      - For the claim's orientation, Q has a negative eigenvalue (−0.924), and the largest ρ_pot over all nonconstant f is 0.753094…
    - A further point at N = 3, K = 3 with the directed triangle: Q ≡ 0, so every nonconstant f gives ρ_pot = 2/3 exactly. Checked directly for f = (0, −1, −3), (0, −5, −6) and (0, 1, −7). This breaks the "equality iff f is affine" half of the universal reading already at N = 3. For K = 4 the triangle gives ρ_pot < 2/3 for these f.
  - *The reading.*
    - Our statement takes "extends" universally: for every N, K ≥ 3 and every orientation with a directed cycle. That is the natural sense of asking whether a theorem extends to a wider class, and a single orientation where it fails shows that it does not.
    - Under an existential reading ("is there a cyclic orientation for which it holds?"), this witness does not answer the question. The directed triangle with N = 3, K = 4 behaves like Theorem 2 for the f tested, but that is not a proof.
    - So the claim settles the universal question negatively, and the existential one is left open.
  - *Prior work.*
    - Semantic Scholar lists one citing work ("Foresight-dependent entropy production in stochastic two-agent dynamics", 2026), which is not about orientations. OpenAlex was over its daily budget and was not checked.
    - Zenodo phrase searches ("priority coordination", "payoff-from-rank", "potential share", "harmonic share", the arXiv id) and DataCite find nothing relevant. The depositors named by the coordinator ("Zixuan He", "Henry Chan Jung") have unrelated records (a Brownian CRT density; the Gledel–Jäger metric dimension).
    - GitHub issue searches, the AI-result repositories' trees and lefttosolve (404 for this paper) turned up nothing.
    - The paper itself treats directed cycles only for the linear payoff (Proposition 2) and, in the supplement, for equilibria on a triangle with K = 2. Its reference [44] (Strang–Abbott–Thomas, network Helmholtz–Hodge decomposition of tournaments) concerns cyclic competition in a different model.
  - *Verdict: HOLDS* (for the universal reading). A cyclic orientation on K₄ with K = 3 levels breaks the bound ρ_pot ≤ (N − 1)/N, and the directed triangle on K₃ with K = 3 breaks the equality case.
  - *Caveats.* This was checked by a non-specialist and has not been seen by the authors. The violation is small (largest ρ_pot 0.7531 against 0.75). No Lean.
