# Theorem 2 of arXiv:2610.05832 does not extend to every cyclic tie orientation

**A mathematical statement from a game theory paper.** Zhihao Lin, Jianglin Lan, Anh-Tu Nguyen and Yoshinobu Kawahara, *Priority Coordination Games: Hodge Decomposition and a Sharp Design Limit*, [arXiv:2610.05832v1](https://arxiv.org/abs/2610.05832v1) (October 5, 2026), Section VIII.

**Witness.** N = 4 agents, K = 3 levels, the complete conflict graph K₄, tie orientation 0 → 1, 0 → 2, 0 → 3, 1 → 2, 2 → 3, 3 → 1 (agent 0 wins every tie, and agents 1, 2, 3 form a directed triangle), and f = (−1, −16, −32, −48). Then ρ_pot = 8640811/11515176 = 3/4 + 4429/11515176 ≈ 0.750385 > 3/4 = (N − 1)/N [Lean].

**Equality case.** On the directed triangle 0 → 1 → 2 → 0 with N = K = 3, the non-affine f = (0, −1, −3) has ρ_pot = 2/3 = (N − 1)/N exactly [Lean].

**In plain words.** In a priority game, each agent picks a priority level, agents are served from the highest level down, and ties between two agents are broken by a fixed rule: an arrow between them says who goes first. An agent's payoff depends only on how many of the others are served before it. The paper splits the incentives of such a game into a part that a common objective can capture (the potential part) and a part that no common objective captures (the harmonic part). Its Theorem 2 says that when ties are broken by a fixed ranking of the agents, no payoff rule makes the potential share larger than (N − 1)/N, and only affine payoff rules reach it. The paper leaves open whether this holds when the tie-breaking arrows contain a cycle, such as 1 beats 2, 2 beats 3, and 3 beats 1. It does not hold for every such cycle: with four agents, three levels and one cycle, the payoff above has a potential share slightly above 3/4. With three agents and three levels on the directed triangle, the equality half fails as well.

## The statement

**The question** (Section VIII, Conclusion, page 12): "At finite K the extremality of affine payoffs can fail off the complete graph and under randomised tie-breaking (Section VII-D); whether it holds on every regular graph for continuous priorities, for which N it fails at K = 2, and whether Theorem 2 extends to orientations with directed cycles remain open."

**Theorem 2** (page 9): "For every K ≥ 3 and every N ≥ 2, Q_K ⪰ 0 with ker Q_K = span(1). Equivalently, among all nonconstant payoff-from-rank functions on K_N under a total-order protocol with K ≥ 3 priority levels, ρ_pot(f) ≤ (N − 1)/N with equality iff f is affine." The supplement agrees that cycles are not covered (Remark S35, PDF page 31, which is printed supplementary page 16): "The proof above requires a total-order protocol; orientations with directed cycles and randomised tie-breaking are not covered."

**The model**, from the rendered pages 3 and 4:

- Agents are [N] = {0, …, N − 1}; each picks a level s_i ∈ {0, …, K − 1}, and s ∈ S = {0, …, K − 1}^N (Section II-A).
- "we model a deterministic protocol as an orientation of the conflict edges: we write j → i if, on a tie, j is served before i" (Section II-B). Page 3 adds: "An orientation with directed cycles still defines pos_C and the game, but only as a system of local comparisons".
- The conflict position is pos_C(i, s) = #{j ∈ 𝒩(i) : s_j > s_i or (s_j = s_i, j → i)} (Eq. (5)), and u_i(s) = f(pos_C(i, s)). On page 4: "The infimum is over all nonconstant f, not only decreasing ones (Theorems 1 and 2)". Both witnesses here are strictly decreasing in any case.
- The game graph has "an edge e = (i, s → s′) for every agent i, profile s, and level s′_i > s_i (with s′_{−i} = s_{−i})". The flow is u(i, s → s′) = u_i(s′) − u_i(s), and the gradient is (δφ)(i, s → s′) = φ(s′) − φ(s) (Section II-C). Flows carry the counting inner product ⟨x, y⟩ = Σ_e x(e)y(e) (Section I-B).
- u = δφ⋆ + h with δφ⋆ the projection of u onto im δ (Eq. (8)); ℰ_pot = ‖δφ⋆‖², ℰ_harm = ‖h‖² (Eq. (9)), and ρ_pot = ℰ_pot/(ℰ_pot + ℰ_harm).

**Our reading.** The question does not say whether "extends" means to every orientation with a directed cycle or to some. The reading below, the universal one, is ours, not the paper's: for every N ≥ 3, every K ≥ 3 and every orientation of K_N that contains a directed cycle, every nonconstant f on {0, …, N − 1} has ρ_pot(f) ≤ (N − 1)/N, with equality iff f is affine. One orientation where this fails answers the universal reading in the negative. The refutation does not depend on the arrow-direction convention: reversing every arrow, every level (s ↦ K − 1 − s) and f (r ↦ f(N − 1 − r)) leaves ρ_pot unchanged, and a reversed cyclic orientation is still cyclic. The existential reading, whether some cyclic orientation satisfies Theorem 2, is not answered here.

The bound is not trivially false for cycles: by Proposition 2 (page 5) the linear payoff has the same energies for every orientation, so it has ρ_pot = (N − 1)/N under every protocol, cyclic or not.

## The counterexample

The paper indexes agents from 0. In the run record and the hand check the same orientation is written 1 → 2, 1 → 3, 1 → 4, 2 → 3, 3 → 4, 4 → 2, with agents numbered from 1.

There are 3⁴ = 81 profiles and 324 edges (i, s → s′) with s′_i > s_i: each of the 4 agents has 3 upward level changes (0 → 1, 0 → 2, 1 → 2) for each of the 27 profiles of the others.

- ‖u‖² = 213244.
- With φ(s) = 16 Σᵢ sᵢ, ‖u − δφ‖² = 53308. Since the projection residual is the smallest such residual, ℰ_harm ≤ 53308 < 53311 = ‖u‖²/4. As ℰ_pot + ℰ_harm = ‖u‖², this gives ℰ_pot > 3ℰ_harm and ρ_pot > 3/4. No linear system has to be solved for this step.
- The exact projection is δψ for an explicit ψ with values in (1/324)ℤ, checked by δᵀ(u − δψ) = 0 at all 81 profiles. It gives ℰ_pot = 8640811/54, ℰ_harm = 2874365/54 and ρ_pot = 8640811/11515176.

On the directed triangle with N = K = 3 there are 27 profiles and 81 edges. For f = (0, −1, −3), ‖u‖² = 252, ℰ_pot = 168 and ℰ_harm = 84, so ρ_pot = 2/3. That f is not affine, since f(0) − 2f(1) + f(2) = −1 ≠ 0.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). It is full: the formal statement is built from the paper's definitions, and both refutations are proved.

**The formal statement** (`PriorityCoordination/Statement.lean`), abridged:

```lean
abbrev Profile (N K : ℕ) := Fin N → Fin K

structure Orientation (N : ℕ) where
  beats : Fin N → Fin N → Bool            -- beats j i = true is the paper's j → i
  irrefl : ∀ i, beats i i = false
  orient : ∀ i j, i ≠ j → (beats i j = true ↔ beats j i = false)

def Orientation.HasDirectedCycle (o : Orientation N) : Prop :=
  ∃ i, Relation.TransGen (fun j k => o.beats j k = true) i i

def servedBefore (o : Orientation N) (i : Fin N) (s : Profile N K) : Finset (Fin N) :=
  Finset.univ.filter fun j => j ≠ i ∧ (s i < s j ∨ (s j = s i ∧ o.beats j i = true))
def pos (o : Orientation N) (i : Fin N) (s : Profile N K) : Fin N := ⟨(servedBefore o i s).card, _⟩
def payoff (o : Orientation N) (f : Fin N → ℝ) (i : Fin N) (s : Profile N K) : ℝ := f (pos o i s)

abbrev Edge (N K : ℕ) := {e : Fin N × Profile N K × Fin K // e.2.1 e.1 < e.2.2}   -- (i, s, s′_i)
def Edge.dst (e : Edge N K) : Profile N K := Function.update e.1.2.1 e.1.1 e.1.2.2
abbrev Flow (N K : ℕ) := EuclideanSpace ℝ (Edge N K)                                -- counting inner product

def gameFlow (o : Orientation N) (f : Fin N → ℝ) : Flow N K :=
  WithLp.toLp 2 fun e => payoff o f e.agent e.dst - payoff o f e.agent e.src
def grad : (Profile N K → ℝ) →ₗ[ℝ] Flow N K   -- (δφ)(e) = φ(dst e) − φ(src e)

noncomputable def potPart (K : ℕ) (o : Orientation N) (f : Fin N → ℝ) : Flow N K :=
  (LinearMap.range grad).starProjection (gameFlow o f)                        -- δφ⋆
noncomputable def Epot K o f : ℝ := ‖potPart K o f‖ ^ 2
noncomputable def Eharm K o f : ℝ := ‖gameFlow o f - potPart K o f‖ ^ 2        -- h = u − δφ⋆
noncomputable def rhoPot K o f : ℝ := Epot K o f / (Epot K o f + Eharm K o f)

def Nonconstant (f : Fin N → ℝ) : Prop := ∃ a b, f a ≠ f b
def IsAffine (f : Fin N → ℝ) : Prop := ∃ α β : ℝ, ∀ r : Fin N, f r = α + β * ((r : ℕ) : ℝ)

def UniversalCyclicExtension : Prop :=
  ∀ N K : ℕ, 3 ≤ N → 3 ≤ K → ∀ o : Orientation N, o.HasDirectedCycle →
    ∀ f : Fin N → ℝ, Nonconstant f →
      rhoPot K o f ≤ ((N : ℝ) - 1) / N ∧ (rhoPot K o f = ((N : ℝ) - 1) / N ↔ IsAffine f)
```

ℰ_pot is the squared norm of Mathlib's orthogonal projection of u onto the range of δ, in the space of flows with the counting inner product, and ℰ_harm is the squared norm of the rest, as in Eqs. (8) and (9). The flow has no third component: u is built from payoff differences along edges, so the decomposition is u = δφ⋆ + h only. An edge is stored as (i, s, s′_i) with s′_i > s_i, which lists each edge of the game graph once.

**The proof.**

- `PriorityCoordination/Hodge.lean`: for any subspace S with a projection P, ‖u‖² = ‖Pu‖² + ‖u − Pu‖² and ‖u − Pu‖² ≤ ‖u − w‖² for w ∈ S. `rhoPot_gt_of_certificate` turns an integer inequality n‖u − δφ‖² < ‖u‖² into ρ_pot > (n − 1)/n. `rhoPot_eq_of_potential` proves that if D·u − δψ has zero divergence at every profile, then δ(ψ/D) is the projection and ρ_pot = ‖δψ‖²/(‖δψ‖² + ‖D·u − δψ‖²). In both, the norms reduce to sums of integer squares over the edges.
- `PriorityCoordination/Witness.lean`: `o4` and `o4_hasDirectedCycle` (1 → 2 → 3 → 1); `normSq_u4` (‖u‖² = 213244), `resid_phi4` (‖u − δφ‖² = 53308) and `certificate4` (4 · 53308 < 213244), each by `decide +kernel` over the 324 edges; `rhoPot_o4_gt` (ρ_pot > 3/4) and `not_universalCyclicExtension : ¬ UniversalCyclicExtension`. The exact value: `div_psi4` checks δᵀ(324u − δψ) = 0 at all 81 profiles, and `rhoPot_o4` proves ρ_pot = 8640811/11515176.
- `PriorityCoordination/Triangle.lean`: `o3` and its cycle, `div_psi3`, `rhoPot_o3` (ρ_pot = 2/3), `f3_not_affine`, and `not_universalCyclicExtension_equality : ¬ UniversalCyclicExtension`, which uses the equality half only.

The table ψ in each exact proof was computed outside Lean, on GitHub Actions in exact rational arithmetic, and is only an input: Lean checks the divergence condition itself, so a wrong table would fail to compile.

No `native_decide`, `sorry` or new axiom is used; `PriorityCoordination/Audit.lean` fails the build otherwise. Its output on GitHub Actions (December 4, 2026), compiling the five modules concatenated as one file in the repository's Lean sandbox (Lean and Mathlib v4.36.0):

```
PriorityCoordination.rhoPot_gt_of_certificate depends on: [propext, Classical.choice, Quot.sound]
PriorityCoordination.rhoPot_eq_of_potential depends on: [propext, Classical.choice, Quot.sound]
PriorityCoordination.normSq_u4 depends on: [propext, Classical.choice, Quot.sound]
PriorityCoordination.resid_phi4 depends on: [propext, Classical.choice, Quot.sound]
PriorityCoordination.certificate4 depends on: [propext, Classical.choice, Quot.sound]
PriorityCoordination.rhoPot_o4_gt depends on: [propext, Classical.choice, Quot.sound]
PriorityCoordination.not_universalCyclicExtension depends on: [propext, Classical.choice, Quot.sound]
PriorityCoordination.rhoPot_o4 depends on: [propext, Classical.choice, Quot.sound]
PriorityCoordination.rhoPot_o3 depends on: [propext, Classical.choice, Quot.sound]
PriorityCoordination.not_universalCyclicExtension_equality depends on: [propext, Classical.choice, Quot.sound]
[exit 0]

```

The package's own build in `lean.yml` passed on GitHub Actions (run 47388509086, success, December 4, 2026), with every audit line on the three standard axioms.

**Planted defects.** Four altered copies of the same file were compiled in the same sandbox, and all four failed (exit 1), as they should. A failing proof shows that the proof depends on the change; that the altered claims are false comes from the computations noted with each.

- **An acyclic orientation.** The witness orientation replaced by the index protocol on K₄ (0 → 1, 0 → 2, 0 → 3, 1 → 2, 1 → 3, 2 → 3). The cycle proof fails (`decide` finds 3 → 1 false); `normSq_u4`, `resid_phi4`, `certificate4`, `div_psi4` and `sum_harm4` fail in the kernel; and the audit reports `sorryAx` for `normSq_u4`, `resid_phi4`, `certificate4`, `rhoPot_o4_gt`, `not_universalCyclicExtension` and `rhoPot_o4`. The altered claim is false: under the index protocol ρ_pot = 647297/863136 < 3/4, so no φ can give 4‖u − δφ‖² < ‖u‖².
- **An affine payoff.** f = (0, −1, −2, −3) in place of the witness. The same five kernel checks fail, with the same six audit failures. The altered claim is false: by Proposition 2 the linear payoff has ρ_pot = 3/4 exactly, so ℰ_harm = ‖u‖²/4.
- **A `sorry`.** The proof of `certificate4` replaced by `sorry`. The audit reports `sorryAx` for `certificate4`, `rhoPot_o4_gt` and `not_universalCyclicExtension`.
- **An acyclic triangle.** The directed triangle replaced by 0 → 1, 1 → 2, 0 → 2. The cycle proof fails, `div_psi3` and `sum_harm3` fail in the kernel, and the audit reports `sorryAx` for `rhoPot_o3` and `not_universalCyclicExtension_equality`. The altered claim is false: under this total order the same f has ρ_pot = 124/189 < 2/3 [computation].

## Controls

**Checks of the conventions against the paper's own numbers** [computation]. The gate `src/final_check.py`, written from the definitions with the Python standard library only, enumerates profiles and upward edges, solves the normal equations of the projection in exact rational arithmetic and checks that the residual has zero divergence at every profile. On GitHub Actions (300-second sandbox, December 4, 2026) all 13 checks passed; with the triangle's arrow 2 → 0 reversed as a planted defect, its three triangle checks failed (exit 1). It checks:

- **Theorem 2's printed example.** For K = 2, N = 7, the index protocol and increments F = (9, 8, 6, 4, 2, 1), that is f = (0, −9, −17, −23, −27, −29, −30), it gives ρ_pot = 53454277/62354880, the value printed on page 9.
- **Proposition 2.** For the linear payoff on K₄ with K = 3 it gives ℰ_pot = 648 and ℰ_harm = 216 under both the witness orientation and the index protocol. These are c_K Σᵢ dᵢ² and c_K Σᵢ dᵢ with c_K = K^{N−1}(K² − 1)/12 = 18 (Eq. (15)), so ρ_pot = 3/4.
- **The witness and its controls.** It reproduces ‖u‖² = 213244, ℰ_pot = 8640811/54 and ℰ_harm = 2874365/54 at the witness, ρ_pot = 647297/863136 under the index protocol, ρ_pot = 2/3 on the triangle for f = (0, −1, −3) and (0, −5, −6), and ρ_pot = 124/189 for f = (0, −1, −3) under the total order on K₃.

From hand check H1 of the cross-field experiment, which recomputed the claim with its own code in exact rational arithmetic on GitHub Actions [computation]:

- **Total order.** The same f under the index protocol on K₄ gives ρ_pot = 647297/863136 ≈ 0.749936 < 3/4, as Theorem 2 requires.
- **Linear payoff.** f(r) = −r gives ρ_pot = 3/4 under both orientations, as Proposition 2 says.
- **The quadratic forms.** Rebuilt from the flows in the increments F_j = f(j − 1) − f(j), the form Q = (3/4)M_tot − M_pot of Eq. (19) has eigenvalues 19, 24.48 and 0 for the total order, positive semidefinite with kernel span(1). For the cyclic orientation it has a negative eigenvalue (−0.924), and the largest ρ_pot over all nonconstant f is 0.753094…
- **The triangle.** For N = K = 3 on the directed triangle, Q ≡ 0, so every nonconstant f gives ρ_pot = 2/3; checked directly for f = (0, −1, −3), (0, −5, −6) and (0, 1, −7). Lean proves the first. With K = 4 the triangle gives ρ_pot < 2/3 for these f.
- **Why every nonconstant f gives 2/3 on the triangle** [computation], an argument from the hand-checked values (H1 and the review), not a Lean theorem. On the triangle (N = K = 3), ρ_pot depends only on the two increments of f, through a quadratic form in two variables. Its values at three pairwise non-proportional increment vectors are: f = (0, −1, −3) with ℰ_pot = 168 and ‖u‖² = 252; f = (0, 0, −1) with ℰ_pot = 24 and ‖u‖² = 36; and the linear payoff, 72 of 108 by Proposition 2. All three give 2/3. Since ℰ_pot − (2/3)‖u‖² is a quadratic form vanishing at three pairwise non-proportional vectors, it is identically zero. Lean proves the single case f = (0, −1, −3).

## What is not claimed

- **The existential reading stays open.** Whether some orientation with a directed cycle satisfies Theorem 2 is not answered. The directed triangle with N = 3, K = 4 stayed below 2/3 for the three f tested [computation], which is not a proof.
- **The reading is ours.** The paper asks "whether Theorem 2 extends to orientations with directed cycles" without a quantifier.
- **The violation is small.** The excess at the witness is 4429/11515176 ≈ 0.0004, and about 0.003 at this orientation's optimum (largest ρ_pot about 0.7531 against 0.75, per H1 [computation]). It is exact and proved, so the risk is one of significance, not correctness. The authors' Section VII-D reports related small affine-payoff violations off K_N, so they may already suspect this. Nothing is claimed about other N and K, or about how large the excess can be.
- **Not the Q_K form.** The paper's Q_K (Eq. (19)) is set up for the index protocol; the formal statement uses ρ_pot directly and does not formalize Q_K.
- **Not refereed.** This was checked by a non-specialist and by Lean, and has not been seen by the authors.

## Prior work checked (December 4, 2026)

None found that answers the question. The searches are those of hand check H1; the arXiv version was rechecked for this folder.

- arXiv:2610.05832 has one version (v1).
- Semantic Scholar lists one citing work, *Foresight-dependent entropy production in stochastic two-agent dynamics* (2026), which is not about tie orientations. OpenAlex shows a cited-by count of 1, and the one citing work is the same paper Semantic Scholar lists (arXiv:2610.30189, two-agent linear–quadratic dynamics, unrelated).
- Zenodo phrase searches ("priority coordination", "payoff-from-rank", "potential share", "harmonic share", the arXiv identifier) and DataCite found nothing relevant. The depositors "Zixuan He" and "Henry Chan Jung" have unrelated records.
- GitHub issue searches, the trees of the AI-result repositories and lefttosolve (no page for this paper) turned up nothing.
- The paper itself treats directed cycles only for the linear payoff (Proposition 2) and, in the supplement, for equilibria on a triangle with K = 2. Its reference [44] (Strang, Abbott and Thomas, a network Helmholtz–Hodge decomposition of tournaments) concerns cyclic competition in a different model.

## Credit

The model, Theorem 2 and the question are due to Zhihao Lin, Jianglin Lan, Anh-Tu Nguyen and Yoshinobu Kawahara. GPT-6.2 Astra (OpenAI) found the witness and the certificate φ = 16 Σᵢ sᵢ in run x008-r1 of the cross-field conjectures experiment ([run record](https://github.com/incrediblecrab/armchair-mathematics/blob/cross-field-conjectures/results/cross-field-conjectures/targets/x008-r1/e01/orchestrator.md)), on a statement that was the pipeline's extraction from the paper plus a paragraph added by a person after reading the rendered pages. Hand check H1 recomputed it, ran the controls above and found the N = 3 equality case. The Lean proof was written with Claude Opus 5.5 (Anthropic); GPT-6.2 Astra (OpenAI) drafted the proof of `rhoPot_eq_of_potential` and reviewed the faithfulness of the formal statement. Not refereed.
