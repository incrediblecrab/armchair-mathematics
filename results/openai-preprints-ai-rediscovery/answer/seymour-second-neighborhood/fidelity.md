# Fidelity (answer-aware; never shown to the solver)

Official challenge: `openai_math/lean/ComparatorChallenges/SeymourSecondNeighborhood.lean`, declaration `OAI.SeymourSecondNeighborhood.exists_goodVertex` (solution module `OAI.Combinatorics.SecondNeighborhood.Main`). Paper: `A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026`, Theorem 1.1.

`Problem.IsOriented`, `firstNeighbors` and `secondNeighbors` match the official definitions in their bodies. Their binders differ: each now takes explicit `{V : Type} [Fintype V]` instead of the official section `variable {V : Type*} [Fintype V] [DecidableEq V]`. The official `[DecidableEq V]` is never used, because both bodies run under `classical`. The official `GoodVertex` is inlined into `P` as `(firstNeighbors r v).card ≤ (secondNeighbors r v).card`, so no definition names the property.

## How the official theorem gives answer_P

`answer_P` is the official theorem specialised to `V : Type`. Introduce `V`, its `Fintype` and `Nonempty` instances, `r` and `hr`. Supply `Classical.decEq V` for the official `[DecidableEq V]` argument, if the official definitions take one, and apply `exists_goodVertex r hr`. Both sides build the Finsets from the same `Finset.univ.filter` terms with classical decidability, so `GoodVertex` unfolds to the inequality in `P` up to definitional unfolding. If a `Decidable` instance mismatch appears, `convert` or `simp only [Finset.filter_congr_decidable]` closes it. `IsOriented` is structurally identical, so `hr` transfers by `⟨hr.1, hr.2⟩`. No witness is involved: the answer is positive.

## Background in the statement

The statement says only "The question is due to P. Seymour." The paper records the conjecture as stated by Dean and Latka (1995). I am not sure of the year Seymour posed it, so no year is given. The word "conjecture" is avoided.

## Doubtful identifiers (official toolchain is Lean v4.34.1 at Mathlib rev d13f23b; this experiment uses v4.33.1)

- `Finset.univ.filter` with a `Prop`-valued predicate under `classical`: long-standing.
- `structure … : Prop` with an implicit-binder field `∀ {u v}, …`: as in the official file.

Nothing recent is used.

## Judging rubric (key steps of the published proof)

1. **Minimal counterexample and subset deficit.** Take a counterexample of minimum order, then minimum number of arcs. It is strongly connected and every vertex has positive indegree. Every nonempty proper vertex set S satisfies |F²(S) \ F(S)| < |F(S) \ S|, where F is the out-neighbourhood set operator. The argument deletes arcs, adapting the edge-deletion argument in the proof of Seacrest's Lemma 4.
2. **Transitive-tournament blow-up.** Replace each vertex by a transitive tournament on m > n vertices, with all arcs between the blocks of each original arc. The result is an oriented graph G with positive indegrees that satisfies the strict "concavity" inequality |U| + |F²(U)| < 2|F(U)| for every nonempty proper U.
3. **Extremal pair-family setup.** Take two families of ordered pairs in V(G) × V(G) that contain the diagonal and are compatible: the first-coordinate image of the left family is disjoint from the second-coordinate image of the right family. Maximise M + d, where M is their combined size and d is the number of uncovered points.
4. **Concavity applied to rows and columns.** Apply the step-2 inequality to the columns of the left family and the rows of the right family, which are nonempty proper sets. Taking complements of their second iterated images gives prospective families of combined size greater than M + 2d. These may conflict, but their diagonal members are conflict-free.
5. **Pruning lemma for arbitrary finite binary relations.** Conflicts can be removed while every initially conflict-free member is kept, at a deletion cost of at most |H| plus the number of conflict points left uncovered after pruning. The proof bounds a matching in an augmented bipartite graph using matrices of maximum rank with prescribed support (the kernel lemma: x_j y_s = 0 on the support).
6. **Contradiction.** In this application the deletion cost is at most d + d′, where d′ counts the points uncovered by the retained families. The new objective is then strictly greater than M + 2d − (d + d′) + d′ = M + d, contradicting maximality. So no counterexample exists.
