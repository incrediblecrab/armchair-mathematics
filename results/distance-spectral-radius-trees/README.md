# Already proved: Zixuan He's theorem that the complete Δ-ary tree minimises the distance spectral radius, checked in Lean

**The theorem is Zixuan He's.** Zixuan He's Zenodo preprint "Greedy breadth-first trees minimise distance spectral radii" (December 5, 2026, https://doi.org/10.5281/zenodo.24871086) proves in its Theorem 1 that, for n ≥ 3 and 2 ≤ Δ ≤ n − 1, the complete Δ-ary tree is the unique minimiser, up to isomorphism, of the distance spectral radius among n-vertex trees with maximum degree at most Δ, and that it has maximum degree exactly Δ; He notes this settles Conjecture 4.2 of Stevanović and Ilić. The theorem and its proof are Zixuan He's, and the inverse formula for the distance matrix of a tree that the proof uses is due to R. L. Graham and L. Lovász. This folder adds only a Lean 4 / Mathlib check of Theorem 1 (`HeTree.he_theorem1`), compiled with the standard axioms only. The preprint's Theorem 2 is checked too (`HeTree.he_theorem2`, below); its Theorem 3 is not checked here.

**The conjecture.** D. Stevanović and A. Ilić, *Distance spectral radius of trees with fixed maximum degree*, Electronic Journal of Linear Algebra 20 (2010) 168–179, Conjecture 4.2, as cited by Yifei Li and Zia Ullah Khan, *Minimum Distance Spectral Radius of Tree with Given Maximum Degree*, [arXiv:2610.34114v1](https://arxiv.org/abs/2610.34114v1) (math.CO, October 25, 2026), who prove it for Δ ≥ 3 and 2Δ + 1 ≤ n ≤ Δ² + 1. He's preprint is not peer reviewed; the Lean check below covers the proof of Theorem 1 in full.

**How we came to it.** The conjecture, as cited by Li and Khan, was target c0335 of the [cited-open-conjectures sweep](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures); its GPT-6.2 Astra runs ended with claimed proofs on December 2 and 3, 2026, which were never checked by hand, and no priority is claimed for them. The prior-work check before any hand check found He's preprint, and we formalised his proof instead of ours.

**In plain words.** In a tree, the distance between two vertices is the number of edges on the path joining them, and the distance matrix lists all these distances. Its largest eigenvalue, the distance spectral radius, is small when the tree is compact. If no vertex may have more than Δ neighbours, the most compact tree one can build is the complete Δ-ary tree: the root gets Δ children, every other vertex Δ − 1 children, and the levels are filled one after another from left to right. Stevanović and Ilić conjectured in 2010 that this tree has the smallest distance spectral radius; He proved it, and that it is the only tree that does. Here his proof is written out in Lean, a proof checker, which accepts it.

## The statement

Read from the rendered pages.

- He, page 4: "**Theorem 1.** *For n ≥ 3 and 2 ≤ Δ ≤ n − 1, the complete Δ-ary tree is the unique minimiser of ρ(D), up to isomorphism, among n-vertex trees with maximum degree at most Δ. The minimiser has maximum degree exactly Δ. For n = 2 and Δ = 1 the only tree is a single edge.*" The last sentence is not checked in Lean.
- He, page 5: "The cap minimiser belongs to the exact-Δ subclass and stays unique upon restriction to it. Theorem 1 therefore proves Conjecture 4.2 in its exact-degree class, with uniqueness up to isomorphism."
- He, page 1: "Stevanović and Ilić ask in Conjecture 4.2, Section 4, p. 178 whether the complete Δ-ary tree minimises ρ(D) among trees of order n and maximum degree exactly Δ [1]. The nontrivial range is 3 ≤ Δ ≤ n − 2. Their construction, defined on p. 177 and illustrated in Fig. 4.1, gives the root Δ child slots and each nonroot vertex Δ − 1 slots. The slots are filled in breadth-first order, consecutively by parent, until there are n vertices." Also page 1: D(T) = (d_T(a, b)), "where d_T is shortest-path distance", and "ρ denotes its largest eigenvalue, which is also its spectral radius by Perron–Frobenius."
- Li and Khan, page 2: "In their paper, a complete Δ-ary tree is defined as: Start with the root having Δ children. Every vertex different from the root, which is not in one of the last two levels, has exactly Δ − 1 children. While in the last level all nodes need not exist, those that do fill the level consecutively (see Figure 1). Thus, at most one vertex on the level before the last has its degree different from Δ and 1. They conjectured that a complete Δ-ary tree has the minimum distance spectral radius among trees on n vertices with fixed maximum degree Δ." Figure 1: "The complete 3 − ary tree of order 19." Page 1: "The distance spectral radius of G, denoted by ρ(G), is the largest eigenvalue of D(G), which is simple and positive."

The conjecture asks about trees of maximum degree exactly Δ. Theorem 1 is stated for maximum degree at most Δ and adds uniqueness; since the complete Δ-ary tree has maximum degree exactly Δ, the exact-degree conjecture follows from it at once. In Lean this consequence is the conjunction of the three parts of `he_theorem1`, not a separate theorem.

## He's proof, in outline

This is He's argument (Sections 2 and 3 of the preprint), summarised; nothing in it is ours.

1. **The inverse.** With L the Laplacian and τ_a = 2 − deg a, Graham and Lovász's formula gives Q = D⁻¹ = −L/2 + ττᵀ/(2(n − 1)). D has one positive eigenvalue, so 1/ρ(D) = max over y ≠ 0 of yᵀQy/yᵀy (equation (3)).
2. **Rooting.** Root a minimiser at a vertex minimising the potential P(b) = Σ_a d(b, a)x_a, x the positive Perron vector. Then x is nondecreasing along paths away from the root (equation (4)).
3. **Swaps.** Exchanging two child branches changes the Laplacian form by 2(x_u − x_v)(x_p − x_q) (equation (5)); at a minimiser this forces x_u ≤ x_v ⇒ x_p ≤ x_q (equation (6)), which gives a breadth-first listing of the vertices nondecreasing in x.
4. **Moves.** If x_u ≤ x_v, moving a child branch of v to u and shifting x on it by −(x_v − x_u) keeps yᵀQ′y = xᵀQx (equation (7)) and does not increase the norm, so ρ strictly decreases, also in the tie case (equation (8)).
5. **Conclusion.** In the listing, every vertex before the last parent must have degree Δ, or a move would lower ρ; this forces the complete Δ-ary tree.

## Theorem 2

**Theorem 2.** Zixuan He's Theorem 2 states that, for every degree multiset realised by a tree on n ≥ 2 vertices, the greedy breadth-first tree is the unique minimiser, up to isomorphism, of the distance spectral radius among trees with that multiset; this settles M. Goubko's Conjecture 1 (arXiv:1507.01733v2), and adds uniqueness, which the conjecture did not ask for. The theorem and its proof are He's, and the conjecture and the greedy (BFS) tree construction are Goubko's. `HeTree.he_theorem2` checks it in Lean 4 / Mathlib with the standard axioms only; the Lean was written by Claude Opus 5.5. Goubko's Conjecture 2, on the terminal distance matrix, corresponds to He's Theorem 3, which is not checked in Lean here.

- He, page 5: "**Theorem 2.** *For every realisable degree multiset of a tree on n ≥ 2 vertices, the greedy breadth-first tree is the unique minimiser of the all-vertex distance spectral radius among trees with that multiset, up to isomorphism.*"
- He, page 1, the greedy tree: "one starts with a root of largest degree and processes the vertices in queue order. A vertex receives its children as a consecutive block, assigned the largest remaining degrees in weakly decreasing order. The block length is the vertex's degree at the root and one less than its degree elsewhere."

**The formal statement** (`HeTree/Theorem2.lean`):

```lean
theorem he_theorem2 (n : ℕ) (hn : 2 ≤ n) (d : ℕ → ℕ) (hd : ∀ i j, i ≤ j → j < n → d j ≤ d i)
    (hreal : ∃ T₀ : SimpleGraph (Fin n), T₀.IsTree ∧ degMS T₀ = (Multiset.range n).map d) :
    (greedyTree n d).IsTree ∧ degMS (greedyTree n d) = (Multiset.range n).map d ∧
    ∀ T : SimpleGraph (Fin n), T.IsTree → degMS T = (Multiset.range n).map d →
      ∀ r r₀ : ℝ, IsDistSpectralRadius T r → IsDistSpectralRadius (greedyTree n d) r₀ →
        r₀ ≤ r ∧ (r = r₀ → Nonempty (T ≃g greedyTree n d))
```

`he_theorem2'` is the same with the number `specRadius`. How it reads the paper:

- **Degree multiset.** `degMS T` is the multiset of `(T.neighborSet v).ncard` over the vertices. The prescribed multiset is given as a weakly decreasing listing d 0 ≥ … ≥ d (n − 1) (`hd`), and the class is the trees with `degMS T = {d 0, …, d (n − 1)}`; every finite multiset has such a listing. "Realisable" is `hreal`: some tree on `Fin n` has that multiset.
- **The greedy tree.** `greedyTree n d` on `Fin n` in queue labels: vertex 0 is the root, vertex k has d 0 child slots if k = 0 and d k − 1 otherwise, the first i vertices have `gC d i` slots in total, and vertex j ≥ 1 is joined to `gPar n d j`, the number of i < n with `gC d (i + 1) < j`, that is, the first vertex whose consecutive block of slots contains slot j. That it is a tree with the prescribed multiset is proved, not assumed.
- **Spectral radius.** `dm`, `IsDistSpectralRadius` and `specRadius` are the definitions used for Theorem 1, unchanged.

**The proof** follows He's. New against Theorem 1: the move of h = |Z| branches at once (`MultiMove.lean`; its tie case is settled inside Q, as for `move_lt`), the degree exchange in `minimiser_iso2` (if u is listed before v and deg u < deg v, move deg v − deg u children of v to u, which permutes the degrees by the transposition of u and v), `deg_eq_of_antitone` and `parent_pos`. The rest reuses the modules for Theorem 1.

**Checks.** On GitHub Actions (December 11, 2026), the new material, with copies of the declarations it uses from the modules for Theorem 1, concatenated as one file compiled in the repository's Lean sandbox (Lean and Mathlib v4.36.0, run 48823013085, exit 0), with `'HeTree.he_theorem2' depends on axioms: [propext, Classical.choice, Quot.sound]` and the same for `he_theorem2'`. Two planted defects in the greedy tree each failed, as they should: `<` replaced by `≤` in `gPar` (run 48823484055, exit 1), and the root given d 0 − 1 slots in `gC` (run 48823976163, exit 1); both altered trees leave a vertex isolated for d = (2, 1, 1). In the package the material is split into the modules `MultiMove` and `Theorem2`, importing the modules for Theorem 1; that form passed the package's Lake build in `lean.yml` on its branch (run 48827709746), with `he_theorem2` and `he_theorem2'` on the same three axioms. `HeTree/Audit.lean` now also lists `he_theorem2` and `he_theorem2'`.

**Numerical check.** Supporting evidence, not part of the proof: over all trees with 2 ≤ n ≤ 17 (exhaustively), in every degree class the greedy tree was the unique minimiser of the distance spectral radius (runs 48817933878, 48822070210, 48822070198 and 48822070218, no failure).

## Lean

`lean/` is a Lake project, package `he_tree`, on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). **It is full** for Theorems 1 and 2. No proof uses `native_decide` or `bv_decide`, and nothing in it is assumed.

**The formal statement** (`HeTree/Theorem1.lean`):

```lean
theorem he_theorem1 (n Δ : ℕ) (hn : 3 ≤ n) (hΔ : 2 ≤ Δ) (hΔn : Δ ≤ n - 1) :
    (completeTree n Δ).IsTree ∧ (∀ v, ((completeTree n Δ).neighborSet v).ncard ≤ Δ) ∧
    (∃ v, ((completeTree n Δ).neighborSet v).ncard = Δ) ∧
    ∀ T : SimpleGraph (Fin n), T.IsTree → (∀ v, (T.neighborSet v).ncard ≤ Δ) →
      ∀ r r₀ : ℝ, IsDistSpectralRadius T r → IsDistSpectralRadius (completeTree n Δ) r₀ →
        r₀ ≤ r ∧ (r = r₀ → Nonempty (T ≃g completeTree n Δ))
```

`he_theorem1'` is the same with the number `specRadius G := sSup {μ | IsEigenvalue (dm G) μ}`: `specRadius (completeTree n Δ) ≤ specRadius T`, with equality only if `T ≃g completeTree n Δ`. `Referee.he_theorem1_anyV` (`HeTree/Referee.lean`) states it for a tree on any finite vertex type `V`, with n = |V|.

How the statement reads the paper (each a faithfulness claim a referee should check):

- **Trees.** `SimpleGraph (Fin n)` with Mathlib's `IsTree`. `he_theorem1_anyV` transports the theorem to a tree on any finite vertex set, so stating it on `Fin n` loses nothing.
- **Distance matrix.** `dm G a b = G.dist a b`, Mathlib's graph distance, as a real number.
- **Distance spectral radius.** `IsEigenvalue A μ := ∃ v ≠ 0, A *ᵥ v = μ • v` over the reals, and `IsDistSpectralRadius G r := IsGreatest {μ | IsEigenvalue (dm G) μ} r`, the largest eigenvalue, as in both papers (the matrix is real symmetric, so real eigenvalues are all of them). `Referee.isEigenvalue_iff` shows that `IsEigenvalue` is Mathlib's `Module.End.HasEigenvalue`. The predicate is never vacuous on trees with at least two vertices (`exists_isDistSpectralRadius`). No Mathlib spectral theory is used; that the largest eigenvalue is the unique positive one is proved (`pos_eigenvalue_le`, `isDistSpectralRadius_of_pos`).
- **Maximum degree at most Δ.** `∀ v, (T.neighborSet v).ncard ≤ Δ`; `degree_eq_ncard` shows that this is Mathlib's `T.degree v`.
- **The complete Δ-ary tree.** `completeTree n Δ` on `Fin n` in breadth-first labels: vertex 0 is the root and the parent of j ≥ 1 is (j − 2)/(Δ − 1), with natural-number subtraction and division. In these labels the root has children 1, …, Δ, and vertex i ≥ 1 has children Δ + (i − 1)(Δ − 1) + 1, …, Δ + i(Δ − 1); for a child j of i ≥ 1 this gives i(Δ − 1) ≤ j − 2 ≤ i(Δ − 1) + Δ − 2, so the quotient is i, and for 1 ≤ j ≤ Δ it is 0. This is He's "root Δ child slots, each nonroot vertex Δ − 1 slots, filled in breadth-first order, consecutively by parent". `Referee.fig1` evaluates the formula in Lean at n = 19, Δ = 3, giving parents 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8 for j = 1, …, 18 (its entry for j = 0 is the formula at the root, which has no parent): level sizes 1, 3, 6, 9 and the six vertices of level 2 with 2, 2, 2, 2, 1 and 0 children, as in Figure 1 of Li and Khan.
- **Unique minimiser up to isomorphism.** `r₀ ≤ r` for every tree of the class, and `r = r₀ → Nonempty (T ≃g completeTree n Δ)`. "Maximum degree exactly Δ" is the third part (`completeTree_degree_root`: the root has degree Δ).

**Where the Lean proof takes another route than the paper.**

- Equation (3) is proved from the exact identity |y|² − ρ yᵀQy = (ρ/2) zᵀLz + |z|², with z = y − (τ·y/τ·x) x (`key_identity`), instead of an inertia count; its equality case (`recip_rayleigh_eq`) comes from the same identity.
- In the tie case x_u = x_v of the move, instead of comparing row u of D′x and Dx (equation (8)), Lean shows that the u-coordinate of Q′x − x/ρ is −(Σ_branch x)/ρ ≠ 0 and applies the equality case of (3) in the new tree (`move_lt`). The tie case of the swap is settled the same way, inside Q, with the paper's u-entry of (Q′ − Q)x (`swap_strict`).
- The existence of a positive eigenpair (Perron–Frobenius, textbook and not He's content) is proved from scratch by maximising the quadratic form on a compact set (`perron_exists`).
- Theorem 1 uses only the single-branch move (h = 1, `move_lt`); the move of h branches at once, used by Theorem 2, is in `MultiMove.lean`.

**The theorems.**

| Module | Theorem | What it proves |
|---|---|---|
| `Basic.lean` | `graham_lovasz`, `graham_lovasz_inv` | Q · D = 1 and D⁻¹ = Q for a tree (He's equation (2), Graham and Lovász's formula), from LD = τ1ᵀ − 2I and Dτ = (n − 1)1 |
| | `key_identity`, `recip_rayleigh`, `recip_rayleigh_eq` | equation (3): ρ · yᵀQy ≤ yᵀy for every y, with equality only on the line through the eigenvector |
| | `pos_eigenvalue_le`, `isDistSpectralRadius_of_pos` | D has at most one positive eigenvalue, and it is the largest |
| | `perron_exists` | a symmetric matrix with nonnegative entries, positive off the diagonal, and at least two indices has a positive eigenvalue with a positive eigenvector |
| | `potential_step`, `rooted_mono`, `branch_ge` | equation (4), and x nondecreasing along rooted paths at a potential-minimising root |
| `Move.lean` | `branch_tau` | equation (1): τ sums to 1 over a branch |
| | `exists_isDistSpectralRadius` | every tree on at least two vertices has a distance spectral radius |
| | `move_lt`, `move_strict` | equations (7) and (8): moving a child branch of v to u with x_u ≤ x_v strictly lowers ρ, tie case included |
| `Swap.lean` | `swap_form`, `swap_strict` | equation (5), and the strict comparison behind (6), tie case included |
| `Order.lean` | `bfs_order` | from the rooted-edge inequality and (6), a breadth-first listing nondecreasing in x |
| `CompleteTree.lean` | `completeTree_isTree`, `completeTree_degree_le`, `completeTree_degree_root` | the complete Δ-ary tree is a tree, every degree is at most Δ, and the root has degree Δ |
| `Iso.lean` | `iso_of_order` | a tree with such a listing and saturated vertices before the last parent is isomorphic to `completeTree n Δ` (the last step of the proof of Theorem 1) |
| `Theorem1.lean` | `iso_specRadius`, `degree_eq_ncard` | the spectral radius is invariant under isomorphism; `degree` is the size of the neighbour set |
| | `minimiser_iso` | every minimiser in the class is isomorphic to the complete Δ-ary tree |
| | `he_theorem1`, `specRadius_spec`, `he_theorem1'` | Theorem 1, with the predicate and with the number |
| `Referee.lean` | `fig1`, `isEigenvalue_iff`, `he_theorem1_anyV` | the statement review's checks, above |
| `MultiMove.lean` | `mm_isTree`, `mm_form`, `mm_strict` | the move of h child branches of v to u at once gives a tree, keeps the Laplacian form of the shifted vector (equation (7)) and strictly lowers ρ when x_u ≤ x_v |
| `Theorem2.lean` | `deg_eq_of_antitone`, `parent_pos`, `minimiser_iso2` | two weakly decreasing listings of one multiset agree; the parent position in the greedy tree from cumulative block lengths; a minimiser of a degree class is isomorphic to `greedyTree n d` |
| | `he_theorem2`, `he_theorem2'` | Theorem 2, with the predicate and with the number |

**Audit.** `HeTree/Audit.lean` fails the build on `sorryAx` or on any axiom other than the standard three. Its output on GitHub Actions (December 10, 2026), compiling the nine modules `Basic`, `Move`, `Swap`, `Order`, `CompleteTree`, `Iso`, `Theorem1`, `Referee` and `Audit` concatenated in import order as one file, each in its own section, in the repository's Lean sandbox (Lean and Mathlib v4.36.0, run 48668716743, exit 0):

```
HeTree.graham_lovasz depends on: [propext, Classical.choice, Quot.sound]
HeTree.graham_lovasz_inv depends on: [propext, Classical.choice, Quot.sound]
HeTree.branch_tau depends on: [propext, Classical.choice, Quot.sound]
HeTree.key_identity depends on: [propext, Classical.choice, Quot.sound]
HeTree.recip_rayleigh depends on: [propext, Classical.choice, Quot.sound]
HeTree.recip_rayleigh_eq depends on: [propext, Classical.choice, Quot.sound]
HeTree.pos_eigenvalue_le depends on: [propext, Classical.choice, Quot.sound]
HeTree.isDistSpectralRadius_of_pos depends on: [propext, Classical.choice, Quot.sound]
HeTree.perron_exists depends on: [propext, Classical.choice, Quot.sound]
HeTree.exists_isDistSpectralRadius depends on: [propext, Classical.choice, Quot.sound]
HeTree.potential_step depends on: [propext, Classical.choice, Quot.sound]
HeTree.rooted_mono depends on: [propext, Classical.choice, Quot.sound]
HeTree.branch_ge depends on: [propext, Classical.choice, Quot.sound]
HeTree.swap_form depends on: [propext, Classical.choice, Quot.sound]
HeTree.swap_strict depends on: [propext, Classical.choice, Quot.sound]
HeTree.move_lt depends on: [propext, Classical.choice, Quot.sound]
HeTree.move_strict depends on: [propext, Classical.choice, Quot.sound]
HeTree.bfs_order depends on: [propext, Classical.choice, Quot.sound]
HeTree.completeTree_isTree depends on: [propext, Classical.choice, Quot.sound]
HeTree.completeTree_degree_le depends on: [propext, Classical.choice, Quot.sound]
HeTree.completeTree_degree_root depends on: [propext, Classical.choice, Quot.sound]
HeTree.iso_of_order depends on: [propext, Classical.choice, Quot.sound]
HeTree.iso_specRadius depends on: [propext, Classical.choice, Quot.sound]
HeTree.degree_eq_ncard depends on: [propext, Classical.choice, Quot.sound]
HeTree.minimiser_iso depends on: [propext, Classical.choice, Quot.sound]
HeTree.he_theorem1 depends on: [propext, Classical.choice, Quot.sound]
HeTree.specRadius_spec depends on: [propext, Classical.choice, Quot.sound]
HeTree.he_theorem1' depends on: [propext, Classical.choice, Quot.sound]
HeTree.Referee.fig1 depends on: []
HeTree.Referee.isEigenvalue_iff depends on: [propext, Classical.choice, Quot.sound]
HeTree.Referee.he_theorem1_anyV depends on: [propext, Classical.choice, Quot.sound]
[exit 0]
```

The package's own Lake build in `lean.yml` passed on its branch (run 48679467664) and on main after the merge (run 48690578347), with the same audit lines. Earlier, the same proofs passed as one file (run 48663906057, exit 0, with `'HeTree.he_theorem1' depends on axioms: [propext, Classical.choice, Quot.sound]`), and with the statement review's checks appended (run 48666778993, exit 0).

**Planted defect.** A copy of the same file with the complete tree altered, the parent of j set to (j − 1)/(Δ − 1) in `completeTree`, `completeTree_adj`, `ctPar` and `ct_par_lt`, was compiled in the same sandbox and failed, as it should (run 48668721445, exit 1). In that tree the root has Δ − 1 children, and it was not isomorphic to the complete Δ-ary tree in 6,845 of 7,021 pairs (n, Δ) in the statement review's computation below, so the altered statement is false: the true complete tree, a tree of the class, has a strictly smaller spectral radius by He's uniqueness. Lean rejects steps of `ct_nbr`, `completeTree_degree_root` (the root no longer has Δ neighbours) and `iso_of_order`, and, as an artefact of the substitution (a helper line of its proof still reads j − 2), `ct_par_lt`. The audit then reports `sorryAx` for `completeTree_isTree`, `completeTree_degree_le`, `completeTree_degree_root`, `iso_of_order`, `minimiser_iso`, `he_theorem1`, `he_theorem1'` and `Referee.he_theorem1_anyV`; the 23 other audited theorems keep the three standard axioms (`Referee.fig1` uses none). Earlier planted defects on the single file were rejected as well: τ_a = 1 − deg a in place of 2 − deg a (run 48663906489, exit 1) and the same altered parent formula substituted throughout (run 48663905778, exit 1).

## Numerical checks

Supporting evidence, not part of the proof; the scripts ran on GitHub Actions and are not in the repository. Over all trees with 3 ≤ n ≤ 12 and all 2 ≤ Δ ≤ n − 1, `completeTree` in the labelling above is the unique minimiser and has maximum degree Δ, and every tree satisfies LD = τ1ᵀ − 2I, Dτ = (n − 1)1 and DQ = I and has one positive distance eigenvalue (run 48656438053, no failure). On 198 trees with 4 ≤ n ≤ 10, 1,909 strict and 358 tied moves, 255 strict and 16 tied swaps, and 1,605 rooted-edge and branch-sum instances behaved as the lemmas say (run 48656438094, no failure). The statement review compared the Lean parent formula with a slot-queue construction for 44,551 pairs (n, Δ) with n ≤ 300, with the literal adjacency predicate for n ≤ 70, and with the level-wise definition of Li and Khan up to isomorphism for n ≤ 120, reproduced Figure 1, and found the Lean tree the unique minimiser for n ≤ 11 (run 48666604520, no failure); with the parent formula changed to (j − 1)/(Δ − 1), the labelled trees differed in every pair, and the tree was not isomorphic to the level-wise one in 6,845 of 7,021 pairs.

## What is not claimed

- **Not our theorem.** The theorem and its proof are Zixuan He's; the Lean check is the only contribution here. The Lean proof follows his argument, with the different routes listed above.
- **Not Theorem 3** of He's preprint (Goubko's Conjecture 2, on the terminal distance matrix). Theorem 2 is checked (above), but not a form of it quantified over `Multiset ℕ` directly: the class is given by a weakly decreasing listing of the degrees.
- **Not the sentence on n = 2** in Theorem 1, which is trivial and outside the statement checked.
- **Not refereed.** He's preprint is not peer reviewed. The formal statement was reviewed by one independent reviewer, and the proof is checked by Lean.

## Prior work checked (December 10, 2026)

- arXiv lists only v1 of 2610.34114 (October 25, 2026). Earlier partial results: Li and Khan cite Wei for ⌈n/2⌉ ≤ Δ ≤ n − 1 (He cites Luo and Zhou's 2015 Theorem 2.4 for the same range), and prove Δ ≥ 3, 2Δ + 1 ≤ n ≤ Δ² + 1 themselves.
- He's preprint was found by a DataCite search on the conjecture's key words; it cites arXiv:2610.34114v1 as its reference [3]. A second record of his ([doi:10.5281/zenodo.24958901](https://doi.org/10.5281/zenodo.24958901), December 8, 2026) concerns a different question.
- GitHub issue and pull request searches for the arXiv identifier and the conjecture's name; code searches in the-omega-institute/trureturing, 1337isnot1337/solved-conjectures, lefttosolve2/open-math-agents, Javiops/conjeturas-resultados, mxym/math and beatarxiv/beatarxiv; lefttosolve.com; the Nullius Labs results log; and the repository names of the lean4human organisation: none has a proof or a Lean formalisation of the conjecture.
- The Semantic Scholar list of works citing Stevanović and Ilić was read only for its 14 newest titles, and OpenAlex and the citers of Li and Khan were not searched (rate limits), so a further record cannot be excluded.

## Credit

Conjecture 4.2 and the complete Δ-ary tree are due to D. Stevanović and A. Ilić; the citation and Figure 1 used here are from Yifei Li and Zia Ullah Khan. Theorem 1 and its proof are due to Zixuan He. The inverse formula for the distance matrix of a tree is due to R. L. Graham and L. Lovász. The Lean formalisation of He's proof was written by Claude Fable 5.2 (Anthropic), with parallel workers on its parts. The prior-work check that found He's preprint, and a hand reading of his proof of Theorem 1, were done before it by Claude Fable 5.2 (Anthropic). The formal statement was reviewed by an independent Claude Fable 5.2 (Anthropic), who wrote `HeTree/Referee.lean`. The sweep runs that first targeted the conjecture used GPT-6.2 Astra (OpenAI). The folder was assembled with Claude Opus 5.5 (Anthropic). Theorem 2 and its proof are due to Zixuan He; Conjecture 1 and the greedy breadth-first tree construction are due to M. Goubko. The Lean check of Theorem 2 was written by Claude Opus 5.5 (Anthropic). Statement review of Theorem 2 by Claude Opus 5.5 (Anthropic) (December 11, 2026). Not refereed.
