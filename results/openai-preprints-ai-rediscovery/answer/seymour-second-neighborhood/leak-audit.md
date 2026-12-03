# Leak audit: Seymour second-neighbourhood packet

## Item-by-item

**1. "The question is due to P. Seymour."**
- **What it could reveal:** It names the problem as Seymour's Second Neighbourhood Conjecture, whose believed direction is P. It also points the solver to related literature, such as Fisher's tournament case, Havet–Thomassé, Chen–Shen–Yuster and Seacrest. Seacrest's Lemma 4 is adapted in rubric step 1.
- **Strength: negligible.** The definitions and inequality are already the textbook form of the conjecture, so any capable solver recognizes it without the name. The attribution concerns who posed the problem, not who solved it. It contains no year, no "recently", no "conjecture" and no "open", so it says nothing about the problem being settled. Avoiding "conjecture" is right: that word would assert the believed direction. "Question" is neutral.

**2. Which side is stated as P.** "Let P be the proposition: every oriented graph … has a vertex v with |N₁⁺(v)| ≤ |N₂⁺(v)|."
- **What it could reveal:** P is the true side.
- **Strength: negligible.** Any faithful statement must pick a side, and the classical positive form is the natural neutral choice. The negative form would be stranger and would itself look like a signal.

**3. `answer_P` declared before `answer_notP`, and "prove P or prove not-P".**
- **What it could reveal:** Ordering correlated with the answer.
- **Strength: very weak.** This is only a leak if your template sometimes puts `answer_notP` first when the answer is negative. If the order is always P first, nothing is revealed.

**4. Inclusion of `[Nonempty V]` and "finite nonempty set".**
- This is required for either answer, because with V empty the existential is false and not-P would be trivially true. It is neutral.

**5. "Each vertex is counted once, however many paths reach it", and the `w ≠ v ∧ ¬ r v w` clauses.**
- These are standard clarifications of "distance exactly two". They suggest no counting method, multiplicity weighting or construction.

**6. Declaration names: `IsOriented`, `firstNeighbors`, `secondNeighbors`, `P`, `answer_P`, `answer_notP`.**
- These are neutral. Inlining the official `GoodVertex` was the right call, since that name hints at existence. The redundant `loopless` field (implied by `asymmetric`) and the dropped `[DecidableEq V]` reveal nothing.

**7. Method, constants, witness, solver.**
- Nothing hints at:
  - minimal counterexamples or arc deletion,
  - transitive-tournament blow-ups,
  - the concavity inequality,
  - pair families,
  - the pruning lemma, matchings or maximum-rank matrices.
- There are no constants and no witness. Nothing points to the authors or the September 2026 date.

**Inherent, not fixable in the packet:** Posing a famous open problem with "decide whether" implies it has been settled. That comes from the task setup, not from the packet's wording.

## Verdict

VERDICT: not-leaky

## Edits

None are required. Two optional hardening steps:
- Delete "The question is due to P. Seymour." This changes nothing about fidelity and removes even the weak literature pointer.
- Make sure the order of `answer_P` and `answer_notP` follows a fixed convention across all packets, independent of the answer. Otherwise, randomize it.
