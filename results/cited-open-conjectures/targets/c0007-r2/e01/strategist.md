[
  {
    "idea": "For k=3, look for a vertex order of an Andrásfai graph that gives a counterexample at (ℓ,N)=(9,20) or (15,35).",
    "why": "On residues modulo N=3t−1, colour a pair red exactly when both clockwise gaps are at least t. A red triangle would require three gaps summing to at least 3t. The largest blue clique has only t vertices, so for t=7 or 12 it does not itself force the target path. Both N values equal the conjectured threshold.",
    "compute": "Partition the residues 0,…,N−1 by their remainder modulo 3. Enumerate all six orders of the three classes and all independent rotations and reversals of their increasing lists: fewer than 77,000 orders per instance. For each order, compute the longest blue AP by interval DP. A blue starting pair (i,j), i<j, can continue only as (j,h) with i<h<j; the reversed state (j,i) can continue only as (i,h). Fill by increasing span, with base length two, and maximize only over forward starts.",
    "progress_signal": "Save the permutation and exact maximum. At most 8 on 20 vertices or 14 on 35 is a certificate; a larger minimum rules out only the enumerated orders."
  },
  {
    "idea": "For ℓ=4 and k=2q+1, test whether blue edges across seven-vertex block boundaries can prevent one extra red-clique vertex. Try q=3,4,5.",
    "why": "The prediction is exactly N=7q+1. The target is therefore a blue graph on q blocks plus one vertex with independence number at most 2q. Disconnected blocks let independent sets combine freely; edges across a boundary can stop that without necessarily creating an AP₄.",
    "compute": "Use 49 Boolean variables: for i<j with j−i≤7, the colour depends on (i mod 7,j−i); longer edges are red. For every a<b<c<d with d−a≤7, forbid ad,bd,bc from all being blue. These are all possible blue AP₄ copies. For each SAT model compute the exact blue independence number by scanning vertices with a seven-bit mask of recent selections. If an independent set of size 2q+1 exists, add a clause requiring a blue pair in that set and solve again.",
    "progress_signal": "A 49-bit table with zero blue AP₄ copies and independence number at most 2q certifies a counterexample. Checked UNSAT eliminates this entire periodic family for that q."
  },
  {
    "idea": "Test the opposite failure: the ceiling may overestimate the Ramsey number by one at (k,ℓ)=(3,10) or (5,6).",
    "why": "In both cases the ceiling rounds a half-integer upward, and the paper has no general construction attaining the predicted lower bound. The decisive sizes for this direction are 22 and 25, one below the respective predictions of 23 and 26.",
    "compute": "Run unrestricted proof-logging SAT at those sizes. Use one colour bit per edge, require a blue edge in every k-subset, and for every sorted ℓ-subset require a red edge among consecutive vertices in its alternating-extremes traversal. Check any UNSAT proof against this directly regenerated CNF; do not impose reversal symmetry.",
    "progress_signal": "A checked UNSAT proof at 22 or 25 certifies a strict upper bound contradicting the formula. A SAT colouring at that size rules out the overestimate for that pair; a timeout says nothing."
  }
]
