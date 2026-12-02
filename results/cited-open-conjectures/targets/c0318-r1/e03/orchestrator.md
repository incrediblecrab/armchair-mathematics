{
  "action": "deepen",
  "reason": "The ear-mask certificates suggest an unrestricted upper bound: lift partitions of the ear tips to collections of triangulations that are disjoint on all chords. Dihedral symmetry makes this test small enough to start at n=9 without restricting the families being bounded.",
  "hypothesis": {
    "idea": "There is a fractional cover of all triangulations by chord-disjoint cliques, each collectively containing all n ears, with every triangulation covered to weight exactly one.",
    "why": "An intersecting family meets each clique at most once. A fixed ear star meets each clique exactly once, so summing its coverage forces the total clique weight to equal C_{n−3}. A feasible cover therefore proves the sharp unrestricted bound for that n.",
    "compute": "Start at n=9, then advance to n=10 and 11 as feasible. Generate cliques by choosing an uncovered ear tip and branching over triangulations containing its ear and sharing no chord with any current member. On covering all tips, record |K∩O| for each dihedral triangulation orbit O; deduplicate these column vectors. Solve Σ_K w_K |K∩O| = |O| for every O with w_K ≥ 0, which averages each clique over its dihedral images. Return representative chord sets and rational weights for the nonzero columns and verify the equations exactly. An infeasible cover is not a counterexample."
  }
}
