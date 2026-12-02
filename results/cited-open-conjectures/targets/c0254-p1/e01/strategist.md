[
  {
    "idea": "Use rigid bridge attachments to turn quasi-bisection into a weighted coloring problem on a small core H. Start with every connected spanning subgraph of the Petersen graph.",
    "why": "At each vertex v attach 3−deg_H(v) copies of K3,3 with one edge subdivided, joining v to the subdivision vertex. By Lemma 7 of the second paper, the six original vertices balance and the deleted edge's endpoints have opposite colors. The subdivision vertex therefore has one same-color neighbor already and must oppose v. Conversely, every valid core coloring extends by coloring each K3,3 minus its edge bipartitely.",
    "compute": "Enumerate the 2^15 edge subsets and 2^10 core colorings, retaining connected cores and colorings with monochromatic degree at most one. For each, the expanded graph's exact imbalance is D = Σ_v (deg_H(v)−2)s(v), with black sign +1 and white sign −1. For cores attaining minimum |D|=2, repeat after subdividing one retained edge before attaching the copies.",
    "progress_signal": "A core with minimum |D|=2 obstructs only a bisection. A core edge list and an exhaustive weighted histogram missing −2, 0 and 2 would certify a counterexample without enumerating the expanded graph."
  },
  {
    "idea": "Interlace odd leaf circuits across distant branches of a cubic tree, so their unavoidable monochromatic edges cannot be repaired independently.",
    "why": "Theorem 1.4 handles at most two odd circuits. With three or more, every odd circuit still forces a monochromatic edge, and each endpoint of that edge must oppose its tree neighbor. Interlacing makes different circuits constrain the same branches. The displayed decomposition alone does not rule out a better one.",
    "compute": "Use k=3,5,7 and a plane cubic tree with 5k leaves, testing both a caterpillar and a tree grown by repeatedly splitting a shallowest leaf. Split the leaf order into five consecutive groups of k. Independently permute each group and join the j-th leaf of each group into a pentagon for every j. Test 128 seeded layouts per shape and k. In SAT, forbid both monochromatic assignments to every triple u,v,w with u,w distinct neighbors of v; impose n/2−1 ≤ |B| ≤ n/2+1.",
    "progress_signal": "First distinguish layouts with no exact bisection from those with no quasi-bisection. Only the latter count: save the edge list and a checked UNSAT proof for the full size window, with no prescribed leaf colors or defect locations."
  },
  {
    "idea": "Couple five punctured Petersen graphs through the edges of K5 and test whether their local imbalances can cancel.",
    "why": "Delete two disjoint edges in each Petersen copy, leaving four ports. In any balanced valid coloring of a copy, at least one deleted edge must have same-colored endpoints with one endpoint already incident to a monochromatic edge. Otherwise both edges could be restored, giving a Petersen bisection. This is a concrete boundary constraint to test across a bridgeless network.",
    "compute": "At each K5 vertex assign the four ports bijectively to its incident edges, then join the assigned ports. Enumerate all 2^10 colorings per block type, recording signed imbalance and each port's color and internal monochromatic degree. Test 256 seeded choices of deleted edge pairs and port assignments. Join rows across a same-color link only when both ports have internal monochromatic degree zero; sum the five imbalances, including rows from unbalanced blocks.",
    "progress_signal": "Incompatibility of five balanced rows is only an intermediate signal: opposite block imbalances may cancel. A wiring and recomputable joined table whose total support avoids {−2,0,2} would be an exact 50-vertex counterexample."
  }
]
