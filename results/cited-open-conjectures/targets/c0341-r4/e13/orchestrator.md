{
  "action": "synth",
  "reason": "The hub caps share a rim coloring with each other, and the near-tight doubles admit cycle maps, but neither result establishes a common rim coloring across those two families. An α=56 double has only 1/11 of expected independent-set slack at the target ratio, giving a sharp test for incompatibility.",
  "hypothesis": {
    "idea": "Insert a hub cap into a facial 13-cycle of a 123-vertex α=56 double. Prioritize caps that forbid a C₁₁ map, then try the adjacent-hub caps.",
    "why": "For a double D, face F and independent rim mask S, let d_F(S)=56−max{|I|: I independent in D, I∩F=S}. In a target coloring, a uniformly chosen color class has expected size 123·5/11, so its rim law must satisfy E[d_F(S)]≤1/11. A cap forcing a larger expectation rules out the target at every scale.",
    "compute": "Tabulate d_F on all 521 masks for inequivalent rooted doubles. For each cap and twist, minimize E[d_F] by an LP on rim masks and hub membership bits, with vertex marginals 5/11 and the exact path-overlap bounds. If the minimum exceeds 1/11, extract integer dual vertex weights and verify the glued graph's maximum independent-set weight exactly by conditioning both sides on the same rim mask. Report the explicit graph, planarity, parity-cover odd girth, and 5W>11A. If the slack test passes, it is inconclusive: test the closest pairs by matching their full rim distributions."
  }
}
