{
  "action": "deepen",
  "reason": "The maximum-red-degree-17 branch at (5,6) has a forced structure that the unrestricted search did not exploit: four disjoint blue cliques, at least two of size five, anchored at a red K4.",
  "hypothesis": {
    "idea": "Decide the degree-17 branch on 25 vertices by rooting at a red K4 whose four vertices all have red degree 17. There are only four possible size profiles for the vertices blue-adjacent to exactly one root.",
    "why": "With at least 210 red edges, the total degree deficit from 17 is at most 5. At least 20 vertices therefore have degree 17, and R_ord(K4,AP6)=19 forces a red K4 among them. Its four roots send exactly 28 blue edges to the 21 outsiders. Every outsider meets at least one root in blue, or it completes a red K5. Outsiders meeting only root i form a blue clique together with i: a red pair would complete a red K5 with the other three roots. Each such class thus has size at most 4. Since just seven blue incidences remain after counting one per outsider, at least 14 outsiders belong to these classes. Their sorted sizes must be (4,4,4,4), (4,4,4,3), (4,4,4,2), or (4,4,3,3).",
    "compute": "Enumerate outsider blue-neighbour sets on the four roots, modulo root permutations, retaining exactly seven incidences per root and the four allowed profiles. For each template solve for the outsider edges and the total vertex order, imposing red degrees at most 17, 210–212 red edges, and both ordered avoidance conditions. Break ties only among vertices with identical root-neighbour sets; do not assume any class is consecutive. Verify a witness by direct subset counts. If all templates are UNSAT, certify coverage and eliminate only degree 17; degree 18 remains."
  }
}
