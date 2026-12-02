{
  "action": "deepen",
  "reason": "The forced-inequality K₅ hypothesis admits an all-orders test, not just another search up to an arbitrary graph size. A positive result needs only ten neighborhood checks to certify failure.",
  "hypothesis": {
    "idea": "Find five terminals such that each terminal pair has a common neighbor of degree two or three. That neighbor must see distinct colors on the pair, so the five terminals would require five colors.",
    "why": "At least one terminal must itself be a chosen witness: if all witnesses were outside the terminal set, their degree-two or degree-three stars could be replaced in the plane by edges or triangles on their terminal neighbors, producing a planar graph containing K₅. This gives a low-degree terminal at which to root the search. There is also a 25-vertex bound: retain the five terminals, at most ten witnesses, and at most one extra neighbor per witness. In the induced embedding every bounded face incident to a witness remains triangular, since its entire neighborhood was retained. Other bounded faces can be triangulated without changing witness degrees.",
    "compute": "Allocate 30 runs. Enumerate pair-to-witness assignments up to terminal permutation, starting with a terminal witness. Reuse witnesses across pairs, enforce degree caps immediately, and prune nonplanar partial graphs. For surviving assignments test plane completions within the derived bound, allowing a nonsimple outer facial walk. For a hit, output the adjacency list, facial walks, and one witness with its full neighborhood for each of the ten pairs. Report an all-orders exclusion of this mechanism only if enumeration and completion are exhaustive; it would not prove the conjecture."
  }
}
