{
  "action": "deepen",
  "reason": "The reported searches support Conjecture 2.11 through order 28 but do not prove it. Order 29 is the smallest unresolved case, and its exhaustive search needs no new rooted branches.",
  "hypothesis": {
    "idea": "Test whether two nonisomorphic 29-vertex trees have the same stable principal specialization, without assuming their centroid branch sizes agree.",
    "why": "Every 29-vertex tree has a unique centroid. Removing it gives an unordered multiset of rooted branches totaling 28 vertices, each of size at most 14. Conversely, every such multiset gives one tree up to isomorphism.",
    "compute": "Enumerate all 5,469,566,585 multisets. Evaluate the rooted coloring recurrence at q=3 modulo 2^61−1 and group equal residues globally across branch profiles. Retest each tied group at q=2. For every surviving pair, record distinct canonical tree encodings and compare exact stable coefficients at weights 0 through 406 inclusive. Equality through 406 certifies equality of the series because multiplying by ∏_{j=1}^{29}(1−q^j) gives a polynomial of degree at most 406. If every pair separates, report separation through order 29, not a proof of the conjecture."
  }
}
