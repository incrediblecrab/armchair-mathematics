{
  "action": "deepen",
  "reason": "The balanced-edge search already rules out more than reported. At order 2r, only a forest with component sizes (r,r) can contribute a double pole at a primitive rth root of unity. Such a forest exists exactly when the tree has a balanced edge, and that edge is unique, so its double pole cannot cancel. Thus no balanced-edge tree at orders 22, 24 or 26 can collide with an unbalanced tree. The next exhaustive search can skip those joins entirely.",
  "hypothesis": {
    "idea": "Test whether the stable specialization separates all remaining trees at orders 21–24, starting at 21 so that each completed order advances the exhaustive bound.",
    "why": "Every remaining tree has a unique centroid. Removing it gives an unordered multiset of rooted branches, each of size strictly less than half the order. Enumerating these multisets generates each required tree exactly once.",
    "compute": "For each n from 21 through 24, enumerate branch multisets totaling n−1 and evaluate L(z∏_U(F(U)−P_U(z))) at q=2 modulo 2^61−1. Check that the generated count plus the skipped balanced-edge count equals the unlabeled-tree count. Sort residues within each order. For every tie, recover both canonical tree codes and compare the exact polynomials (∏_{j=1}^n(1−q^j))F(T). Report a counterexample only with distinct codes and identical polynomials."
  }
}
