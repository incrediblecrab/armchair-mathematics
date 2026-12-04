{
  "action": "team",
  "reason": "Order 21 is the first unresolved case. In parallel with exhaustive screening, two larger searches have concrete targets: joined spiders excluded from the previous comparison, and trees that agree exactly on every forest term with only even component sizes.",
  "hypothesis": {
    "idea": "Test three possibilities: a collision at order 21 or 22; a joined-spider collision between different total arm multisets; or a collision between trees with the same contracted perfect matching.",
    "why": "The previous spider search compared only equal arm multisets. For the matching search, expand every vertex of an m-vertex tree H into a matched edge and assign each incident edge of H to either endpoint. A forest has only even components exactly when it retains the entire matching: deleting any matched edge separates the tree into two odd sides. Thus every expansion of H has the same total all-even contribution, (-1)^m S_H(q^2), where S_H = ps(X_H). Only the remaining terms can distinguish the expansions.",
    "compute": "1. Enumerate all unlabeled trees at orders 21 and 22 by centroid decomposition; check counts 2144505 and 5623756. 2. Reuse the 7313 spider sides, cache the equal-center correction for each total arm multiset, and hash the full corrected values by order, not by multiset. 3. Enumerate matching expansions for every H of orders 12–14, allowing all incident edges to use one endpoint. Compare by expanded order and discard isomorphic duplicates by canonical tree encoding. In all lanes, screen at modular points with invertible denominators. For any surviving nonisomorphic pair, output both edge lists and verify exact equality of the integer polynomials D_n S_T, with D_n = ∏_{j=1}^n(1−q^j)."
  }
}
