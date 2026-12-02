{
  "action": "team",
  "reason": "Start with an exhaustive small-tree search to establish a lower bound, while two structured searches probe larger trees. All three can use the same exact certificate.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: (1) a collision among all unlabelled trees through 18 vertices; (2) a collision between caterpillars with the same multiset of leaf counts along the spine but different orders modulo reversal; (3) a collision obtained by attaching the same rooted limb at two inequivalent vertices of one host tree.",
    "why": "The stable specialization retains only a univariate sum over edge cuts. Reordering spine attachments or moving a limb gives controlled changes to those cuts that might cancel after specialization. Trees of different orders cannot collide: the pole order at q=1 equals the vertex count, since only the empty edge subset gives that many components.",
    "compute": "Fingerprint trees at two modular q values of multiplicative order greater than the largest tree size tested. Use a rooted cut DP indexed by the size of the root component: cutting a child edge closes the child's component of size s with factor 1/(1-q^s); retaining the edge merges the two sizes with factor -1. Close the final root component the same way. Unequal fingerprints rule out equality; for every match, check nonisomorphism by unrooted canonical forms and compare the exact polynomials N_T(q) = prod_{j=1}^n(1-q^j) * sum_{A subseteq E(T)} (-1)^|A| / prod_{C in components(V,A)}(1-q^|C|). The sum follows by inclusion-exclusion on monochromatic edges. Report edge lists and the common exact numerator for any verified pair; otherwise record the completed search ranges."
  }
}
