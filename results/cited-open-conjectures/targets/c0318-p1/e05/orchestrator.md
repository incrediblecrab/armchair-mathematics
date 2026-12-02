{
  "action": "deepen",
  "reason": "The dodecagon is the first unresolved case. The 11-gon certificate suggests a test that can rule out all 4,863-member families without assuming the family is rotation-invariant.",
  "hypothesis": {
    "idea": "The 1,424 dodecagon rotation orbits admit a partition into singletons and pairs on each of which a fixed ear star is maximum.",
    "why": "An orbit of length L whose members have e ears contributes exactly L·e/12 members to the fixed star. If every block is tight at its star count, summing the local bounds gives the unrestricted maximum of 4,862.",
    "compute": "Enumerate the nine-chord masks and compute each orbit’s star count q. Test a block B for tightness by searching for q(B)+1 masks with pairwise nonzero AND. Mark the non-tight singletons, then test pairs incident to marked orbits, starting with the fan orbit. On the graph of tight pairs, weight each edge by its number of marked endpoints and find a maximum-weight matching. If it covers every marked orbit, retain the matching and independently verify its blocks and the unmatched singletons. If it does not, that rules out this partition certificate, not the conjecture."
  }
}
