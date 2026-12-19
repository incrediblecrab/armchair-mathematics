{
  "action": "deepen",
  "reason": "The ternary orthogonal norm-line actions have been tested only in dimensions 7 and 9. There is an exact count for higher ranks that needs neither character tables nor permutation enumeration.",
  "hypothesis": {
    "idea": "Test both norm-line actions of Ω(2m+1,3) for 5 ≤ m ≤ 12, keeping the two norm types separate.",
    "why": "Over F₃, a line of norm a is fixed exactly when one of the +1 and −1 eigenspaces represents a. Every element has a +1 eigenvalue in odd dimension, but that does not determine the norm it represents. Counting in Ω rather than averaging over the full orthogonal group preserves any spinor-norm bias.",
    "compute": "Recover the joint distribution of the two eigenspace isometry types by triangular inversion. For test spaces U,W, including degenerate ones, the expected product of the embedding counts into the respective eigenspaces equals the number of Ω-orbits of isometric embeddings U ⊥ W → V preserved by precomposition with id_U ⊕ (−id_W). Compute this orbit count by Witt extension, using determinant and spinor norm to distinguish Ω-orbits. For each a = 1,2, sum the probabilities where neither eigenspace represents a. Check the inversion in dimensions 7 and 9 first; for any failure report the dimension, norm, integer derangement count D, and exact comparison 325D < 89|Ω|."
  }
}
