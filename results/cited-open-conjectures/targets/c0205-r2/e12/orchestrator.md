{
  "action": "deepen",
  "reason": "Settle the unrestricted (k,n,ℓ,h)=(3,12,3,9) case. The tournament search found no critical heavy arc, but it did not test arbitrary internal blocks. A joint cut encoding can test all nine witnesses against the same completion without enumerating pairs of blocks.",
  "hypothesis": {
    "idea": "No balanced (3,9) completion realizes all nine heavy-arc witnesses while remaining strongly 3-connected.",
    "why": "In the 12-by-12 diagonal-augmented matrix, criticality of a heavy entry e in a strong completion is equivalent to a rectangle containing e as its only 1 whose row and column counts sum to 10. This gives a small existential constraint per arc; the unknown internal blocks P and Q are shared across all nine constraints.",
    "compute": "Fix F as a three-edge matching. For each bipartition-preserving isomorphism class of six-by-six heavy forests H with nine edges, solve for Boolean P,Q with augmented row sums 4 on X and 5 on Y, column sums 5 on X and 4 on Y, and a perfect matching in each internal block. For each e in H select rows and columns containing its endpoints, totaling 10, and forbid every other selected intersection from being 1. Enforce strength lazily: if a solution has a nonempty all-zero rectangle with shore total 10, require at least one entry in that rectangle and solve again. Record exhausted forest classes separately from timeouts. For any survivor, pair along the internal perfect matchings, remove the diagonal, and output the arc list, degree pairs, all 79 vertex-deletion checks, and an endpoint-avoiding separator for every deleted arc."
  }
}
