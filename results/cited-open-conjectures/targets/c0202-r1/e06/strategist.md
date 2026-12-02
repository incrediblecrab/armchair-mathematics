[
  {
    "idea": "Look for two sparse necklaces forced toward the same successor at prime lengths 53, 59 and 61.",
    "why": "Let F(x) be the least first-occurrence rank greater than rank(x) among all one-flip necklace neighbors of x. If graph adjacency holds, F is the actual successor and therefore injective. A weight-3 and a weight-5 necklace can collide at a weight-4 target even though they cannot be neighbors of each other.",
    "compute": "Enumerate all weight-3 and weight-5 necklaces at each length; there are fewer than 100,000 sources per length. Canonicalize every flip over all rotations and bucket sources by F. For a collision with source ranks a<c<F, recover the true successor of a by setting T=a+1. For each 1 digit of T, take the rank prefix ending there, change its last digit to 0, and forbid the Gray word of that prefix length. A cyclic word avoids these patterns exactly when every rotation has rank at least T. A forbidden-pattern automaton DP gives the least rank labeling a length-n closed walk, hence the exact successor.",
    "progress_signal": "A duplicate bucket is decisive: the successor of a is at most c, strictly before its earliest graph neighbor. Save both source words, their flip-minimum tables, the successor and the replayable DP certificate. No collision rules out this fork mechanism on the enumerated layers, not other graph failures."
  },
  {
    "idea": "Test whether a necklace and its mirror image can be consecutive on opposite sides of a single adjacent swap.",
    "why": "The words 01Uc reverse(U) and 10Uc reverse(U) are cyclic reversals with equal weight. If distinct and consecutive, they refute graph adjacency under every rotation. When the same rotation minimizes both and the swapped bits do not straddle the word boundary, their rank strings differ in just one digit, making some gaps cheap to certify exhaustively.",
    "compute": "Use n=39,45,51, both bits c, and every binary U of length (n-3)/2 with exactly four internal bit changes. Compute both rotation minima. Retain distinct pairs with the same minimizing shift, a nonwrapping swap, rank difference from 8 through 512, and a primitive lower endpoint. Test every interior rank for rotation minimality, stopping at the first interior minimum. The largest family has only 35,420 templates before filtering.",
    "progress_signal": "Record how often the displayed common one-flip word inside the gap is not a minimum; that removes the simplest obstruction but is not a hit. A hit requires a lowering rotation for every interior rank. Those shifts, the endpoint minimum checks, the predecessor's least period and the equal endpoint weights form the certificate."
  },
  {
    "idea": "Search for a rotation switch that breaks displayed adjacency without necessarily breaking graph adjacency, starting with balanced words at n=47,53,61.",
    "why": "The reported checks favor the conjecture, but the paper's check at 47 establishes graph adjacency, not fixed alignment. Balanced words have distinct rotations only two bits apart, so a single flip can change which rotation appears first. This gives a targeted test of the distinction between the two statements.",
    "compute": "For each 1≤k<n form w[i]=floor((i+1)k/n)-floor(ik/n), 0≤i<n. Test w and every one-bit perturbation, canonicalizing and discarding constants. For each canonical x of rank a, compute G, the earliest graph-neighbor minimum above a, and H, the earliest rank above a of a flip of x that is itself already canonical. Use infinity for an empty set. This takes at most n² source words per length before deduplication.",
    "progress_signal": "Finite G<H proves the actual successor lies before every displayed one-flip candidate; it does not assume G is consecutive. Recover the successor with the closed-walk DP, retain its gap certificate, and report both its displayed distance and its minimum distance over relative rotations. Only the latter exceeding one refutes Conjecture 1."
  }
]
