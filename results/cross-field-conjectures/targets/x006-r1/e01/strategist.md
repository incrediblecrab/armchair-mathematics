[
  {
    "idea": "Two agents must receive the same final good. Search three-agent prefixes of 7–9 items with utilities in {−3,−2,−1,1,2,3}, including at least two unanimous chores and two contested goods.",
    "why": "For a fair prefix history, write D_i = u_i(G) − 3u_i(A_i) and R_i = max H_i. Agent i must receive a final good worth q_i > 0 exactly when 3R_i − D_i < q_i < D_i/2: missing it fails even with the best repair, while receiving it preserves fairness. The two agents demanding it need not be the same across histories.",
    "compute": "Enumerate all fair histories of each candidate prefix, at most 3^9. Discard the candidate if any history has fewer than two nonempty demand intervals. Otherwise solve for one rational vector q such that, in every history, at least two intervals contain their respective q_i. This is a finite endpoint-cell search; keep the inequalities strict.",
    "progress_signal": "Minimize the number of histories surviving the best single q. Zero gives an explicit last column; clear denominators and verify that the exact prefix enumeration has an empty final layer."
  },
  {
    "idea": "Stagger equal-and-opposite pairs across agents so that a one-item repair exposes an earlier proportionality deficit exactly.",
    "why": "Suppose a row has a pair +B, −B, larger in magnitude than every other item seen so far. If the agent owns the negative but misses the positive, the pair contributes zero to the prefix total, and the best repair cancels exactly the owned −B. At that checkpoint, fairness requires raw proportionality on the remaining items, including arrivals between the pair endpoints.",
    "compute": "Use three agents and ten columns. In each row place a pair ±32 followed by a pair ±1024, allowing either sign order within each pair; fill other entries from {−2,−1,1,2}. Vary endpoints independently across rows, favoring shared positive endpoints and retaining at least two unanimous chores. Enumerate the at most 3^10 recipient maps with exact prefix pruning.",
    "progress_signal": "Count histories eliminated at pair closures specifically because 3u_i(A_i outside the pair) < u_i(G outside the pair). Seek placements where different closures eliminate complementary ownership choices. Certify extinction with the full repair test, not the pair condition alone."
  },
  {
    "idea": "Four agents in two pairs may require incompatible sets of item positions, even when each pair can be satisfied on many sets of the right size.",
    "why": "For a row r, whether its owner stays fair depends only on her ownership mask. If U_12 and U_34 are the sets of exact unions attainable by the two pairs while keeping both members fair, a four-agent allocation exists exactly when some mask in U_12 has its complement in U_34.",
    "compute": "Start with ten columns of signs --++-++-+-. Give each pair its own prototype row with magnitudes in {1,2,3}; generate variants changing at most two entries, allowing a sign flip at column six. For each row tabulate all 2^10 masks passing every prefix with denominator four. For each row pair, enumerate the 3^10 disjoint-mask choices once and cache its union bitset. Test quartets by bitset intersection against complemented masks.",
    "progress_signal": "Rank quartets by the number of compatible union masks, not by the number of fair allocations. A singleton identifies the precise split to target. A zero intersection, accompanied by the four rows and the two reproducible bitsets, certifies that all 4^10 maps fail."
  }
]
