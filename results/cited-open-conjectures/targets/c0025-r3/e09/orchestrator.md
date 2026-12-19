{
  "action": "deepen",
  "reason": "One long-cycle test can cover all equal-block partition actions of alternating groups, not just bipartitions and three-block partitions. It gives a uniform bound for large parameters and leaves a finite exact search.",
  "hypothesis": {
    "idea": "For n=ab≥5 with a,b≥2, test A_n on partitions into a blocks of size b. A cycle of length L>n/2 forces a derangement unless L=dk for some d≤a and k≤b.",
    "why": "In a fixed partition the cycle traverses d blocks and visits k points in each. Distinct lengths above n/2 give disjoint events, each of mass 1/L in A_n for L≤n−2. The obstruction is symmetric in a,b even though the actions are not.",
    "compute": "Set s=min(a,b), r=max(a,b). Bound the harmonic mass of admissible products above n/2 by summing 1/(ij) over i≤s, j≤r, ij>n/2. This is at most 2/r + Σ_{s/2<i≤s} log(2i/s)/i. The sum is below 0.38: check s=2,3,4 directly; for s≥5 use (log 2)^2/2 + (log 2)/s by integral comparison. Thus δ≥log 2−2/n−0.38−2/r−1/(n−1)>89/325 for r≥100; the last term allows for parity at n−1, and n itself is an admissible product. For r<100 sum the obstructing cycle masses exactly. Wherever that bound falls short, test both block orientations by enumerating even cycle types: a type fixes a partition iff its cycles can be grouped into bundles, each with some d dividing every length in the bundle and with total length bd. Sum the rejected type masses exactly."
  }
}
