{
  "action": "deepen",
  "reason": "The original positive-gain masks remain the strongest lead. The fourteen proved CRT targets represent at most ten affine classes: multiplication by 15 modulo 28 fixes the mod-7 coordinate and negates the mod-4 coordinate. Matching the two lists by count would therefore be misleading.",
  "hypothesis": {
    "idea": "An original m=4 mask not covered by the CRT proof may admit compatible additions whose total weight exceeds the number of pivot-star members they displace.",
    "why": "Positive relaxed gain is necessary but not sufficient. An exact search over witness signatures tests precisely whether that gain survives compatibility, without restricting additions to a Fano or majority rule.",
    "compute": "Recover the original masks from the search output or replay its generator. Canonicalize each B and each proved target by taking the least bitmask of uB+t over units u and shifts t; skip exact matches. For each unmatched mask, weight every nonempty signature T by its number of omissions. Treat signatures containing 0 as pivot-star members and the rest as candidate additions. Use a maximum-closure min-cut to maximize added weight minus deleted pivot weight, forcing deletion whenever a pivot signature is disjoint from a selected addition. Prune at gain ≤0. If two selected additions have disjoint signatures, branch on excluding either one; otherwise a positive gain is exact. For any win, output the maximal omissions, a covering shift for every pair including self-pairs, and the exact downset size exceeding 2^|D|."
  }
}
