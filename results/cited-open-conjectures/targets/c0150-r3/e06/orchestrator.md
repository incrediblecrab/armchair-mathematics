{
  "action": "deepen",
  "reason": "The unrestricted census ends at order 19. One centroid enumeration can close the gap through order 22, including pairs with different degree sequences or different centroid halves that earlier searches never compared.",
  "hypothesis": {
    "idea": "Test whether any two nonisomorphic trees of the same order 20, 21, or 22 have equal stable principal specialization, without partitioning comparisons by tree shape.",
    "why": "Only rooted branches of order at most 11 are needed. At a fixed modular q, the functional L can be precomputed as a weighted sum of evaluations, so each new tree needs pointwise products rather than a fresh polynomial expansion.",
    "compute": "Process orders 20, 21, 22 in sequence. At q=3 modulo 998244353, solve for weights w_i with Σ_{i=1}^{22} w_i i^k=(1−q^k)^(−1) for k=1,…,22; this evaluates L exactly on every polynomial used. Cache each rooted branch's F(i) and S=L(F). Enumerate unique-centroid trees by unordered branch multisets totaling n−1 with each branch smaller than n/2; evaluate L(z∏(S_b−F_b(z))). For even n also enumerate unordered rooted half-pairs a,b of size n/2 and evaluate S_a S_b−L(F_a F_b). Pool both cases in one table per order. Require counts 823065, 2144505, and 5623756 respectively. Retest every tie at q=7 modulo 167772161, checking denominator invertibility. For any survivor, retain both edge lists, verify nonisomorphism by canonical tree codes, and compare the integer polynomials D_n S_T exactly before claiming a counterexample."
  }
}
