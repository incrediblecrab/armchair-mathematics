{
  "action": "deepen",
  "direction": "notP",
  "reason": "Search for a counterexample whose positive set is a disjoint union of subcubes. Covering only the positive set guarantees low degree without requiring a low-cost partition of the complement. The search objective is linear, and every feasible packing gives an actual Boolean gate.",
  "hypothesis": {
    "idea": "For odd d, pack pairwise disjoint subcubes Q of codimension at most d. Write w_Q=2^(−codim Q), Δ_Q=(number of fixed plus signs)−(number of fixed minus signs), and μ=Σ_Q w_Q. Seek 2Σ_Q w_Q Δ_Q+|2μ−1|>√d.",
    "why": "For f=2·1_union−1, disjointness makes the indicator a sum of cylinder monomials, so deg(f)≤d and singletonSum(f)=2Σ_Q w_Q Δ_Q. The balanced gate h(z,x)=z f(zx) still has degree at most d: only even Fourier levels acquire a z, and d is odd. Its z coefficient is 2μ−1; flipping that input if needed gives exactly the proposed gain. A strict hit amplifies under disjoint balanced composition.",
    "compute": "Start with d=5 and n=8,9,10, then d=7. Split shorter cylinders to width d without changing the objective. For each σ=±1 maximize −σ+2^(1−d)Σ_Q(Δ_Q+σ) by maximum-weight clique: two cylinders are adjacent exactly when they fix some common coordinate oppositely. Discard nonpositive weights. For larger n, search cyclic orbit packings first, retaining only internally disjoint orbits. Certify a hit by listing its masks and signs, checking pairwise conflicts, and squaring the rational gain to compare with d."
  }
}
