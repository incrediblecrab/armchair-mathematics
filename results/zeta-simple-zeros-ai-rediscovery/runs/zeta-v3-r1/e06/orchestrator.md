{
  "action": "team",
  "reason": "κ = 0 remains the only verified bound. The last two epochs pursued the mollified moment; split this round between the independent contour argument, a missing part of the moment estimate, and an unconditional upper bound.",
  "direction": "bound",
  "hypothesis": {
    "idea": "For the contour argument, prove that Re(G/ξ) > 0 on a single shifted left edge by subtracting the pole at each critical-line zero. For the moment estimate, attack the discarded tail rather than repeating the truncated off-diagonal work. In parallel, establish that κ > 1 is impossible.",
    "why": "At a line zero p of order m, the principal part um/(s−p) has nonnegative real part to the right, and the holomorphic remainder has real part 1 at p. This gives a local argument that can be made uniform by compactness. The moment tail instead needs sharp growth in T on a shifted Mellin contour. The upper bound needs actual finiteness and nonvacuity because of the conventions for finsum and ncard.",
    "compute": "1. Construct the holomorphic remainder at each pole, obtain one η > 0 by a finite cover of the closed edge, and show shifting by η preserves both strictly-right zero counts. 2. For mn > T^(19/18), shift the Mellin integral to Re s = 60 and prove a Gaussian-integrable packet bound with T^60 growth; sum (T/(mn))^60 before summing the twists. 3. Prove finiteness of nontrivialZerosUpTo T by removing the pole at 1, deduce S(T) ≤ N(T), and certify one positive-ordinate strip zero to ensure N(T) ≥ 1 thereafter. Then ε = (κ−1)/2 rules out every κ > 1."
  }
}
