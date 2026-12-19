{
  "action": "deepen",
  "reason": "The F₄ witness at half-length 17 extends to every half-length 2^s+1. This suggests testing whether a short block of modified weights can also settle 19 and infinitely many larger lengths, rather than counting witnesses at 19 alone.",
  "hypothesis": {
    "idea": "There is a fixed block of nonzero F₄ weights which, padded with unit weights to length N, gives Q_c=z⁴P_{N−4}, where P_j is the unit-weight path polynomial. Since P_{2^s−1}=z^(2^s−1), this would settle every N=2^s+3 large enough to contain the block, including N=19 if the block fits.",
    "why": "The analogous identity for a shift of two is exact. Change unit edges 1 and 3 to ω and ω². Their deviations from 1 have sum and product 1. Expanding by which changed edges a matching uses gives Q_c=(P_N+P_{N−2})+P_{N−2}+P_{N−4}=z²P_{N−2} in characteristic two.",
    "compute": "Enumerate blocks by increasing width, with nonunit first and last weights to avoid duplicate padding. Test Q_c=z⁴P_{N−4} at two consecutive lengths beyond the block: both sides obey the same unit-tail recurrence, so two exact polynomial identities certify every subsequent length. Check any resulting N=19 witness directly by (1). If no block works, fall back to the full normalized N=19 weight count; failure of the block search is not a counterexample."
  }
}
