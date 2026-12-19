{
  "action": "team",
  "reason": "The sextic certificates cover two block ratios, but no reported search systematically tests several switches where the γ-polynomial has degree at least four. Test switch frequency and block-size contrast separately, while checking whether doubleton insertion explains the positive results.",
  "hypothesis": {
    "idea": "If block order causes a failure, it may require either repeated switches between small blocks or interleaving small and large blocks. Stability preservation by E₂ would rule out the first mechanism for words over {1,2}.",
    "why": "Holding the block multiset fixed isolates order effects. For a slice with d=m−i, the final y,z exponent sum is 2(d+e); since h_x=v−s≥0, truncating intermediate states above that sum is exact.",
    "compute": "1. Enumerate all words over {1,2} through length 12, sharing prefix computations, and test every slice with d≥8. 2. Test all 2,520 distinct orderings of (1,1,2,2,4,4,8,8), again for every d≥8. 3. Test parity-reduced E₂ stability preservation on both xF and yzG via its algebraic symbol; distinguish failure of the preservation criterion from failure on an actual tree enumerator. For any candidate from either search, recompute the original slice without truncation and report the word, i, integer coefficients, and exact Sturm variations at ±∞ showing fewer real roots than the square-free degree."
  }
}
