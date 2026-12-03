{
  "action": "deepen",
  "reason": "Use all 13 hits to force a prime divisor of the step, then use just six hits to rule it out. This can reach the 226 surviving masks without requiring an equal-sum or shifted-product pattern.",
  "hypothesis": {
    "idea": "A surviving mask forces p|q at a good prime where a genus-two curve from six of its indices has no finite rational point reducing to infinity.",
    "why": "For a sextet S, the six square identities imply y²=∏_{i∈S}(x+i) at x=a/q. If p|q and gcd(a,q)=1, this point reduces to one of the two rational points at infinity. On a Jacobian of rank at most one, a Chabauty differential nonzero modulo p at both infinities certifies that each residue disk contains only its known infinity point.",
    "compute": "For each mask M, scan primes 59≤p≤997. Retain p if no t mod p and sign e satisfy χ_p(t+i)∈{0,e} for every i∈M; this certifies p|q. All these primes give good reduction since the indices span only 55. Prioritize sextets shared by many masks, certify Jacobian rank bounds by 2-descent, and for rank one compute an annihilating differential from the p-adic logarithm of a certified non-torsion divisor, trying the difference of the infinities first. Record exclusions only with the forced-prime test, rank bound, and nonvanishing differential certificate; a failed test leaves the mask unresolved."
  }
}
