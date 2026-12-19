{
  "action": "deepen",
  "reason": "The previous searches restricted the shape of the profile. A prime-column sieve can constrain interior layers of an arbitrary profile without assuming reflection, sparsity, or periodicity.",
  "hypothesis": {
    "idea": "Combine the four moment constraints modulo several primes before attempting an exact binary solve. Primes near n/r are useful even when there is no prime near n.",
    "why": "Write n=rp+h for an odd prime p. Lucas's theorem reduces each M_j modulo p to Σ_{u=0}^h (−1)^u C(h,u)u^j T_u, where T_u=Σ_{b=0}^r (−1)^b C(r,b)F(bp+u). If h≤3, the four Vandermonde equations force every T_u=0 modulo p. If also 2^(r−1)<p, this is integer equality. For r=2 it forces each sampled triple of bits to agree.",
    "compute": "Budget 36 runs on 8193≤n≤16384 with no prime in [n−2,n+1]. Build the small-remainder prime constraints, propagate forced equalities, and prioritize dimensions with the fewest remaining independent bits. Fix F(0)=0 by complementation, require a nonzero bit, and solve the four exact integer moment equations. For any solution, return its support and the first nonzero M_j as the exact deficit certificate. Count only proved infeasibility as an exclusion; leave timeouts unresolved."
  }
}
