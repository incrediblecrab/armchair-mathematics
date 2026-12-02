{
  "action": "team",
  "reason": "The conjecture reduces exactly to representation by a diagonal ternary form. This gives both a fast search and an independently checkable certificate for any failure.",
  "hypothesis": {
    "idea": "A counterexample is exactly an n > 1 for which M = 20n + 2 is not represented by u² + v² + 25w².",
    "why": "Completing squares gives 2M = 2X² + Y² + Z² with X,Y,Z each 1 mod 10. Set u = X, v = (Y+Z)/2, w = (Y-Z)/10. Conversely, modulo 5 both u and v must be ±1, and modulo 4 exactly two of u,v,5w are odd. Swap u,v to make u odd. Then u,v+5w,v−5w are all odd and ±1 mod 5, so independent sign choices make each 1 mod 10 and recover integer x,y,z.",
    "compute": "Test three routes in parallel: (1) sieve M = 20n+2 in increasing order for the first omission; (2) test M = 22t² with t ≡ ±1 mod 10, since M = 22 is the excluded failure n = 1; (3) check known exception classifications for u²+v²+25w² on this progression. Certify any candidate by giving, for every w ≥ 0 with 25w² ≤ M, a prime p ≡ 3 mod 4 of odd valuation in M−25w². The two-square theorem then rules out every w."
  }
}
