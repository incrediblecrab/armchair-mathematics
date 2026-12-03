{
  "action": "team",
  "reason": "The five-variable test cannot see six-row targets. Test that gap directly, while extending the all-h result at size nine and using a cheaper necessary condition to screen larger shapes.",
  "hypothesis": {
    "idea": "A sign change may occur when a sixth row first enters the Schur expansion, or when contributions of opposite signs first overlap as h varies.",
    "why": "For a shifted Schur coefficient C(q) with nonnegative integer coefficients, every coefficient is at most C(1). Thus for any integer B>max(1,C(1)), the base-B digits of C(B) must sum to C(1). A mismatch flags a target for exact reconstruction; a match alone proves nothing.",
    "compute": "Run three independent tests. (1) For μ=(8,8,1,1), h=2, extract all exactly six-row targets by six-variable Vandermonde extraction, starting with λ=(5,4,3,3,2,1). (2) For μ=(4,3,2), test all targets and h by the chamber method using −N(q,q^h)/(1−q)^9; a negative forward difference is not a negative coefficient. (3) Screen nonhook targets at sizes 10–14 and h=1,2,3 using exact C(1) and C(B), taking a common B larger than all target masses for each input. Flag negative evaluations or digit-sum mismatches. For every flag, reconstruct C(q) and identify an explicit negative [q^d] before claiming a counterexample."
  }
}
