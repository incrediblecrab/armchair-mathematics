{
  "action": "deepen",
  "reason": "At n=8199 all four orders 8196–8199 factor as a small integer times a prime. This gives exact constraints near the center as well as at the endpoints, making an unrestricted search more promising than a tail sieve alone.",
  "hypothesis": {
    "idea": "Test whether any nonconstant profile at n=8199 has degree at most 8195, without imposing reflection or limiting its number of jumps.",
    "why": "The four orders are 12·683, 7·1171, 2·4099 and 9·911. For order mp, Lucas reduces every required difference modulo p to a signed binomial sum on F(h+jp), 0≤j≤m. In particular, order 8198 forces F(h)=F(h+4099)=F(h+8198) for h=0,1. Order 8199 forces F(911j)=F(911(9−j)) for 0≤j≤4: the sum has magnitude at most 256<911, and the half-row (1,9,36,84,126) has no nonzero signed relation with coefficients in {−1,0,1}.",
    "compute": "Enumerate the allowed Boolean masks for each stride and every shift 0≤h≤8199−mp. Normalize F(0)=0 and retain these constraints during the odd-n complementary-support prefix join, pruning whenever no allowed mask extends the assigned bits. For every nonconstant survivor, compute all four order-8196 differences at shifts 0–3 over the integers. Report a counterexample only with its explicit support and four exact zeros; distinguish an exhausted search from a truncated frontier."
  }
}
