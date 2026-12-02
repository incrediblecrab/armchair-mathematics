{
  "action": "team",
  "reason": "No counterexample is known. Prioritize (42,4), where a complete search can certify nonexistence, while testing a rational certificate for all remaining fields at n=12 and a uniform construction at n=13.",
  "hypothesis": {
    "idea": "At n=23 over F₄, use the full-product test rather than a restricted matching family. At n=12, try the cyclic triples (aᵢ,1,−1−aᵢ₊₁) for a=(5,5/7,−5,−5/7). At n=13, lift the repeated-root construction from n=11.",
    "why": "The F₄ search needs only 4¹¹ choices of d: scaling all upper increments normalizes c=1 because gcd(23,3)=1. For the triple construction with a=(A,B,−A,−B), the proposed transfer trace is x¹²+x⁰(2A²B²−A²−B²); A=5 and B=5/7 cancel the constant. Every weight is nonzero outside characteristics 2,3,5,7, exactly the characteristics already covered at n=12.",
    "compute": "1. For (42,4), enumerate deg d≤10 and all monic degree-11 divisors b of 1+s(s¹¹−d)d; inverse scaling of upper and lower increments makes b monic without changing c. Form each complementary factor, peel, and replay the first witness using (1). If none succeeds, certify exhaustion, including both normalizations. 2. Compute the 12-weight matching polynomial over ℚ, recover (h,−h), and replay at k=20 over ℚ; record the prime divisors of all increment numerators and denominators. 3. For n=13 set B=−(1−s)⁶, H=t²/(1+t), and lift D(1)=t to deg D≤5 with B dividing H+s(Hs⁶−D)D. Try t=1 over ℚ first: a complete peeling and exact replay would reduce the remaining work to finitely many exceptional characteristics. Failure of this prescribed lift is not an exclusion."
  }
}
