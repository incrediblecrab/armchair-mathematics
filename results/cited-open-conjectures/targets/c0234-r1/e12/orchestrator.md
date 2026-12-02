{
  "action": "team",
  "reason": "The evidence favors equality. Prioritize (30,5): its prime half-length 17 is not covered by doubling or characteristic-5 repetition, and a complete search needs only 1,562,500 polynomials. Two explicit constructions can test the first uniform gap and the next F₄ gap in parallel.",
  "hypothesis": {
    "idea": "Test (30,5) exhaustively, lift the n=11 construction to n=13, and test a five-edge substitution at (46,4).",
    "why": "Only the first branch can certify a counterexample by exhaustion. The other two have specific candidates whose success can be certified directly from (1); their failure would not imply nonexistence.",
    "compute": "1. At (30,5), enumerate every c≠0 and deg d≤7, including d=0. Factor c+s(cs⁸−d)d, try every ordered degree-eight split be including unit scalings, and peel. Replay the first witness using (1); if none exists, certify exhaustion from the necessary odd-split criterion. 2. At n=13 take B=−(s−1)⁶, H=t²/(1+t), and lift D(1)=t to deg D≤5 with B dividing H+s(Hs⁶−D)D. Use the n=11 half-matrix with s⁶ replacing s⁵. Seek rational specializations with complementary bad primes; treat extension fields in residual characteristics separately. 3. At (46,4) set c=ω and u=(ω,ω,ω²,ω²,ω²). Concatenate the five weight blocks (cuᵢ,1,c,1,c/uᵢ₊₁) cyclically. The predicted contracted weights uᵢ/uᵢ₊₁ are (1,ω²,1,1,ω), with matching polynomial x⁵. Compute the full 25-weight polynomial exactly; if it is x²⁵, recover the increments and replay all 50 moves."
  }
}
