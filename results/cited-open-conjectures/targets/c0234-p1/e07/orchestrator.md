{
  "action": "deepen",
  "reason": "The F₁₁ witness at half-length 13 gives a rational lift, not just an isolated cycle. One exact computation can therefore establish the conjectured girth at k=21,22 in all but finitely many characteristics and identify which fields still merit a counterexample search.",
  "hypothesis": {
    "idea": "Use A=(1−Y)⁶ and the parameter b=2 as a guaranteed legal specialization over ℚ. Then vary b only in the exceptional characteristics.",
    "why": "In the logged F₁₁ word, multiply odd letters by 4 and even letters by 8. Their product is −1, so A becomes (1−Y)⁶ and the new c=C/X is 8c_old(−Y), with c(1)=8·7=1. The closure relation becomes B/X=2Y⁶−3c. Thus the b=2 lift is already known to peel legally modulo 11; its rational peeling pivots cannot be zero.",
    "compute": "With z=Y−1, solve 1+Yc[bY⁶−(b+1)c]≡0 mod z⁶ for c=1+c₁z+⋯+c₅z⁵. At b=2 the derivative in c is −4, so the lift is unique. Peel over ℚ, append the prescribed tail, verify closure by (1), and factor the reduced letter numerators and denominators to get the exact exceptional-prime list for this word. For each such prime, repeat with symbolic b and test the resulting nonvanishing conditions over its extensions. Escalate surviving small fields to the unrestricted normalized census: only a zero count there, not failure of the lift, certifies a counterexample."
  }
}
