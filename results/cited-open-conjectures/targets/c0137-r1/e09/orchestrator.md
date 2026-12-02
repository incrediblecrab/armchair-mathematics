{
  "action": "deepen",
  "reason": "The earlier quartic search tested unit factors. For unequal totients, the sum is monic with constant term 2, so a split also has a unique irreducible factor of constant term 2 when n,m>2. In the common case S(1)=S(-1)=2, its first possible degree is four, and only five quartic templates survive up to reflection.",
  "hypothesis": {
    "idea": "Search for a constant-term-2 quartic dividing an unequal-totient sum whose non-cyclotomic part has degree greater than four.",
    "why": "Every monic factor is positive on the real line because S has no real roots. Its values at ±1 must therefore be positive divisors of 2, and parity makes them equal. This rules out a quadratic of constant term 2. For a quartic it forces F=x⁴+ax³+bx²−ax+2 with b=−2 or −1. Positivity at ±2 gives |a|≤1 for b=−2 and |a|≤2 for b=−1.",
    "compute": "Test all five (b,|a|) templates and their reflections using the all-index 2-adic sieve. Write F mod 2=x^e U with U(0)=1; Hensel-lift the x^e factor modulo 2^k. In its quotient x^(ek)=0, so the truncated Möbius products give exact residues for the opposite-pair test. Reconstruct candidate indices from surviving masks and verify F|S over ℤ. For each exact hit with degree gap g>0, compute C=gcd(S,x^g−1): reversal shows C contains exactly the cyclotomic factors, each once. Certify a counterexample only if F is irreducible and (S/C)/F has positive degree."
  }
}
