{
  "action": "swarm",
  "reason": "Start with an exact bounded search, then use two structural shortcuts to reach beyond it: equal-degree sums admit a trace substitution, and common index dilations can introduce factors by composition.",
  "hypothesis": {
    "idea": "Prioritize equal-totient pairs, especially (n, 2n) for odd n, while testing unequal-degree pairs as a baseline.",
    "why": "For odd n, Φ_n(x)+Φ_{2n}(x) is twice the even part of Φ_n(x). More generally, an equal-degree sum of degree 2d has the form x^d T(x+1/x). Factorization of T can expose a split, but even an irreducible trace factor can split when pulled back to x.",
    "compute": "Factor every sum for distinct n,m>1 with max(φ(n),φ(m))≤80 over Q. Extend equal-totient pairs to degree 300 using the trace substitution, factoring the pullbacks as well. Independently test base sums S(x) at x^p and x^(p²) for small primes p dividing gcd(n,m), where these are exactly the sums for the dilated indices. For any hit, give the indices and an exact factorization with scalar content retained, remove every cyclotomic factor with multiplicity, and certify that at least two nonconstant irreducible factors remain, counted with multiplicity."
  }
}
