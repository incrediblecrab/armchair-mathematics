{
  "action": "team",
  "reason": "Equal and unequal degrees impose different constraints on a counterexample. A third search can target the content-2 family, where removing the scalar exposes a power substitution.",
  "hypothesis": {
    "idea": "Test three mechanisms in parallel: a nonreciprocal unit factor at unequal degrees; a factorization of an equal-degree reciprocal sum; and splitting after substitution for the pair (r, 2r) with r odd.",
    "why": "At unequal degrees the sum is monic with constant term 2, so a reducible non-cyclotomic part must have a monic factor with constant term ±1. That factor cannot be reciprocal: a common factor of the sum and its reciprocal divides (x^|deg Φ_n−deg Φ_m|−1) times the lower-degree summand. At equal degrees 2d, the sum instead has the form x^d H(x+1/x). For odd r>1, Φ_{2r}(x)=Φ_r(−x), so half the sum is exactly the even part of Φ_r.",
    "compute": "1. Enumerate low-degree monic irreducible nonreciprocal f with constant term ±1 and index residues Φ_n mod f; match opposite residues at unequal degrees. 2. Group indices by totient, factor each trace polynomial H, and test its lifted factors in Q[x] even when H is irreducible. 3. For odd squarefree s with several prime divisors, compute E_s defined by 2E_s(x²)=Φ_s(x)+Φ_{2s}(x). Test E_s(x²) and E_s(x^{2p}) for p dividing s; the latter corresponds to r=sp. For every hit, give the explicit indices and exact identity Φ_n+Φ_m=CAB, with C the full cyclotomic product including multiplicities and A,B nonconstant and free of cyclotomic factors. Do not count the scalar 2 as a factor."
  }
}
