{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but (3991,7982) and (3997,7994) are the only unresolved pairs in the 570-base pq search. Both admit an exact factor sieve that can detect distinct factors, not just repetition.",
  "hypothesis": {
    "idea": "Test whether either stripped even-extraction base has two noncyclotomic factors.",
    "why": "Write u=pq and 2E(x²)=Φ_u(x)+Φ_u(−x). In both cases p does not divide q−1. At every (q−1)st root ξ, the denominator in Φ_pq(ξ)=Φ_p(ξ^q)/Φ_p(ξ) is nonzero, so the ratio is 1. The same holds at −ξ. Thus E(Y)≡1 modulo Y^((q−1)/2)−1. For every integral factor F of E and every d>2 dividing (q−1)/2, Res(Φ_d,F)=1: the complementary resultants are positive integers with product 1.",
    "compute": "Strip cyclotomics from E and factor the remainder modulo primes of squarefree reduction. For u=13·307 use d=3,9,17,51,153; for u=7·571 use d=3,5,15,19,57,95,285. Discard a modular factor subset as soon as one required resultant differs from 1. Hensel-lift survivors to a certified coefficient bound and test exact division. For a split, report the exact factorization after Y=x² and verify cyclotomic stripping in the original sum. For an irreducible base, apply the established square-lift exclusion."
  }
}
