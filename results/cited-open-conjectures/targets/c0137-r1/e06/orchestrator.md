{
  "action": "deepen",
  "reason": "The 13,002 prime–semiprime pairs admit a shared exact search for distinct factors. After a sign change and multiplication by cyclotomics, the coefficient square-sum is only 22, independent of both indices. The first 250 reconstruction steps can be run once per semiprime rather than once per prime.",
  "hypothesis": {
    "idea": "For each listed m=ab, test whether the sparse multiple F=(1+x^p)(1+x^a)(1+x^b)+(1+x^{ab})(1+x)^2 has a nontrivial factor reversal.",
    "why": "F=(1+x)(1+x^a)(1+x^b)(Φ_{2p}+Φ_{2m}). A split of the stripped sum supplies a monic nonreciprocal factor of constant 1: the sum has constant 2 and no real roots. Reversing that factor gives H≠F with HH*=FF*, the same endpoints 2 and 1, and H(1)=16. Thus Σh_i²=22 and Σh_i(h_i−1)=6. Besides h₀=2, exactly two coefficients belong to {−1,2}; every other coefficient is binary.",
    "compute": "Set D=p+a+b. Reconstruct inward using autocorrelation at lag D−j: after subtracting known terms it fixes h_j+2h_{D−j}, so a binary pair is unique. For j≤250 the required autocorrelation is [x^j]((1+x^a)(1+x^b)+(1+x^{ab})(1+x)^2)(1+x^a)(1+x^b), independent of p≥503. Enumerate these prefixes once for each m, pruning on the two exceptional coefficients and square-sum. Complete surviving branches for the listed primes and check HH*=FF* exactly. For any H≠F, use F/gcd(F,H) to recover a divisor, undo x↦−x, and exhibit the two positive-degree factors after cyclotomic stripping."
  }
}
