{
  "action": "deepen",
  "reason": "The mirror scan tested squarefree indices, but not whether an odd power substitution splits the surviving factor. Capelli’s theorem reduces all exponent choices for a fixed radical to one test per prime dividing it.",
  "hypothesis": {
    "idea": "For some odd squarefree r and prime p dividing r, the pair (n,m)=(rp,2rp) has reducible non-cyclotomic part even though (r,2r) does not.",
    "why": "Write Φ_r(x)+Φ_{2r}(x)=2C(x)g(x), with C the full cyclotomic part and g monic. For every k supported on primes dividing r, the sum at (rk,2rk) is exactly 2C(x^k)g(x^k). Substitution preserves roots of unity in both directions, so its non-cyclotomic part is exactly 2g(x^k). If g is irreducible and nonconstant, then, since k is odd, this splits for some k exactly when a root α of g is a p-th power in Q(α) for some prime p dividing r.",
    "compute": "Budget 24 runs. Cover odd squarefree composite r≤1500 with φ(r)≤480, starting with p=3,5. Strip the base sum exactly and retain every nonconstant g. For each p dividing r, seek a prime ℓ not dividing disc(g) and a residue-field factor of g modulo ℓ in which the image of α is not a p-th power; this rules out p. For unresolved cases, test X^p−α over Q(α) exactly. On a split, return (rp,2rp), the explicit rational factors of g(x^p), and the exact stripping identity. Report any unfinished cases separately from exclusions."
  }
}
