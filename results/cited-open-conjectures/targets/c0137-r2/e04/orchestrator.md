{
  "action": "extremes",
  "reason": "The unequal-degree searches leave a basic gap: they exclude selected divisors or settle selected pairs, but give no complete search through a stated degree. Searching by increasing maximum totient can find a smallest-degree failure without guessing its factors.",
  "hypothesis": {
    "idea": "Look for a monic unit factor of unrestricted degree, including one larger than its constant-2 cofactor.",
    "why": "For n,m>2 the sum is positive on the real line, so a monic unit factor U has even degree and U(0)=1. There is a further exact filter: when Res(Φ_n,Φ_m)=1, multiplicativity forces Res(Φ_n,U)=1, since every monic factor has positive resultant with Φ_n.",
    "compute": "Enumerate all unequal-totient pairs through D=max(φ(n),φ(m))≤192, using n,m≤2D², then extend the completed degree frontier. Form R=S/gcd(S,x^Δ−1). At odd primes, enumerate products of modular factors of R with multiplicities; retain proper degrees compatible with the unit constant and, when applicable, the resultant constraint. For pairs involving index 2 allow either unit sign and omit the positivity filters. Factor every survivor exactly over Q and verify any split by multiplying its factors back to R. If none splits, report the completed frontier and pair count."
  }
}
