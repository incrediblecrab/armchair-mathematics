[
  {
    "idea": "Search the equal-prime-sum exceptions to Theorem 7.1, starting with (n,m)=(527,551)=(17·31,19·29).",
    "why": "Take four primes p, p+h, p+k, p+h+k and pair the outer two against the inner two. Their equal sums force a repeated exponent in the paper’s auxiliary polynomial, so Theorem 7.1 does not settle the pair. Meanwhile φ(m)−φ(n)=hk, independent of p, which makes exact cyclotomic removal cheap.",
    "compute": "Enumerate p≤60 and even 2≤h<k≤30 with hk≤144 and all four entries prime. Set n=p(p+h+k), m=(p+h)(p+k); retain m>500 and φ(m)≤1000. For S=Φ_n+Φ_m, compute C=gcd(S,x^(hk)−1) over Q and factor S/C exactly. For the seed, hk=24 and the two totients are 480 and 504.",
    "progress_signal": "By Lemma 3.1, C is exactly the full cyclotomic part. A product S/C=A·B with both degrees positive is a certificate; an irreducible S/C settles that pair in every factor degree, unlike the earlier divisor sieve."
  },
  {
    "idea": "Look for a factorization shared across equal-totient pairs (ap,bp) when p is a new prime, rather than a prime supporting a power substitution.",
    "why": "For p not dividing ab, clearing denominators gives Φ_a(X)Φ_b(X)(Φ_ap(X)+Φ_bp(X))=P(X,X^p), where P(X,Y)=Φ_b(X)Φ_a(Y)+Φ_a(X)Φ_b(Y). Since p is odd, a factorization of P(X,XZ²) can specialize for every such p, even if P(X,Y) itself is irreducible.",
    "compute": "Use coprime 2≤a<b≤60 with φ(a)=φ(b)≤12, excluding mirrors. Factor P(X,XZ²) over Q[X,Z]. For each split, specialize Z=X^((p−1)/2) at the first two odd primes p not dividing ab with bp>500. Divide out Φ_aΦ_b, factor the resulting sum over Q, and remove cyclotomic factors with multiplicity. A first test is (a,b,p)=(5,12,43), giving (215,516).",
    "progress_signal": "A bivariate split is only a lead. The certificate is a specific specialization with two positive-degree factors left after stripping. Bivariate irreducibility rules out this shared factorization mechanism for that base, not isolated specializations."
  },
  {
    "idea": "Search for a repeated non-cyclotomic factor of Φ_(2^a)+Φ_(15r), using characteristic 2 to screen whole classes of exponents.",
    "why": "Write S=x^D+1+Φ_m with D=2^(a−1), a≥2 and m=15r. Modulo 2, S′=Φ_m′. For each irreducible divisor P of Φ_m′ modulo 2 of degree d, x^D modulo P depends only on a−1 modulo d. This tests for an unknown repeated factor of any degree without guessing its coefficients.",
    "compute": "For primes 37≤r≤73, factor Φ_m′ modulo 2. For each P, record the residues 0≤j<d satisfying x^(2^j)=1+Φ_m modulo P by repeated squaring. For surviving a≤13 with D≠φ(m), compute G=gcd(S,xΦ_m′−D(1+Φ_m)) over Q. The second argument is xS′−DS, so G detects exactly the repeated factors.",
    "progress_signal": "For nonconstant G, exhibit an irreducible h dividing G and the exact division h² | S. Lemma 3.1 excludes repeated cyclotomic factors at unequal degrees, so this alone certifies a counterexample. An exponent class missed by every P excludes repeated factors throughout that class, but not squarefree splits."
  }
]
