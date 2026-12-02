[
  {
    "idea": "Look for two non-cyclotomic factors in the trace polynomial of a coprime equal-totient pair. Start with (n,m)=(241,1050), both of totient 240.",
    "why": "Lemma 3.1 does not apply at equal degree. Writing Φ_k(x)=x^(φ(k)/2)R_k(x+1/x) turns the sum into a factorization problem of half the degree. Two non-cyclotomic trace factors suffice, even if neither splits further after substitution.",
    "compute": "Bucket 3≤k≤2500 by φ(k) in {144,192,240,288,360,480}. Within each bucket take coprime pairs with max(n,m)>500. Factor H=R_n+R_m over Q in batches of 30 pairs. For each primitive positive-leading factor h of degree r, mark it cyclotomic in trace coordinates exactly when h=R_j for some j with φ(j)=2r. The exceptional traces ±2 cannot occur since the original sum is positive at ±1.",
    "progress_signal": "Two unmarked factors, counted with multiplicity, certify a counterexample. Output (n,m) and the factorization of H: lifting each factor h to x^r h(x+1/x) gives the exact non-cyclotomic part after omitting marked factors and retaining the scalar. A single unmarked factor does not rule out splitting on lifting."
  },
  {
    "idea": "Test whether the forced square substitution in the mirror pair (u,2u) splits an otherwise irreducible non-cyclotomic factor.",
    "why": "For odd u, Φ_u(x)+Φ_2u(x)=2E_u(x²), where E_u collects the even coefficients of Φ_u. If an irreducible non-cyclotomic factor h of E_u has a root α that is a square in Q(α), then h(x²) splits over Q. Neither resulting factor can have a root of unity, since its square would be a root of h.",
    "compute": "Scan odd squarefree composite u from 251 to 1500 with φ(u)≤480, starting at u=255. Factor E_u exactly. For cases E_u=C·h with C a product of cyclotomics and h irreducible non-cyclotomic, discard h having a negative real root by an exact Sturm test: such a root cannot be a square in its real root field. Factor h(x²) over Q for the survivors, in increasing degree.",
    "progress_signal": "A monic g of degree d=deg(h) satisfying h(x²)=(-1)^d g(x)g(-x) gives the certificate for (u,2u). The exact non-cyclotomic part is 2(-1)^d g(x)g(-x), because all roots of C(x²) are roots of unity. The scalar 2 is not counted as a factor over Q."
  },
  {
    "idea": "Search backwards from a small nonreciprocal unit factor of Φ_p+Φ_qr, with p,q,r distinct odd primes and p−1≠(q−1)(r−1). Start with h=x⁴+x+1.",
    "why": "The opposite prime-count parities put this sum outside Theorem 1.6(i). At unequal degrees the sum is monic with constant term 2, so one monic nonreciprocal irreducible divisor with constant term 1 already forces a second non-cyclotomic factor. There is no need to guess that second factor.",
    "compute": "Test monic irreducible nonreciprocal quartics and sextics with constant 1, no real roots, and other coefficients in {−1,0,1}, in batches of 16. For each h choose a prime L and a root t of h modulo L of multiplicative order >30000. Hash (t^p−1)/(t−1) for primes p≤30000 and look up the negatives of (t^(qr)−1)(t−1)/((t^q−1)(t^r−1)) for qr≤30000. The order bound makes every denominator invertible. Keep pairs beyond the paper's box and check each hit by exact remainder modulo h in Z[x].",
    "progress_signal": "Only a zero integer remainder counts. For such a hit output (p,qr), h, and the exact identity F/C=hG, where F=Φ_p+Φ_qr and C=gcd(F,x^|φ(p)−φ(qr)|−1) is the full cyclotomic part by Lemma 3.1. G is monic with constant term 2, hence nonconstant. If all modular hits fail exact division, the tested divisors are excluded throughout the stated range."
  }
]
