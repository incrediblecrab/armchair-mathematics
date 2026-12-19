{
  "action": "team",
  "reason": "Search for a factorization before choosing the primes. A factor shared by a whole family could be easier to detect in two variables than in a single high-degree sum. Three useful cases are a shared prime multiplier, equal totients, and totients differing by 2 or 4.",
  "hypothesis": {
    "idea": "For n=ap and m=bq, write the primes as p=p0+uk and q=q0+vk. With Y=x^k, the sum is the specialization of F(x,Y)=Φ_a(x^p0 Y^u)Φ_b(x)+Φ_b(x^q0 Y^v)Φ_a(x), divided by Φ_a(x)Φ_b(x), provided p does not divide a and q does not divide b.",
    "why": "The denominator removes only cyclotomic factors. If two factors of F retain non-cyclotomic factors at the same admissible specialization, that gives an exact counterexample. Conversely, an irreducible F does not settle its specializations.",
    "compute": "Use small distinct cores a,b≤30 first. One team tests p=q=1+2k; one parameterizes φ(a)(p−1)=φ(b)(q−1), starting with (a,b,p,q)=(5,7,1+6k,1+4k); one parameterizes degree gaps 2 and 4 by the same linear equation. Enforce parity before factoring F over Q[x,Y]. Prioritize splits with two factors other than monomials or cyclotomic polynomials in a monomial. For each promising split, take the smallest admissible prime pair, reconstruct Φ_n+Φ_m directly, and report only an exact identity showing the stripped remainder has at least two positive-degree irreducible factors, counted with multiplicity."
  }
}
