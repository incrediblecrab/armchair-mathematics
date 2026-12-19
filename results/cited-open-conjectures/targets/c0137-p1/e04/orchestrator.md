{
  "action": "deepen",
  "reason": "The earlier quartic search tested 14 divisors on prime–semiprime pairs. A uniform root bound gives an exhaustive quartic catalogue, and one hit at unequal degrees would force a counterexample.",
  "hypothesis": {
    "idea": "Search for a monic non-cyclotomic quartic unit factor of an unequal-degree sum with n,m>2. After dividing it out, the quotient is monic with constant term 2, so it must have another non-cyclotomic factor.",
    "why": "For |z|<=1/2, the Möbius product for Phi_n gives an argument bounded in absolute value by sum_d asin(2^-d)<=pi/3. Thus both summands have positive real part there. They are also positive on the real axis for n,m>2. A quartic unit factor therefore has two conjugate pairs of radii R and 1/R, with 1<=R<2. Vieta bounds its form to x^4+a*x^3+b*x^2+c*x+1 with |a|,|c|<=4 and |b|<=8: only 1,377 polynomials before filtering.",
    "compute": "Budget 16 runs. Filter the catalogue exactly for irreducibility, absence of real roots, and non-cyclotomicity. For each survivor choose a finite-field root of multiplicative order above 100000. Evaluate Phi_n at that root for every 3<=n<=100000 by the Möbius product; hash opposite values and retain unequal-totient pairs. Sieve collisions at a second prime, then test exact quartic divisibility. For any hit, report the indices, strip every cyclotomic factor with multiplicity, and exhibit the exact factorization of the remainder."
  }
}
