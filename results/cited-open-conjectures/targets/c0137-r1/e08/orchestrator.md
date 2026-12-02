{
  "action": "deepen",
  "reason": "The (3p,5q) search tested individual equal-totient sums, but primality forces q−1 to be a multiple of 6 whenever q>3 and p=2q−1 is prime. A single bivariate factorization can test for a split caused by that exponent constraint across the whole family. The same test applies to other seed pairs.",
  "hypothesis": {
    "idea": "Some equal-totient family (ap,bq) has two noncyclotomic factors that become visible symbolically after imposing the congruences required for p and q to be prime.",
    "why": "Put g=gcd(φ(a),φ(b)), u=φ(b)/g and v=φ(a)/g. Taking p=1+ut and q=1+vt gives equal totients when p and q are prime, p∤a and q∤b. Define P(X,Y)=Φ_a(XY^u)Φ_b(X)+Φ_b(XY^v)Φ_a(X). Then P(x,x^t)=Φ_a(x)Φ_b(x)(Φ_ap(x)+Φ_bq(x)). The cleared denominator is entirely cyclotomic, so it cannot account for either of two surviving noncyclotomic factors.",
    "compute": "Start with (a,b)=(3,5), then test all 1<a<b with φ(a),φ(b)≤12. For each 0≤r<6 satisfying gcd((1+ur)(1+vr),6)=1, factor P(X,X^r Z^6) exactly over ℚ, retaining multiplicities. For factorizations with at least two factors not forced to specialize to cyclotomics, try Z=x^h with t=r+6h giving admissible primes. Certify a hit only by exhibiting the explicit indices and the exact stripped factorization with at least two positive-degree factors counted with multiplicity. A negative symbolic test does not exclude sporadic splits."
  }
}
