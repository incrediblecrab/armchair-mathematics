{
  "action": "deepen",
  "reason": "Search equal-totient families for a factorization forced by the parity of the prime indices. An irreducible two-variable kernel can split after the power substitution that parity requires; factoring that substitution tests whole families before expanding any high-degree sums.",
  "hypothesis": {
    "idea": "For n=ap and m=bq, put g=gcd(φ(a),φ(b)), u=φ(b)/g and v=φ(a)/g. Equal totients and odd primes p∤a, q∤b force p=1+2uh and q=1+2vh. Test whether H(X,Y)=Φ_a(XY^(2u))Φ_b(X)+Φ_b(XY^(2v))Φ_a(X) has factors that survive as non-cyclotomic divisors at Y=X^h.",
    "why": "The specialization is exact: H(x,x^h)=Φ_a(x)Φ_b(x)(Φ_ap(x)+Φ_bq(x)). In a primitive sum of leading coefficient 2, even one monic non-cyclotomic divisor suffices: its primitive quotient still has leading coefficient 2, so cannot consist solely of cyclotomic factors.",
    "compute": "Start with (a,b)=(5,7), where h=3 gives (n,m)=(95,91), then scan 2≤a<b≤30 in increasing kernel degree. Factor H over Q first; for low-degree irreducible kernels also test H(X,X^jY^k) for k=2,3 and 0≤j<k with prime-admissible h≡j mod k. For each promising split, specialize at the smallest admissible positive h giving primes, divide out Φ_aΦ_b exactly, and strip every cyclotomic factor with multiplicity. Report a counterexample only with explicit indices and an exact factorization of the stripped quotient into positive-degree factors. An irreducible kernel is not an exclusion."
  }
}
