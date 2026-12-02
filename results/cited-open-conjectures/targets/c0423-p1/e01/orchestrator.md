{
  "action": "team",
  "reason": "Test three possibilities in parallel: a sporadic gap, an infinite family of gaps, or an existing proof. Completing the square gives an exact nonrepresentation test and a useful control: it detects the excluded value n=1.",
  "hypothesis": {
    "idea": "Search first for the least gap, then target the square class 10n+1=11m² containing the known gap n=1. Independently check whether the cited paper or later work proves the exact statement over ℤ.",
    "why": "The defining equation is equivalent to 40n+4=2a²+b²+c² with a,b,c each congruent to ±1 modulo 10, since their signs can be chosen independently. Once a is admissible, R=40n+4−2a² is 2 modulo both 4 and 5. Thus any representation R=b²+c² automatically has b,c odd and b²≡c²≡1 modulo 5. The ordinary sum-of-two-squares criterion is therefore sufficient as well as necessary.",
    "compute": "For n=2 through 10⁶, sieve sum-of-two-squares membership and test S=20n+2−a² for positive a≡±1 mod 10 with a²<20n+2. Since R=2S, the factor 2 does not affect the test. Separately probe n=(11m²−1)/10 for m>1 with m≡±1 mod 10. Certify any gap by listing, for every admissible a, a prime p≡3 mod 4 with odd valuation in S. At n=1 the sole entry is a=1, S=21, p=3."
  }
}
