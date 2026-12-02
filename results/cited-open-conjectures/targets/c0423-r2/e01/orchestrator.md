{
  "action": "team",
  "reason": "An exact reduction to a ternary quadratic form supports three independent tests: a bounded search, a family built from the excluded failure n=1, and a check for an existing representation theorem.",
  "hypothesis": {
    "idea": "A counterexample is exactly an n>1 for which N=20n+2 is not represented by A²+B²+25C².",
    "why": "The forward identity uses A=10x+1, B=5(y+z)+1, C=y−z. Conversely, modulo 5 both A² and B² must be 1. Modulo 4 exactly two of A,B,C are odd, so swap A,B to make A odd and choose signs with A≡B≡1 mod 5. Then x=(A−1)/10 and y,z=(B−1±5C)/10 are integers.",
    "compute": "1. Search 2≤n≤10^6 using a sieve of sums of two squares. For any miss, certify it by giving, for every 0≤C≤⌊√N/5⌋, a prime p≡3 mod 4 of odd valuation in N−25C². 2. Test N=22s² with s>1 and s≡±1 mod 10, since N=22 is the excluded failure and these lifts give integral n=(11s²−1)/10. 3. Check the paper and known results on A²+B²+25C² for a theorem covering N≡2 mod 20, distinguishing unconditional coverage from conditional or finite-range evidence."
  }
}
