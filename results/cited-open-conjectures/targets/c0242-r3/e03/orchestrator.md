{
  "action": "deepen",
  "reason": "The nine unresolved dimensions require a nonzero reflection difference. Primes above n/2 test that difference only at the ends; primes just below n/2 can test the same end layers against the center while both windows are still short.",
  "hypothesis": {
    "idea": "Join the existing end-prefix sieve to a center-window sieve using primes n/3 < p ≤ n/2. Test the nine unresolved dimensions in order of smallest estimated join size.",
    "why": "Write n=2p+h and D(k)=F(k)−F(n−k). For j in {0,1,2,3} with n+j odd, put w(u)=(-1)^u C(h,u)(2u−h)^j. Lucas reduction gives three blocks with multipliers 1,−2,1. Since w(h−u)=−w(u), folding gives the necessary congruence Σ_{u=0}^h w(u)[D(u)−D(p+u)] ≡ 0 mod p. Thus a prime close to n/2 couples an end prefix directly to a window centered at n/2. For example, n=8194 and p=4093 give h=8.",
    "compute": "Bucket end and center assignments by their two modular sums and join only equal buckets, enforcing D(n−k)=−D(k). Interleave these joins with the existing p>n/2 prefix tests as h grows. For surviving branches, use the other two moments with S(k)=F(k)+F(n−k)−1 and |S(k)|+|D(k)|=1 to enforce binary compatibility. Accept only a recovered nonconstant F whose four original integer moments vanish; count an exclusion only if every D≠0 branch is exhausted."
  }
}
