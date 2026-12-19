{
  "action": "deepen",
  "reason": "Test odd-dimensional reflection-invariant profiles with six occupied weights or six cuts at every span. Reflection supplies a fifth zero moment, turning the affine six-node condition into an exact ratio and making a global search feasible.",
  "hypothesis": {
    "idea": "Use N=n for support and N=n−1 for cuts. Write the six nodes as A+s for s in {0,a,b,W−b,W−a,W}, with 0<a<b<W/2 and N=2A+W. In both cases the signed binomial masses are antisymmetric, so M₄ vanishes automatically. Five zero moments force C(N,A+s)|D_s| to be constant, where D_s is the product of s−t over the other five offsets.",
    "why": "Comparing a and b gives a(W−a)(W−2a)>b(W−b)(W−2b). Since x(W−x)(W−2x) increases through W/5, this forces W<5b. With X=A+W, the endpoint-to-b ratio is C(X,b)/C(A+b,b)=Wa(W−a)/[(b−a)(W−2b)(W−a−b)].",
    "compute": "For b≥100, the ratio forces A>b: otherwise its left side is at least (3/2)^b while its right side is below (5b)^3. The binomial gcd divides lcm(1,…,W), so C(X,b) has no prime factor above W and is at most (5b)^3·4^W. Hence X<1250b and (X−b,X] is prime-free. Apply Dusart’s explicit prime-interval bound at X−b≥400000 to exclude that range; below it, sieve through 800000 to bound b by the longest prime-free run. Include every b<100. Enumerate the resulting (a,b,W), solve the strictly decreasing endpoint ratio for integer A by exact binary search, and test the ratio at a. Reconstruct each surviving Boolean profile and report a hit only with nonconstant support and four full integer zero moments."
  }
}
