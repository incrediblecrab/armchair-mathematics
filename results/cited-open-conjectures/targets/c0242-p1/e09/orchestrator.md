{
  "action": "deepen",
  "reason": "Target unrestricted n=8195. Two congruences force the first and last five bits to agree, and all four moment equations can then prune the search without enumerating four choices per reflected pair.",
  "hypothesis": {
    "idea": "Split each reflected pair into X_k=F(k)+F(n−k)−1 and Y_k=F(k)−F(n−k), for 0≤k≤4097. Both are ternary, and exactly one is nonzero. At odd n the even centered moments constrain only Y, and the odd centered moments constrain only X.",
    "why": "Deficit ≥4 forces every order-8192 difference to vanish. Modulo 2 this gives F(h+8192)=F(h) for h=0,…,3. Modulo 8191 it makes F(h+8191)−F(h) constant for h=0,…,4. Thus F(h−1)−F(h) is constant for h=1,…,4; Booleanity forces that constant to be zero. After complementation, X_k=−1 and Y_k=0 for k=0,…,4.",
    "compute": "For descending primes 8191≥p>8195/2, put d=8195−p. Extend separate X and Y prefix tables through d, requiring Σ_{k=0}^d (−1)^k binom(d,k)(8195−2k)^r Z_k ≡ 0 mod p for (Z,r)=(Y,0),(Y,2),(X,1),(X,3). After each prime retain a prefix only if the other table contains its complementary nonzero-position mask; this is an exact compatibility test. At p=4099 only k=4097 remains. Test the four moments over the integers and join surviving masks. For any nonconstant survivor, output its support and highest nonzero forward difference to certify its exact degree."
  }
}
