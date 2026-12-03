{
  "action": "deepen",
  "reason": "At odd n, complement-reflection leaves two exact equations on half the profile. Unlike the reflected-support search, this covers dense profiles with arbitrary spacing. Each prime above n/2 constrains only a prefix, so extending across a prime gap requires guessing one block rather than two endpoints.",
  "hypothesis": {
    "idea": "Search odd n for a profile satisfying F(n−k)=1−F(k). Set s=(n−1)/2 and σ_k=(−1)^k(2F(k)−1) for 0≤k≤s. Seek signs with Σ binom(n,k)σ_k=Σ binom(n,k)(n−2k)^2σ_k=0, both sums over k=0,…,s.",
    "why": "The signed profile (−1)^k(2F(k)−1) is reflection-symmetric, so its odd centered moments vanish automatically. The displayed equations kill the two even moments; together these are exactly the deficit-four test. Complement-reflection guarantees nonconstancy.",
    "compute": "Prioritize odd n in [8193,32767] not settled by the prime bound, starting with the smallest maximum sieve gaps. Fix σ_0=1 by complement. For each prime power Q=p^a in (n/2,n], descend by Q and put r=n−Q. Since (1+x)^Q≡1+x^Q mod p and s<Q, the two equations reduce to prefix sums through r with binom(r,k) and (r−2k)^2 in place of binom(n,k) and (n−2k)^2. Extend each prefix by meet-in-the-middle on the pair of residues, retaining every match. Exhaust the remaining signs and test both full sums over the integers. For a hit, reconstruct F and report its four exact windows; count a size as excluded only if its search finished."
  }
}
