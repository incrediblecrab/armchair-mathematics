{
  "action": "team",
  "reason": "Endpoint extension tests deficit-three profiles without assuming symmetry. Two complementary searches can test widely separated weight layers at quadratic rather than quartic cost; neither is covered by the short-pattern exclusions.",
  "hypothesis": {
    "idea": "Test three families: Boolean combinations of deficit-three seeds, even-size reflected supports with arbitrary gaps, and odd-size majority profiles with reflection-preserving edits.",
    "why": "Endpoint extrapolation is linear, so two seeds that individually fail to extend can have errors that cancel. For even n, reflection cancels the odd centered moments. For odd n, the same cancellation holds for F−1/2 when F(n−k)=1−F(k). Unlike ordinary reflection at odd n, this last symmetry permits deficit exactly four.",
    "compute": "1. For each available deficit-three seed G on 0,…,N, compute E(G)=Σ_k (−1)^(N−k) C(N+1,k)G(k). At each N, hash E values to find single seeds, disjoint unions, or nested differences with extrapolation 0 or 1; retain only nonconstant results. 2. At the first 24 even n>8192 not excluded by the prime bound, test supports of up to four arbitrary reflected pairs, with the center independently included or omitted. Use pair-sum matching on their contributions to (m₀, Σ_k (−1)^k C(n,k)F(k)(n−2k)²). 3. At the first 24 eligible odd sizes in the same range, start from majority and swap the two bits in up to four arbitrary reflected pairs. Match the edit vectors against the negative of the baseline moment vector, enforcing distinct indices. Modular hashing is sufficient for screening; for every hit reconstruct the full profile and compute all four integer moments exactly."
  }
}
