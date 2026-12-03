{
  "action": "deepen",
  "reason": "The fixed-offset scans miss degrees strictly between successive multiples of k. A Taylor expansion at t=1 can screen every rational slope in those gaps without computing the full transition polynomial for each pair.",
  "hypothesis": {
    "idea": "A non-row pair has a negative coefficient at d=kx for some nonintegral rational slope x and sufficiently large k. Screen all non-row pairs of sizes 10–12, then the two larger repeated-row pairs in the log.",
    "why": "Let n=|λ| and F(q,t)=[P_μ(t)]J_λ(q,t). Write F(q,1−u) modulo u^n as Σ h_{aj} q^a u^j. After normalization, the discarded part is a polynomial in q,t, so it contributes only at finitely many offsets d=ak+b. Along any fixed nonintegral rational slope it eventually contributes nothing.",
    "compute": "On each interval between consecutive integer slopes, form Σ_{a<x, j<n} h_{aj} binom(k(x−a)+n−j−1,n−j−1). For rational x and k divisible by its denominator, this equals A(k,kx) for all sufficiently large k. Isolate the roots of the leading nonzero coefficient in k on each interval and test its sign between roots. If negative anywhere, choose a rational x there and double admissible k until direct exact extraction gives a negative integer. Report (λ,μ,k,d) and independently reproduce that coefficient by Pieri inversion; the asymptotic sign alone is not the certificate."
  }
}
