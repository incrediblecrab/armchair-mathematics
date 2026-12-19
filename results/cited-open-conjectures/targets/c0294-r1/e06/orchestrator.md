{
  "action": "deepen",
  "reason": "Before another local orientation search, test whether only finitely many parameter triples can fail. The key gap is a positive density of Hamiltonian transversals for c≥6; a directed-cut variance bound appears to supply it.",
  "hypothesis": {
    "idea": "Exclude large n=ck by concentration, then exclude large r for each remaining (c,k) by the anchor-bin argument.",
    "why": "In a uniform k-per-class selection, conditional on a vertex being selected, its expected outdegree is (n−k)/2≥2n/5. Sampling-without-replacement tails bound the probability of any semidegree below 3n/8 by 2n exp(−n/800), so the oriented Dirac theorem covers all sufficiently large n. For a random transversal, S=Σᵥ(d⁺(v)−(c−1)/2)² has expectation at most c(c−1)/4. A directed cut of sizes t and c−t forces S≥ct(c−t)/4 by averaging on each side. In a nonstrong transversal without a source or sink, one can take 3≤t≤c−3.",
    "compute": "Verify that charging the two cut regimes separately gives Hamiltonian density δ≥(1−2c/2^(c−1))(1−(c−1)/(3(c−3))) for c≥6, hence δ≥5/18 already at c=6. Use δ=3/8 for c=5. With B=(c−1)! path bins, derive an explicit r threshold above which B·r^(c−1)·C(⌊δr/B⌋,k) exceeds the no-cycle cap (k−1)·C(r,k)·r^(c−2) for every larger r. Check Proposition 2.5 for an explicit, sharper n cutoff, and identify the smallest c≥6 triple left for exact search."
  }
}
