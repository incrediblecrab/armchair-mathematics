{
  "action": "deepen",
  "reason": "Test duals of nonsparse paving matroids. The all-rank paving proof does not cover their duals, and circuits of different sizes give several perturbation directions rather than the single Eulerian direction tested for spikes.",
  "hypothesis": {
    "idea": "On [n], choose blocks B of sizes 3 through R with |B∪C|≥R+2 for distinct blocks. Take as bases the R-subsets containing no block. This defines a rank-R copaving matroid: the block complements are the exceptional hyperplanes of its paving dual. Search for a root collision caused by mixing block sizes.",
    "why": "The search should compress exactly to block counts. A uniform proper flat F has size at most R−1, so at most one block satisfies |B\\F|≤1. A new size-R proper flat contains a block and cannot nearly contain another. Grouping proper flat chains by their largest member should therefore give G=G_uniform+Σ_b m_b D_b, where m_b counts size-b blocks and D_b is the single-block gamma correction.",
    "compute": "Prove the chain localization and compute each D_b by QH*=Z, grouping subsets by their sizes inside and outside one block. Start at R=7 through 10. Every (R+1)-subset contains at most one block, so Σ_b m_b binom(R+1,b)/binom(n,b)≤1. Use this outer bound to seek common root separators or identify dangerous mixed profiles. A failing formal profile is not a counterexample: realize its blocks explicitly, rebuild H* from the rank function min(|X|,R) minus one exactly when |X|≤R and X contains a block, and certify any failure by square-free factorization and exact Sturm counts."
  }
}
