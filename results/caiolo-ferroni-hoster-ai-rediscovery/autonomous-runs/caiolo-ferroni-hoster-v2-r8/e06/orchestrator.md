{
  "action": "deepen",
  "reason": "The simple-graph census and the simple rank-three dual survey both leave out parallel extensions before dualizing. One recurrence tests that gap systematically, including unequal multiplicities, without enumerating a separate flat lattice for each matroid.",
  "hypothesis": {
    "idea": "Test whether the dual of a parallel extension of M(K₄), the Fano matroid, or the Vámos matroid fails real-rootedness. Start with every class multiplicity in {1,2,3}, then let two multiplicities range independently up to 16 with the others fixed at 1.",
    "why": "Duplicating a point leaves the simplification unchanged but raises the dual rank and changes which complements are flats. Unequal multiplicities on a circuit versus across different circuits test flag distributions that uniform duplication misses.",
    "compute": "For core N and multiplicity vector j, put R(j)=Σjᵢ−rk_N(supp j). Retain j exactly when its restriction is cyclic: no i with jᵢ=1 is a coloop of N restricted to supp j. Set H₀=1. In increasing R compute Hⱼ=(−x)^R(j)−Σₖ [∏ᵢ binom(jᵢ,kᵢ)] Q_{R(j)−R(k)}Hₖ, summing over retained proper subvectors k≤j, with Q_d=(−1)^d(1+x+⋯+x^d). This is QH*=C grouped by complement multiplicities; each retained state gives the polynomial for another explicit dual matroid. Test Γ by exact square-free Sturm counts. For any failure, report the core, labeled multiplicities, Γ, and Sturm variations, and independently recompute Γ from proper-rank flags."
  }
}
