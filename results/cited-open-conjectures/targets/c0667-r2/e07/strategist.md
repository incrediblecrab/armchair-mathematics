[
  {
    "idea": "At n=25 or 26, test whether an asymmetric subcubic tree whose degree-three vertices all lie on one path beats the comets.",
    "why": "This is the exact complement of the fork census, not another fork family. Several nearby branch vertices can act as one localized region, and unequal pendant-arm lengths can tune two such regions without reflection symmetry or periodicity.",
    "compute": "For b≥2 degree-three vertices, enumerate the b−1 positive distances between successive branch vertices and the b+2 positive pendant-arm lengths. These 2b+1 lengths sum to n−1 and specify the tree. Sort the two arms at each end and quotient by reversal; handle paths and single junctions separately. Even at n=26 there are fewer than 2^23 raw compositions. Screen by exact adjacency inertia: one eigenvalue above each endpoint of a dyadic interval of width 1/4096 proves g>1/4096, already worse than C(5,n−10). Refine survivors.",
    "progress_signal": "A certified sector minimum completes the subcubic comparison at that order when combined with the fork census. A counterexample requires its gap upper bound to lie below the gap lower bound for every legal same-order comet."
  },
  {
    "idea": "At n=25 or 26, look for a degree-6 or degree-7 hub with one dominant branch and at least two other nontrivial branches, rather than a terminal hub carrying only leaves.",
    "why": "The short branches can shift the hub eigenvalue toward the Perron root of the dominant branch. The dominant branch need not resemble a broom or have a matched partner. Interlacing gives a cheap exact test of whether its attachment is weak enough before enumerating the short branches.",
    "compute": "For hub degree d∈{6,7}, take all multisets of d−1 rooted branches B with total excess Σ(|B|−1)=4 and at least two nonsingletons. The remaining rooted branch A has n−d−4 vertices, hence order 14–16. Every B has order at most 4. If ρ(A)≤2, interlacing gives g≥√d−2. Otherwise λ₂(T)≤ρ(A), while λ₁(T)≥ρ(A⁺), where A⁺ adds one leaf at the root of A. Thus an exact lower bound on ρ(A⁺)−ρ(A) above one comet upper bound discards that rooted A for every multiset at once. Join and test all survivors by exact inertia.",
    "progress_signal": "Record which rooted branches survive the one-leaf test and the smallest certified gap after the actual hub is restored. Only the latter, compared strictly against every legal comet, can witness failure."
  },
  {
    "idea": "Test a four-mode resonance by joining the interiors of two identical double comets at inequivalent sites, so the four original hubs do not lie on one path.",
    "why": "Each isolated comet already has two close leading eigenvalues. Its interior sites have different Perron amplitudes despite having exactly the same detached spectrum. Joining at inequivalent sites tests whether coupling two nearly degenerate pairs gives a smaller top spacing; neither a four-hub chain nor a ranking by detached-radius mismatch tests this mechanism.",
    "compute": "Take two copies of H=C(k,s), 3≤k≤7 and 7≤s≤13. Index each spine from 0 to s−1 and join sites 2≤i<j≤floor((s−1)/2), one in each copy, by a path of L=2,…,18 edges. The order is 4k+2s+L−1. With φ=χ_H, φ_i=χ_(H−i), and p the paper's path polynomials, the full characteristic polynomial is p_(L−1)φ²−p_(L−2)φ(φ_i+φ_j)+p_(L−3)φ_iφ_j. Isolate its leading roots with multiplicities; do not cancel shared factors.",
    "progress_signal": "Report the parameters with the smallest certified ratio to the best same-order comet. An upper endpoint below 1 certifies a counterexample; a lower endpoint above 1 for the family minimum rules out this four-mode construction."
  }
]
