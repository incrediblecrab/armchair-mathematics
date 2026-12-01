[
  {
    "id": "H1",
    "idea": "Settle rank-7 mixed-size paving by testing consecutive differences of normalized uniform gamma polynomials. This can rule out every block size at once, not just a finite packing grid.",
    "why": "Two block sizes subtract different cubics from the uniform polynomial. Each subtraction can preserve real roots on its own without their combination doing so. The packing inequality limits how large that combination can be.",
    "compute": "Write G_m for the gamma polynomial of U_{7,m} and α_h for the flag counts of U_{7,h}. Merging the 6-subsets of an h-block into one coatom changes the flag count at R∪{6} by α_h(R)−α_h(R∪{6}) for R⊆{1,…,5}; other rank sets are unchanged. Flag inversion in Theorem 4.9 therefore gives exactly −G_h per block. Set C_m=binom(m,6), T_m=G_m/C_m and D_m=C_{m−1}G_m−C_mG_{m−1}. Search for rational u<v<0 where G_7 and every D_m, m≥8, have signs +,−. Start with −1 and −1/5. Proposition 6.9 makes each fixed-cut test polynomial in m, so isolate its real roots and check signs on the integer intervals.",
    "progress_signal": "Common cuts exclude all rank-7 paving: ΣC_h≤C_n makes the normalized answer a nonnegative combination of T_n and differences T_n−T_h, which telescope into the tested generators. If cuts fail, search n≤22 for a negative cubic discriminant. Count it only after exhibiting proper blocks with pairwise intersections at most five and recomputing the exact H* from their flats."
  },
  {
    "id": "H2",
    "idea": "Test whether the characteristic-two dependence of a triangulated projective plane can cause a root collision when it sits several ranks below the top flat.",
    "why": "The ten oriented triangle boundaries of this surface sum to zero modulo two but are independent over the rationals. Attaching triangles along a four-cycle lets that dependence affect flags through several ranks. Comparing the same triangles over both fields controls for ground-set size and total rank.",
    "compute": "Start with facets 123,124,135,146,156,236,245,256,345,346. Add one of the ten remaining triples on {1,…,6}. Add 7ij for ij in {12,23,34,14}, then add neither, either, or both of 713 and 724. Use columns ∂(ijk)=e_jk−e_ik+e_ij for i<j<k over F₂ and Q. Each matrix has at most 17 columns. Tabulate subset ranks, extract flats, check total rank 13, and compute H* by Propositions 4.6–4.7. For each gamma polynomial G, apply Sturm to S=G/gcd(G,G′).",
    "progress_signal": "Fewer than deg(S) distinct real roots certifies a hit; report the field, added triangles, exact H*, and Sturm variations, and cross-check H* by Theorem 4.9. If all roots are real, determine whether the two fields admit the same rational separators across all attachments. Loss of a shared separator isolates an effect of the field change, not a counterexample."
  },
  {
    "id": "H3",
    "idea": "Search the complex reflection arrangements interpolating between no coordinate hyperplanes and all coordinate hyperplanes: take normals e_i−ζ^a e_j for every i<j and 0≤a<m, together with e_1,…,e_k, where ζ is a primitive m-th root.",
    "why": "There are two different kinds of contraction. Forcing any coordinate block to zero makes every surviving block acquire a coordinate hyperplane. Without a zero block, unmarked singleton blocks still lack one. Varying m changes the relative counts of these contractions, while varying k changes which kind occurs.",
    "compute": "Sweep 7≤n≤18, 0≤k≤n and m∈{2,3,4,8,32}. Count flats by a zero block Z and a partition of the remaining indices into b blocks, weighted by m^(n−|Z|−b). A singleton Z must be marked. The contraction has b coordinates and j marks: j=b if Z is nonempty, otherwise j=b minus the number of unmarked singleton blocks. Compute these multiplicities N(b,j) with binomial and Stirling numbers, not by listing flats. For fixed m, Propositions 4.6–4.7 give H_{n,k}=(-x)^n−Σ_{b<n,j} N(b,j)(−1)^(n−b)(1+x+⋯+x^(n−b))H_{b,j}, with H_{0,0}=1; here H denotes H*.",
    "progress_signal": "An explicit (n,k,m), its integer H*, and a square-free Sturm count below the square-free degree certify a counterexample. Otherwise, isolate gamma roots exactly and test for common rational separators across all k and m at each fixed n. Shared cuts would extend the evidence for the conjecture to high ranks without enumerating exponentially many flats."
  }
]
