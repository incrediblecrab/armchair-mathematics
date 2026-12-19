[
  {
    "idea": "At n=23, look for an asymmetric tree whose spectral-center edge is not incident to its ordinary centroid.",
    "why": "Unequal lobes can balance spectrally without balancing vertex counts. The evidence at n=21 and 22 favors the conjecture, but a symmetry or matched-end filter could miss precisely this case.",
    "compute": "Exhaust all 23-vertex trees via unordered multisets of rooted centroid branches totaling 22, each of size at most 11. Cache branch inertia counts. Since g(C(5,13)) < 1/2048, reject a tree if exactly one eigenvalue exceeds each of t and t+1/2048 for an odd multiple t of 1/8192. Refine every survivor by exact dyadic inertia, regardless of its center type.",
    "progress_signal": "The census must account for 14,828,074 classes. A witness needs an edge list and a gap upper bound below the lower bounds for every comet parameter k=0,…,10. If none wins, the run settles n=23, not just the asymmetric sector."
  },
  {
    "idea": "Test four substantial hubs in an asymmetric chain, where the two left hubs and the two right hubs form different resonant pairs.",
    "why": "Coupling within each pair shifts its leading eigenvalue. Two dissimilar pairs could therefore match more closely than their individual stars suggest, while keeping little Perron mass on the two hubs facing the middle bridge. This tests a finite four-hub interaction rather than a mirrored leaf split or a periodic comb.",
    "compute": "Place k_i=4,…,7 private leaves on each of four consecutive hubs, with successive path lengths L1,L2,L3 in edges. Take L1,L3=1,…,3 and L2=4,…,18; discard reflection-symmetric cases and n<24. This is at most 34,560 tuples. Eliminate leaves and path interiors using the paper's t_L and b_L, then count inertia of the resulting four-by-four tridiagonal matrix at dyadics. Both sought roots exceed 2: the endpoint stars extended one spine step induce two disjoint stars of radius at least √5.",
    "progress_signal": "Report the closest tuple and a certified interval for its gap divided by the best same-order comet gap. An upper endpoint below one supplies the explicit family parameter; a lower endpoint above one for the sector minimum rules out this mechanism on the grid."
  },
  {
    "idea": "Look for a subcubic tree with several Perron peaks spread across forks whose degree-three vertices do not all lie on one path.",
    "why": "Spreading the mass can reduce the attachment coordinates in Lemma 6.2 without any high-degree hub. The competing cost is a lower spectral radius. Unlike another pendant-placement grid, this hypothesis admits a topology-complete small-order test and a cheap large-order exclusion.",
    "compute": "At n=24–26 enumerate centroid decompositions with at most three branches and at most two children per planted vertex, including unordered centroid-edge halves at even orders. Keep the stated fork topology and screen by exact tree inertia. Separately, for a subcubic minimizer at n≥35, weighting vertices by 2^(−depth/2) from a leaf gives R<2√2. Lemma 5.1 then gives 8/7<y<6 and N_i≥4, so (6.7) yields g>6^(−(n−8)/2)/(32n). Compare its square with squared bounds (3.1) by integer arithmetic through n=174.",
    "progress_signal": "Return the smallest certified small-order gap ratio and the orders excluded by the degree bound. Only an explicit fork tree beating every legal comet counts as a counterexample; an order left open by the bound does not."
  }
]
