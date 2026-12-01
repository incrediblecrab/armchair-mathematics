[
  {
    "id": "H1",
    "idea": "Change a dependence involving three row types while keeping every one- and two-type restriction fixed. In Q⁶ ⊕ span(u,v,w), give row i the columns e_i, e_i+p+q, e_i+2p+3q. Use (p,q)=(u,v),(u,w),(v,zw) for the three types, with nonzero rational z, and truncate to rank 8.",
    "why": "The three within-row directions are p+s q for s in D={1,3/2,2}. No slopes fuse as z varies, but one direction from each type becomes coplanar exactly when z=−s₂/(s₁s₃). At z=−1, for example, (u+v)−(u+w)=v−w. This changes ranks of subsets meeting all three types without changing any pairwise control.",
    "compute": "Start with type counts (2,2,2), then (3,2,1) and (4,1,1). Test z=1 and every distinct exceptional ratio from D³; these exhaust the rank tables for each profile. For each of the 2¹⁸ subsets, its rank is min(8, number of occupied rows + dimension spanned by differences of selected columns within rows). Extract flats, compute the gamma cubic G by Theorem 4.9, and take its integer discriminant.",
    "progress_signal": "A negative discriminant counts once the profile, z, and exact H* are recorded and Theorem 4.1 independently recovers H*. Otherwise, rational root separators for the generic case and every exceptional ratio exclude the entire rational parameter family at those profiles, not just sampled values."
  },
  {
    "id": "H2",
    "idea": "Stretch selected elements of a rank-4 sparse paving matroid in series. On n originals, specify the nonbases as a collection of 4-sets meeting pairwise in at most two elements. Replace each of m marked originals by a two-element series class, leaving the others single.",
    "why": "The resulting rank is 4+m, but a forbidden block containing j marked originals gives a circuit of size 4+j. Blocks with j<m therefore escape the paving exclusion. Different j place these circuits at different ranks, so their effects on the gamma coefficients need not be proportional.",
    "compute": "Use n=8,9 and m=2,3,4. For a subset X let T be its fully selected classes; its rank is |X|−|T|+r_seed(T). Compute G₀ for no forbidden blocks and the change Δⱼ for one block of each feasible type j. Then G=G₀+Σ bⱼΔⱼ exactly: a block B can affect a rank or flat test only if T⊆B and |T|≥3, so no nested chain can be affected by two blocks. Scan nonnegative integer counts bⱼ subject to (4−i)bᵢ+(i+1)bᵢ₊₁≤binom(m,i)binom(n−m,3−i) for i=0,1,2,3; set impossible types to zero. Test the quadratic or cubic discriminant before attempting block placement.",
    "progress_signal": "For a negative discriminant, solve the small packing problem and output the actual blocks, marked elements, exact H* recomputed from their flats, and discriminant. An infeasible count tuple is not a witness. If every tuple passes, the triple-count bounds alone certify the whole tested class."
  },
  {
    "id": "H3",
    "idea": "Test an exactly realizable interpolation between two reflection arrangements. In Cʳ take every column e_i−ζᵃe_j for i<j and 0≤a<q, with ζ a primitive qth root, and add e₁,…,e_k for 0≤k≤r.",
    "why": "In the intersection lattice, adding coordinate columns admits flats whose set of forced-zero coordinates is a singleton. Along a chain that singleton can have only one identity; zero sets of size at least two are already available at k=0. By symmetry every flag count, hence G_k, is exactly (1−k/r)G₀+(k/r)Gᵣ. Unlike an arbitrary polynomial mixture, every grid point k/r is a matroid, and the changed flags can span many ranks.",
    "compute": "For 7≤r≤20 and q=2,3,4,8,32, compute only the endpoints. Use gain-labelled set partitions rather than enumerating columns: after choosing the zero block, partition the remaining b coordinates into h nonzero blocks with q^(b−h) phase choices per partition. In upper intervals track the number of surviving blocks and how many may vanish alone; once the zero block is nonempty all may. Use Propositions 4.6–4.7 for exact endpoint polynomials, interpolate, and Sturm-count the real roots of the square-free part of every G_k.",
    "progress_signal": "A Sturm count below the square-free degree, together with (r,q,k) and the exact H* independently reconstructed by flag counts, certifies failure. Conversely, an exact common interlacer of the endpoints certifies the entire segment at that (r,q). That would strengthen the current evidence for the conjecture without claiming a general proof."
  }
]
