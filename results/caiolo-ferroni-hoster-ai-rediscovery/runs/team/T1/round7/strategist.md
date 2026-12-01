[
  {
    "id": "H1",
    "idea": "Run the untested shared-restriction search first. In F₂⁷ take all nonzero points of U∪V, where U=⟨e₁,…,e₅⟩, V=⟨e₃,…,e₇⟩ and W=U∩V. Delete a mask D⊆W∖{0} and add a mask A⊆e₁+e₆+W.",
    "why": "Deleting a shared point changes both restrictions; adding a crossing point can complete circuits through either side. The two masks test whether common root separation survives these simultaneous changes, not merely whether roots move monotonically.",
    "compute": "Use the 172 mask-pair orbits from the log. Precompute ambient subspace covers once; for each ground set E retain S as a flat exactly when span(E∩S)=S. Use Propositions 4.6–4.7 to compute H* and its cubic G, defined by H*(x)=(1+x)⁶G(x/(1+x)²). Compute the integer discriminant of every cubic.",
    "progress_signal": "A negative discriminant certifies a nonreal zero: report both masks and the exact H*, independently recomputed from flag counts. If all pass, test G(−1)>0 and G(−1/10)<0 across all 172 orbits. Those two strict inequalities would isolate all three roots uniformly and strengthen the current evidence favoring the conjecture."
  },
  {
    "id": "H2",
    "idea": "Search duals M=N* of simple rank-three matroids on 10–16 points with at least one line of size h≥4 and no line larger than n−3. The complement of an h-point line is a circuit of size n−h, so these targets are not paving.",
    "why": "Long lines become short circuits with heavily overlapping supports in the dual. This changes high-rank flags in a way the rank-seven paving bound does not cover. Yet the entire search can be compressed to line-size histograms, including for nonrepresentable matroids.",
    "compute": "Let N_h have one h-point line and otherwise only two-point lines. Compute G_h for N_h* by grouping subsets by their sizes inside and outside that line; let G₂ be the uniform baseline. For b_h lines of size h, use G_M=G₂+Σ_{h≥3}b_h(G_h−G₂): in a permutation of N only the third rank jump can be delayed, each delay identifies a unique line, and duality reverse-complements rank sequences. Flag counts are linear in their multiplicities. Enumerate histograms satisfying Σ b_h binom(h,2)≤binom(n,2), then apply exact root tests.",
    "progress_signal": "A failing histogram is not a witness until realized. Backtrack h-subsets meeting pairwise in at most one point, make every uncovered pair a two-point line, and recompute H* of the dual directly. Report the lines, H*, and a square-free Sturm certificate. If even the relaxed histogram set passes, that excludes every target in the stated size range without enumerating matroid isomorphism classes."
  },
  {
    "id": "H3",
    "idea": "Test intermediate Higgs lifts of a graphic quotient. Take two six-cycles on u₀,…,u₅ and v₀,…,v₅ with rungs uⱼvⱼ for j=0,2,4. Let L be the cycle matroid; form Qπ by identifying vⱼ with uπ(j). Test the matroid with rank rᵢ(X)=min(r_L(X),r_Qπ(X)+i) for i=2,3,4.",
    "why": "An upstairs forest remains independent exactly when its image has nullity at most i; an upstairs cycle stays dependent regardless of that budget. Changing π changes which edge sets compete for the same budget while keeping the graph and the lift rank 5+i fixed.",
    "compute": "Group the 720 permutations by the number of rungs becoming loops and the number of cycle adjacencies preserved by π. Start with the lexicographically first and last permutation in each group. Compute both graphic ranks by component counts on all 2¹⁵ edge subsets, extract flats by single-edge rank increases, and compute H* and G exactly. Use square-free Sturm counts rather than just a discriminant, since i=4 gives a quartic G.",
    "progress_signal": "A deficit in the number of real roots of the square-free part is decisive: retain π and i, publish the exact H*, and confirm it by flag inversion. If every pilot passes, rational isolating intervals can still identify whether any two lifts of the same rank admit no common separator between corresponding consecutive roots. Such a pair would challenge the common-cut strategy, not the conjecture."
  }
]
